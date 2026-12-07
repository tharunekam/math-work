import W51AdjacentCollision
import W51AdjacentExceptions
import Mathlib.Data.Fintype.Sum

namespace W51.AdjacentLeading
open scoped BigOperators
open W51.FirstAdjacent (double)
open W51.AllIsolatedPhases (Hits)
open W51.ForcedPrefixes (pad)
open W51.OneAdjacentCount (Exceptional every_rotation)
open W51.JointDrivers (Extra Full)
open W51.AdjacentCollision (Shared)

private abbrev Row (m p : Nat) := Fin (m*p) → Bool
private abbrev Single (m p : Nat) := Σ r : Fin p, Exceptional m p r
private abbrev Pair (m p : Nat) := Σ r : Fin p, Σ s : {s : Fin p // r≠s}, Shared m p r s.val

private def extra {m p : Nat} {r : Fin p} (x : Exceptional m p r) : Extra m p :=
  ⟨⟨x.val,x.property.1⟩,fun full => x.property.2 (full (double p r.val)
    (fun t => by simp only [double,Nat.add_mod_right])
    ⟨r.val,decide_eq_true (Or.inl (Nat.mod_eq_of_lt r.isLt))⟩)⟩

private noncomputable def anchor {m p : Nat} (hp : 0<p) (a : Row m p) : Fin p := by
  classical
  exact if h : ∃ r : Fin p, ¬Hits (double p r.val) (pad a) (m*p) then Classical.choose h else ⟨0,hp⟩

private theorem selected {m p : Nat} (hp : 0<p) (r : Fin p) (x : Exceptional m p r) :
    ¬Hits (double p (anchor hp x.val).val) (pad x.val) (m*p) := by
  classical
  have yes : ∃ s : Fin p,¬Hits (double p s.val) (pad x.val) (m*p) := ⟨r,x.property.2⟩
  rw [anchor,dif_pos yes]
  exact Classical.choose_spec yes

private noncomputable def ticket {m p : Nat} (hp : 0<p) (v : Single m p) : Extra m p ⊕ Pair m p := by
  classical
  let r := v.1
  let a := v.2
  exact if e : r=anchor hp a.val then Sum.inl (extra a)
    else Sum.inr ⟨r,⟨anchor hp a.val,e⟩,⟨a.val,a.property.2,selected hp r a⟩⟩

private noncomputable def unpack {m p : Nat} (hp : 0<p) : Extra m p ⊕ Pair m p → Fin p × Row m p
  | .inl x => (anchor hp x.val.val,x.val.val)
  | .inr v => (v.1,v.2.2.val)

private theorem recovers {m p : Nat} (hp : 0<p) (v : Single m p) :
    unpack hp (ticket hp v)=(v.1,v.2.val) := by
  classical
  obtain ⟨r,a⟩ := v
  by_cases e : r=anchor hp a.val
  · simp only [ticket,dif_pos e,unpack,extra]
    exact Prod.ext e.symm rfl
  · simp only [ticket,dif_neg e,unpack]

private theorem unique_ticket {m p : Nat} (hp : 0<p) : Function.Injective (@ticket m p hp) := by
  rintro ⟨r,a⟩ ⟨s,b⟩ same
  have eq : (r,a.val)=(s,b.val) :=
    (recovers hp ⟨r,a⟩).symm.trans ((congrArg (unpack hp) same).trans (recovers hp ⟨s,b⟩))
  have samePhase := congrArg Prod.fst eq
  change r=s at samePhase
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext (congrArg Prod.snd eq))

private theorem singles (m p : Nat) (hm : 2≤m) (hp : 3≤p) :
    Nat.card (Single m p)=p*(2^m-1)^(p-2) := by
  classical
  have each (r : Fin p) : Fintype.card (Exceptional m p r)=(2^m-1)^(p-2) := by
    simpa only [Nat.card_eq_fintype_card] using every_rotation m p hm hp r
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem choices {p : Nat} (r : Fin p) : Fintype.card {s : Fin p // r≠s}=p-1 := by
  classical
  let one : Finset (Fin p) := {r}
  have yes (j : Fin p) : j∈oneᶜ ↔ r≠j := by simp [one,eq_comm]
  rw [Fintype.card_of_subtype oneᶜ yes,Finset.card_compl]
  simp [one]

private theorem pairs (m p : Nat) (hp : 3≤p) :
    Nat.card (Pair m p)≤p*(p-1)*(2^m)^(p-3) := by
  classical
  let M := (2^m)^(p-3)
  have each (r : Fin p) (s : {s : Fin p // r≠s}) : Fintype.card (Shared m p r s.val)≤M := by
    simpa only [Nat.card_eq_fintype_card] using W51.AdjacentCollision.bound m p hp r s.val s.property
  have grouped (r : Fin p) : Fintype.card (Σ s : {s : Fin p // r≠s}, Shared m p r s.val)≤(p-1)*M := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _s : {s : Fin p // r≠s}, M := Finset.sum_le_sum (fun s _ => each r s)
      _ = (p-1)*M := by simp only [Finset.sum_const,Finset.card_univ,choices,nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  calc
    _ ≤ ∑ _r : Fin p, (p-1)*M := Finset.sum_le_sum (fun r _ => grouped r)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_assoc,M]

/-- The total extra population beyond the isolated-word count is sharply
of degree p−2, with leading coefficient p as the per-phase aperture 2^m grows. -/
theorem sandwich (m p : Nat) (hm : 2≤m) (hp : 3≤p) :
    p*(2^m-1)^(p-2) ≤ Nat.card (Extra m p)+p*(p-1)*(2^m)^(p-3) ∧
    Nat.card (Extra m p) ≤ p*(2^m+1)^(p-2) := by
  classical
  have assigned := Nat.card_le_card_of_injective (@ticket m p (by omega)) (unique_ticket (by omega))
  have plus : Nat.card (Extra m p ⊕ Pair m p)=Nat.card (Extra m p)+Nat.card (Pair m p) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_sum]
  rw [singles m p hm hp,plus] at assigned
  exact ⟨Nat.le_trans assigned (Nat.add_le_add_left (pairs m p hp) _),
    W51.AdjacentExceptions.extra_bound m p (by omega)⟩

#print axioms sandwich
end W51.AdjacentLeading
