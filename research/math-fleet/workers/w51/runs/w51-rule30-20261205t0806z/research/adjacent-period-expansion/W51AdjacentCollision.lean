import W51OneAdjacentCount
import Mathlib.Data.Fintype.Sigma

namespace W51.AdjacentCollision
open W51.AllIsolatedPhases (Hits)
open W51.FirstAdjacent (double neighbor_ne)
open W51.ForcedPrefixes (pad)
open W51.ForcedHalf (simulate)
open W51.IsolatedOccupancy (split)

private abbrev Row (m p : Nat) := Fin (m*p) → Bool

private def next {p : Nat} (r : Fin p) : Fin p :=
  ⟨(r.val+1)%p,Nat.mod_lt _ (by have := r.isLt; omega)⟩

private def marked {p : Nat} (r s : Fin p) : Finset (Fin p) := {r,next r,s,next s}
private abbrev Free {p : Nat} (r s : Fin p) := {j : Fin p // j∉marked r s}

private theorem next_ne {p : Nat} (hp : 3≤p) (r : Fin p) : next r≠r :=
  fun e => neighbor_ne p r.val (by omega) r.isLt (congrArg Fin.val e)

private theorem next_twice {p : Nat} (hp : 3≤p) (r : Fin p) : next (next r)≠r := by
  intro eq
  have key := congrArg Fin.val eq
  change ((r.val+1)%p+1)%p=r.val at key
  have hr := r.isLt
  by_cases endpt : r.val+1=p
  · rw [endpt,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<p)] at key
    omega
  · rw [Nat.mod_eq_of_lt (by omega : r.val+1<p)] at key
    by_cases last : r.val+2=p
    · change (r.val+2)%p=r.val at key
      rw [last,Nat.mod_self] at key
      omega
    · rw [Nat.mod_eq_of_lt (by omega : r.val+1+1<p)] at key
      omega

private theorem three {p : Nat} (hp : 3≤p) (r s : Fin p) (different : r≠s) :
    3≤(marked r s).card := by
  have nr := next_ne hp r
  by_cases neighbor : s=next r
  · subst s
    let small : Finset (Fin p) := {r,next r,next (next r)}
    have size : small.card=3 := by simp [small,Ne.symm nr,Ne.symm (next_twice hp r),Ne.symm (next_ne hp (next r))]
    have sub : small⊆marked r (next r) := by
      intro x hx
      simp only [small,marked,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      tauto
    exact size ▸ Finset.card_le_card sub
  · let small : Finset (Fin p) := {r,next r,s}
    have size : small.card=3 := by simp [small,Ne.symm nr,different,Ne.symm neighbor]
    have sub : small⊆marked r s := by
      intro x hx
      simp only [small,marked,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      tauto
    exact size ▸ Finset.card_le_card sub

private def pick (p r s t : Nat) := if double p r t then double p r else double p s

private def encode {m p : Nat} (r s : Fin p) (a : Row m p) :=
  W51.MixedObservations.observation (fun i _ => pick p r.val s.val i.val) a

abbrev Shared (m p : Nat) (r s : Fin p) :=
  {a : Fin (m*p) → Bool // ¬Hits (double p r.val) (pad a) (m*p) ∧
                            ¬Hits (double p s.val) (pad a) (m*p)}

private theorem common (w u v : Nat → Bool) (h t : Nat) (inside : t<h) (active : w t=true)
    (hu : ¬Hits w u h) (hv : ¬Hits w v h) : simulate w u t 0=simulate w v t 0 := by
  have u_ne : simulate w u t 0≠w (t+1) := fun eq => hu ⟨t,inside,active,eq⟩
  have v_ne : simulate w v t 0≠w (t+1) := fun eq => hv ⟨t,inside,active,eq⟩
  cases a : simulate w u t 0 <;> cases b : simulate w v t 0 <;> cases c : w (t+1) <;> simp_all

private theorem injective_record (m p : Nat) (r s : Fin p) :
    Function.Injective (fun (a : Shared m p r s) (j : Free r s) =>
      split (encode r s a.val) j.val) := by
  intro a b same
  apply Subtype.ext
  apply (W51.MixedObservations.bijective
    (fun (i : Fin (m*p)) (_ : Row m p) => pick p r.val s.val i.val) (fun _ _ _ _ => rfl)).1
  funext t
  change simulate (pick p r.val s.val t.val) (pad a.val) t.val 0=
    simulate (pick p r.val s.val t.val) (pad b.val) t.val 0
  cases left : double p r.val t.val with
  | true =>
    simp only [pick,left,if_true]
    exact common _ _ _ _ _ t.isLt left a.property.1 b.property.1
  | false =>
    cases right : double p s.val t.val with
    | true =>
      simp only [pick,left,Bool.false_eq_true,if_false]
      exact common _ _ _ _ _ t.isLt right a.property.2 b.property.2
    | false =>
      let z : Fin m × Fin p := finProdFinEquiv.symm t
      have idx : z.2.val=t.val%p := rfl
      have notLeft : ¬(t.val%p=r.val ∨ t.val%p=(r.val+1)%p) := of_decide_eq_false left
      have notRight : ¬(t.val%p=s.val ∨ t.val%p=(s.val+1)%p) := of_decide_eq_false right
      have outside : z.2∉marked r s := by
        simp only [marked,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
        change ¬(z.2.val=r.val ∨ z.2.val=(r.val+1)%p ∨ z.2.val=s.val ∨ z.2.val=(s.val+1)%p)
        rw [idx]
        tauto
      have eq := congrFun (congrFun same ⟨z.2,outside⟩) z.1
      change encode r s a.val (finProdFinEquiv (z.1,z.2))=
        encode r s b.val (finProdFinEquiv (z.1,z.2)) at eq
      have back : finProdFinEquiv (z.1,z.2)=t := finProdFinEquiv.apply_symm_apply t
      rw [back] at eq
      exact eq

/-- Any two distinct rotated double-black survivors occupy at most
one free m-bit column for each phase outside their union, at most p−3. -/
theorem bound (m p : Nat) (hp : 3≤p) (r s : Fin p) (different : r≠s) :
    Nat.card (Shared m p r s)≤(2^m)^(p-3) := by
  classical
  let code := fun (a : Shared m p r s) (j : Free r s) => split (encode r s a.val) j.val
  have count := Nat.card_le_card_of_injective code (injective_record m p r s)
  have free : Fintype.card (Free r s)=p-(marked r s).card := by
    have membership (x : Fin p) : x∈(marked r s)ᶜ ↔ x∉marked r s := by simp
    rw [Fintype.card_of_subtype (marked r s)ᶜ membership,Finset.card_compl,Fintype.card_fin]
  have capacity : Nat.card (Free r s → Fin m → Bool)=(2^m)^(p-(marked r s).card) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,free]
  rw [capacity] at count
  exact Nat.le_trans count (Nat.pow_le_pow_of_le (Nat.two_pow_pos m) (by have := three hp r s different; omega))

#print axioms bound
end W51.AdjacentCollision
