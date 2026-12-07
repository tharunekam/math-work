import W868Draft.TracePrecolouring
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Nat.Pairing

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace W868.CompletePalette
open W868.TracePrecolouring

section Pivots
variable {V : Type*} [LinearOrder V] [WellFoundedLT V] (c : V → V → ℕ)

noncomputable def pivot (y : V) : V → Prop :=
  wellFounded_lt.fix fun x past => x < y ∧ ∀ z (hz : z < x), past z hz → c z x = c z y

theorem pivot_iff (x y : V) :
    pivot c y x ↔ x < y ∧ ∀ z, z < x → pivot c y z → c z x = c z y := by
  exact Iff.of_eq (WellFounded.fix_eq (C := fun _ : V => Prop) wellFounded_lt
    (fun (t : V) (past : ∀ z, z < t → Prop) =>
      t < y ∧ ∀ z (hz : z < t), past z hz → c z t = c z y) x)

def diagram (y : V) (n m : ℕ) : Prop :=
  ∃ i j : V, pivot c y i ∧ pivot c y j ∧ c i y = n ∧ c j y = m ∧ i ≤ j

variable (noTri : ∀ a b d, a < b → b < d → c a b = c a d → c a d = c b d → False)

include noTri in
theorem pivot_label_inj {y i j : V} (hi : pivot c y i) (hj : pivot c y j)
    (same : c i y = c j y) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have e := (pivot_iff c j y).mp hj
    exact False.elim (noTri i j y h e.1 (e.2 i h hi) same)
  · exact h
  · have e := (pivot_iff c i y).mp hi
    exact False.elim (noTri j i y h e.1 (e.2 j h hj) same.symm)

theorem match_label {x y i : V} (eqd : ∀ a b, diagram c x a b ↔ diagram c y a b)
    (hi : pivot c x i) : ∃ j, pivot c y j ∧ c j y = c i x := by
  have d : diagram c x (c i x) (c i x) := ⟨i,i,hi,hi,rfl,rfl,le_rfl⟩
  obtain ⟨j,_,hj,_,lab,_,_⟩ := (eqd _ _).mp d
  exact ⟨j,hj,lab⟩

include noTri in
theorem preserve_order {x y i j i' j' : V}
    (eqd : ∀ a b, diagram c x a b ↔ diagram c y a b)
    (hi : pivot c x i) (hj : pivot c x j) (hi' : pivot c y i') (hj' : pivot c y j')
    (ei : c i x = c i' y) (ej : c j x = c j' y) (ij : i ≤ j) : i' ≤ j' := by
  have d : diagram c x (c i x) (c j x) := ⟨i,j,hi,hj,rfl,rfl,ij⟩
  obtain ⟨p,q,hp,hq,ep,eq,pq⟩ := (eqd _ _).mp d
  have e₁ := pivot_label_inj c noTri hp hi' (ep.trans ei)
  have e₂ := pivot_label_inj c noTri hq hj' (eq.trans ej)
  simpa only [e₁,e₂] using pq

include noTri in
theorem agree_below {x y : V} (eqd : ∀ a b, diagram c x a b ↔ diagram c y a b)
    (s : V) : s < x → s < y →
    (pivot c x s ↔ pivot c y s) ∧ (pivot c x s → c s x = c s y) := by
  refine (wellFounded_lt : WellFounded ((· < ·) : V → V → Prop)).induction
    (C := fun t => t < x → t < y →
      (pivot c x t ↔ pivot c y t) ∧ (pivot c x t → c t x = c t y)) s ?_
  intro s ih sx sy
  have earlier (z : V) (zs : z < s) := ih z zs (zs.trans sx) (zs.trans sy)
  have co : pivot c x s ↔ pivot c y s := by
    rw [pivot_iff c s x, pivot_iff c s y]
    constructor
    · rintro ⟨_,acc⟩
      refine ⟨sy, ?_⟩
      intro z zs zy
      have zx := (earlier z zs).1.mpr zy
      exact (acc z zs zx).trans ((earlier z zs).2 zx)
    · rintro ⟨_,acc⟩
      refine ⟨sx, ?_⟩
      intro z zs zx
      exact (acc z zs ((earlier z zs).1.mp zx)).trans ((earlier z zs).2 zx).symm
  refine ⟨co, ?_⟩
  intro px
  have py := co.mp px
  obtain ⟨u,pu,eu⟩ := match_label c eqd px
  obtain ⟨v,pv,ev⟩ := match_label c (fun a b => (eqd a b).symm) py
  have su : s ≤ u := le_of_not_gt (by
    intro us
    have ux := (earlier u us).1.mpr pu
    exact us.ne (pivot_label_inj c noTri ux px (((earlier u us).2 ux).trans eu)))
  have sv : s ≤ v := le_of_not_gt (by
    intro vs
    have vy := (earlier v vs).1.mp pv
    exact vs.ne (pivot_label_inj c noTri vy py (((earlier v vs).2 pv).symm.trans ev)))
  have us := preserve_order c noTri eqd px pv pu py eu.symm ev sv
  have e : u = s := le_antisymm us su
  simpa only [e] using eu.symm

include noTri in
theorem lower_diagram_diff {x y : V} (xy : x < y) :
    ¬ ∀ a b, diagram c x a b ↔ diagram c y a b := by
  intro eqd
  have earlier (s : V) (sx : s < x) := agree_below c noTri eqd s sx (sx.trans xy)
  have px : pivot c y x := (pivot_iff c x y).mpr ⟨xy, by
    intro s sx py
    exact (earlier s sx).2 ((earlier s sx).1.mpr py)⟩
  obtain ⟨s,ps,es⟩ := match_label c (fun a b => (eqd a b).symm) px
  have sx := ((pivot_iff c s x).mp ps).1
  have p := earlier s sx
  exact sx.ne (pivot_label_inj c noTri (p.1.mp ps) px ((p.2 ps).symm.trans es))

include noTri in
theorem encode : Nonempty (V ↪ (ℕ → Bool)) := by
  classical
  let tag (y : V) (k : ℕ) := decide (diagram c y k.unpair.1 k.unpair.2)
  refine ⟨⟨tag, ?_⟩⟩
  intro y z same
  have eqd (a b : ℕ) : diagram c y a b ↔ diagram c z a b := by
    have bits : decide (diagram c y a b) = decide (diagram c z a b) := by
      simpa only [tag, Nat.unpair_pair] using congrFun same (Nat.pair a b)
    have h : decide (diagram c y a b) = true ↔ decide (diagram c z a b) = true := by rw [bits]
    simpa only [decide_eq_true_eq] using h
  rcases lt_trichotomy y z with yz | yz | yz
  · exact False.elim (lower_diagram_diff c noTri yz eqd)
  · exact yz
  · exact False.elim (lower_diagram_diff c noTri yz (fun a b => (eqd a b).symm))
end Pivots

theorem complete_covered_iff {V : Type*} :
    Covered (⊤ : SimpleGraph V) ↔ Nonempty (V ↪ (ℕ → Bool)) := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    let : LinearOrder V := linearOrderOfSTO WellOrderingRel
    let : WellFoundedLT V := by
      have wf : WellFounded ((· < ·) : V → V → Prop) := WellOrderingRel.isWellOrder.wf
      exact ⟨by solve_by_elim [wf.apply]⟩
    apply encode c
    intro a b d ab bd first second
    exact hc.noTri a b d (c a d) (by simpa using ab.ne) (by simpa using (ab.trans bd).ne)
      (by simpa using bd.ne) first rfl second.symm
  · rintro ⟨tag⟩
    let cut (n : ℕ) : SimpleGraph V := {
      Adj x y := tag x n ≠ tag y n
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
    apply covered_of_layers _ cut
    · intro n t ht
      obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp ht
      have two : ∀ a b d : Bool, a ≠ b → a ≠ d → b ≠ d → False := by decide
      exact two _ _ _ hxy hxz hyz
    · intro x y xy
      by_contra none
      apply xy.ne
      apply tag.injective
      funext n
      by_contra different
      exact none ⟨n,different⟩

#print axioms W868.CompletePalette.pivot_label_inj
#print axioms W868.CompletePalette.agree_below
#print axioms W868.CompletePalette.encode
#print axioms W868.CompletePalette.complete_covered_iff
end W868.CompletePalette
