import DefectTransfer
import Mathlib.Data.Fin.VecNotation

/-! Lift mass-constrained sparse halves between the two registered Vega graphs. -/
namespace W160Vega13Fold

open W160VegaRounding W160DefectTransfer
open scoped BigOperators

abbrev T := Fin 5 ⊕ Fin 8

def rel : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel rel := by
  intro x y
  cases x <;> cases y <;> unfold rel <;> infer_instance

abbrev SparseMask (w : V → ℝ) : Prop :=
  ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1/2 ∧
    1/2 - (∑ x ∈ I, w x) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1

def GoodOn (φ : V → T) (w : V → ℝ) : Prop :=
  ∀ x y : V, adj x y → 0 < w x → 0 < w y → rel (φ x) (φ y)

theorem dominated (φ : V → T) (w s : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x) (hgood : GoodOn φ w) :
    energy s ≤ W160RobustHalf.energy rel (push φ s) := by
  have defect (x y : V) :
      (if adj x y ∧ ¬rel (φ x) (φ y) then w x*w y else 0) = 0 := by
    split
    next h =>
      by_cases hxp : 0 < w x
      · by_cases hyp : 0 < w y
        · exact (h.2 (hgood x y h.1 hxp hyp)).elim
        · rw [le_antisymm (le_of_not_gt hyp) (hw y), mul_zero]
      · rw [le_antisymm (le_of_not_gt hxp) (hw x), zero_mul]
    next => rfl
  have h := energy_with_defect adj rel φ s w hs
  have source_energy : energy s = W160RobustHalf.energy adj s := by
    unfold W160VegaRounding.energy W160RobustHalf.energy
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : adj x y <;> simp [hxy]
  rw [source_energy]
  simpa only [defect, Finset.sum_const_zero, add_zero] using h

theorem push_independent (φ : V → T) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hgood : GoodOn φ w)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (F : Finset T) (hF : ∀ x ∈ F, ∀ y ∈ F, ¬rel x y) : (∑ b ∈ F, push φ w b) < 2/5 := by
  classical
  let I := Finset.univ.filter (fun x => 0 < w x ∧ φ x ∈ F)
  have hi : ∀ x ∈ I, ∀ y ∈ I, ¬adj x y := by
    intro x hx y hy e
    obtain ⟨xp,xf⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yp,yf⟩ := (Finset.mem_filter.mp hy).2
    exact hF _ xf _ yf (hgood x y e xp yp)
  have indicator : (∑ b, (if b ∈ F then (1 : ℝ) else 0)*push φ w b) = ∑ b ∈ F, push φ w b := by
    have eq : Finset.univ.filter (fun b => b ∈ F) = F := by ext b; simp
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, eq]
  have coeff : (∑ x ∈ I, w x) = ∑ b ∈ F, push φ w b := by
    rw [← indicator, ← weighted_push]
    change (∑ x ∈ Finset.univ.filter _, w x) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : 0 < w x
    · by_cases hf : φ x ∈ F <;> simp [hx,hf]
    · simp [le_antisymm (le_of_not_gt hx) (hw x)]
  rw [← coeff]
  exact hind I hi

/-- The lifting capacity may be smaller than the original capacity. Its total
need only be large enough to supply the chosen target half. -/
theorem lift_mask (φ : V → T) (w cap : V → ℝ) (t : T → ℝ)
    (hc : ∀ x, 0 ≤ cap x ∧ cap x ≤ w x) (hgood : GoodOn φ cap)
    (ht : ∀ b, 0 ≤ t b ∧ t b ≤ push φ cap b)
    (hm : (∑ b, t b) = 1/2) (he : 25 * W160RobustHalf.energy rel t ≤ 1) : SparseMask w := by
  obtain ⟨s,hs,hpush⟩ := lift_capacity φ cap t (fun x => (hc x).1) ht
  have hmass : (∑ x, s x) = 1/2 := by rw [← push_total φ s, hpush, hm]
  have energy_bound := dominated φ cap s (fun x => (hc x).1) hs hgood
  rw [hpush] at energy_bound
  apply mask_of_half w s (fun x => ⟨(hs x).1, (hs x).2.trans (hc x).2⟩) hmass
  linarith

def originalSlot : V → ℕ
  | .inl i => i.val
  | .inr i => 8 + i.val

def select (i : Fin 3) : Fin 8 → Fin 5 :=
  (![![0,0,1,2,2,3,4,4], ![0,1,1,2,2,3,4,4], ![0,1,1,2,3,3,4,4]] :
    Fin 3 → Fin 8 → Fin 5) i

def fold (i : Fin 3) : V → T
  | .inl v => .inl (select i v)
  | .inr t => .inr t

def leftEnd (i : Fin 3) : V := .inl ((![1,1,4] : Fin 3 → Fin 8) i)
def rightEnd (i : Fin 3) : V := .inl ((![6,4,7] : Fin 3 → Fin 8) i)

set_option maxRecDepth 10000 in
theorem exceptional : ∀ (i : Fin 3) (x y : V), adj x y ∧ ¬rel (fold i x) (fold i y) ↔
    (x = leftEnd i ∧ y = rightEnd i) ∨ (x = rightEnd i ∧ y = leftEnd i) := by decide +kernel

theorem good_of_missing (i : Fin 3) (w : V → ℝ) (h : w (leftEnd i) = 0 ∨ w (rightEnd i) = 0) :
    GoodOn (fold i) w := by
  intro x y e hx hy
  by_contra bad
  rcases (exceptional i x y).mp ⟨e,bad⟩ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h with h | h <;> linarith

/-- If the selected target half can avoid either of the two exceptional
endpoints, its pullback has the exact target bound on a full-support graph. -/
theorem bypass_endpoint (i : Fin 3) (w : V → ℝ) (t : T → ℝ) (u : V)
    (hw : ∀ x, 0 ≤ w x) (hu : u = leftEnd i ∨ u = rightEnd i)
    (ht : ∀ b, 0 ≤ t b ∧ t b ≤ push (fold i) (fun x => if x = u then 0 else w x) b)
    (hm : (∑ b, t b) = 1/2) (he : 25 * W160RobustHalf.energy rel t ≤ 1) : SparseMask w := by
  apply lift_mask (fold i) w (fun x => if x = u then 0 else w x) t _ _ ht hm he
  · intro x
    by_cases e : x = u
    · subst x
      simp [hw u]
    · simp [e, hw x]
  · apply good_of_missing
    rcases hu with rfl | rfl
    · exact Or.inl (if_pos rfl)
    · exact Or.inr (if_pos rfl)

end W160Vega13Fold
