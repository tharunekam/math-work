import HookContentAlgorithm
import StandardMoves
import Mathlib.Logic.Encodable.Basic

namespace TableauFleet

open OMA.S_mo_270482

/-- Positive ranks on the diagram and distinct negative sentinels off it give
an injective total grid for the coarse comparison theorems. -/
def paddedRank (s : Finset Cell) (labels : Labeling s) (c : Cell) : ℤ :=
  if h : c ∈ s then ((labels ⟨c, h⟩).val : ℤ) + 1 else -(Encodable.encode c : ℤ) - 1

theorem paddedRank_injective (s : Finset Cell) (labels : Labeling s) :
    Function.Injective (paddedRank s labels) := by
  intro a b hab
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · simp only [paddedRank, dif_pos ha, dif_pos hb] at hab
    have he : labels ⟨a, ha⟩ = labels ⟨b, hb⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (labels.injective he)
  · simp only [paddedRank, dif_pos ha, dif_neg hb] at hab
    omega
  · simp only [paddedRank, dif_neg ha, dif_pos hb] at hab
    omega
  · simp only [paddedRank, dif_neg ha, dif_neg hb] at hab
    exact Encodable.encode_injective (by omega)

theorem paddedRank_inside (s : Finset Cell) (labels : Labeling s) (c : ↥s) :
    1 ≤ paddedRank s labels c.val ∧ paddedRank s labels c.val ≤ s.card := by
  have hu := (labels c).isLt
  simp only [paddedRank, dif_pos c.property]
  omega

theorem paddedRank_swap (s : Finset Cell) (labels : Labeling s) (a b : ↥s) :
    paddedRank s ((Equiv.swap a b).trans labels) =
      swapEntries a.val b.val (paddedRank s labels) := by
  funext c
  by_cases hc : c ∈ s
  · let C : ↥s := ⟨c, hc⟩
    by_cases hca : C = a
    · have hval := congrArg Subtype.val hca
      change c = a.val at hval
      subst c
      simp [paddedRank, swapEntries, a.property, b.property]
    by_cases hcb : C = b
    · have hval := congrArg Subtype.val hcb
      change c = b.val at hval
      subst c
      have hba : b.val ≠ a.val := fun he => hca (Subtype.ext he)
      simp [paddedRank, swapEntries, a.property, b.property, hba]
    · have hca' : c ≠ a.val := fun he => hca (Subtype.ext he)
      have hcb' : c ≠ b.val := fun he => hcb (Subtype.ext he)
      simp [paddedRank, swapEntries, hc, hca', hcb', Equiv.swap_apply_of_ne_of_ne hca hcb, C]
  · have hca : c ≠ a.val := fun he => hc (he ▸ a.property)
    have hcb : c ≠ b.val := fun he => hc (he ▸ b.property)
    simp [paddedRank, swapEntries, hc, hca, hcb]

/-- A multiple of every positive rank lies inside the signed content interval
as soon as the spacing is larger than every occupied row number. -/
def liftRankContent (s : Finset Cell) (labels : Labeling s) (spacing : ℕ)
    (rows : ∀ c ∈ s, c.1 < spacing) : HCSignedContent (spacing * (s.card + 1)) s :=
  fun c => ⟨(spacing : ℤ) * paddedRank s labels c.val, by
    obtain ⟨hl, hu⟩ := paddedRank_inside s labels c
    have hrow := rows c.val c.property
    have hn : 0 ≤ (spacing : ℤ) := by positivity
    have low := mul_le_mul_of_nonneg_left hl hn
    have high := mul_le_mul_of_nonneg_left hu hn
    simp only [mul_one] at low
    push_cast
    constructor
    · omega
    · rw [mul_add, mul_one]
      omega⟩

/-- A standard filling lifted with positive spacing is an actual bounded
semistandard tableau. Its registered off-diagram value is one. -/
def liftRankTableau (shape : YoungDiagram) (T : StandardTableau shape.cells)
    (spacing : ℕ) (pos : 0 < spacing) : HCTableau shape (spacing * (shape.card + 1)) where
  entry i j := if (i,j) ∈ shape.cells then (spacing : ℤ) * paddedRank shape.cells T.val (i,j) else 1
  positive i j := by
    by_cases h : (i,j) ∈ shape.cells
    · simp only [if_pos h]
      have hl := (paddedRank_inside shape.cells T.val ⟨(i,j),h⟩).1
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ (spacing : ℤ) by positivity)
      simp only [mul_one] at this
      omega
    · simp [h]
  bounded i j h := by
    have hc : (i,j) ∈ shape.cells := h
    simp only [if_pos hc]
    have hu := (paddedRank_inside shape.cells T.val ⟨(i,j),hc⟩).2
    have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ (spacing : ℤ) by positivity)
    change _ ≤ ((spacing * (shape.cells.card + 1) : ℕ) : ℤ)
    calc
      _ ≤ (spacing : ℤ) * (shape.cells.card : ℤ) := hm
      _ ≤ ((spacing * (shape.cells.card + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left spacing (Nat.le_succ shape.cells.card)
  rows {i j₁ j₂} hj h := by
    have hr : (i,j₁) ∈ shape.cells := shape.up_left_mem le_rfl hj.le h
    have hs : (i,j₂) ∈ shape.cells := h
    simp only [if_pos hr, if_pos hs, paddedRank, dif_pos hr, dif_pos hs]
    have hh := T.property.1 ⟨(i,j₁),hr⟩ ⟨(i,j₂),hs⟩ rfl hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (Nat.succ_le_succ (Fin.le_def.mp hh.le))
  cols {i₁ i₂ j} hi h := by
    have hr : (i₁,j) ∈ shape.cells := shape.up_left_mem hi.le le_rfl h
    have hs : (i₂,j) ∈ shape.cells := h
    simp only [if_pos hr, if_pos hs, paddedRank, dif_pos hr, dif_pos hs]
    have hh := T.property.2 ⟨(i₁,j),hr⟩ ⟨(i₂,j),hs⟩ rfl hi
    apply mul_lt_mul_of_pos_left _ (by exact_mod_cast pos)
    exact_mod_cast (Nat.succ_lt_succ (Fin.lt_def.mp hh))
  outside i j h := by
    have hc : (i,j) ∉ shape.cells := h
    simp [hc]

end TableauFleet
