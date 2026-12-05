import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic

namespace Erdos77TriangleSharpness

/-- The corners are ordered by row, then column. -/
structure Grid (α : Type*) where
  tl : α
  tr : α
  bl : α
  br : α
  deriving DecidableEq

def transpose {α : Type*} (s : Grid α) : Grid α := ⟨s.tl, s.bl, s.tr, s.br⟩

def orient {α : Type*} (swap : Bool) (s : Grid α) : Grid α :=
  if swap then transpose s else s

@[simp] theorem transpose_twice {α : Type*} (s : Grid α) :
    transpose (transpose s) = s := rfl

def hits (s : Grid Bool) : Bool := (s.tl || s.bl) && (s.tr || s.br)

def safe (s : Grid Bool) : Bool := !((s.tl && s.tr) || (s.bl && s.br))

def cost {α : Type*} [Zero α] [Add α] (w : Grid α) (s : Grid Bool) : α :=
  ((if s.tl then w.tl else 0) + (if s.bl then w.bl else 0)) +
    ((if s.tr then w.tr else 0) + (if s.br then w.br else 0))

theorem cost_transpose {α : Type*} [AddCommMonoid α] (w : Grid α) (s : Grid Bool) :
    cost (transpose w) (transpose s) = cost w s := by
  unfold cost transpose
  exact add_add_add_comm _ _ _ _

def additive (a b x y : ℝ) : Grid ℝ := ⟨a+x, a+y, b+x, b+y⟩

theorem transpose_additive (a b x y : ℝ) :
    transpose (additive a b x y) = additive x y a b := by
  simp only [transpose, additive, add_comm a x, add_comm a y, add_comm b x, add_comm b y]

private theorem column_lower (p q : Bool) (m x y : ℝ) (hy : 0 ≤ y)
    (hx' : m ≤ x) (hy' : m ≤ y) (selected : (p || q) = true) :
    m ≤ (if p then x else 0) + (if q then y else 0) := by
  cases p <;> cases q
  · contradiction
  · simpa using hy'
  · simpa using hx'
  · simpa using hx'.trans (le_add_of_nonneg_right hy)

/-- Picking the cheapest row in both columns produces a bad global minimum. -/
theorem additive_bad_minimum (a b x y : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ S : Grid Bool, hits S = true ∧ safe S = false ∧
      ∀ T, hits T = true → cost (additive a b x y) S ≤ cost (additive a b x y) T := by
  have lower (r : ℝ) (hra : r ≤ a) (hrb : r ≤ b) (T : Grid Bool)
      (ht : hits T = true) : (r+x)+(r+y) ≤ cost (additive a b x y) T := by
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp ht
    exact add_le_add
      (column_lower T.tl T.bl (r+x) (a+x) (b+x) (add_nonneg hb hx)
        (add_le_add hra le_rfl) (add_le_add hrb le_rfl) left)
      (column_lower T.tr T.br (r+y) (a+y) (b+y) (add_nonneg hb hy)
        (add_le_add hra le_rfl) (add_le_add hrb le_rfl) right)
  rcases le_total a b with h | h
  · refine ⟨⟨true, true, false, false⟩, rfl, rfl, ?_⟩
    intro T ht
    simpa only [cost, additive, if_true, if_false, Bool.false_eq_true, add_zero]
      using lower a le_rfl h T ht
  · refine ⟨⟨false, false, true, true⟩, rfl, rfl, ?_⟩
    intro T ht
    simpa only [cost, additive, if_true, if_false, Bool.false_eq_true, zero_add]
      using lower b h le_rfl T ht

/-- Every positive endpoint-additive profile has a bad minimum in either orientation. -/
theorem additive_bad_either (swap : Bool) (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    ∃ S : Grid Bool, hits (orient swap S) = true ∧ safe (orient swap S) = false ∧
      ∀ T, hits (orient swap T) = true →
        cost (additive a b x y) S ≤ cost (additive a b x y) T := by
  cases swap with
  | false => exact additive_bad_minimum a b x y hb.le hx.le hy.le
  | true =>
    obtain ⟨S, hs, hb', hmin⟩ := additive_bad_minimum x y a b hy.le ha.le hb.le
    refine ⟨transpose S, hs, hb', ?_⟩
    intro T hT
    have h := hmin (transpose T) hT
    rw [← transpose_additive a b x y] at h
    rw [← cost_transpose (additive a b x y) (transpose S), transpose_twice]
    rw [cost_transpose] at h
    exact h

def matching : Grid Bool := ⟨true, false, false, true⟩

/-- Positive offsets (5,1), (1,5) and factors (1,3), (3,1). -/
def oneInteraction : Grid Nat :=
  ⟨5+1+1*3, 5+5+1*1, 1+1+3*3, 1+5+3*1⟩

theorem interaction_prices : oneInteraction = ⟨9,11,11,9⟩ := by decide

theorem matching_good (swap : Bool) :
    hits (orient swap matching) = true ∧ safe (orient swap matching) = true := by
  decide +revert

/-- One common, strictly positive profile makes the good matching uniquely
cheapest among every hitting set in both orientations. -/
theorem matching_unique_minimum (swap : Bool) (S : Grid Bool)
    (h : hits (orient swap S) = true) (hne : S ≠ matching) :
    cost oneInteraction matching < cost oneInteraction S := by
  obtain ⟨a,b,c,d⟩ := S
  decide +revert

/-- Undirected adjacency of the five-cycle on cyclically numbered vertices. -/
def cycle5 (i j : Fin 5) : Bool :=
  decide ((i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val)

theorem cycle5_avoids :
    ∀ i j k : Fin 5, i < j → j < k →
      ¬ (cycle5 i j = cycle5 i k ∧ cycle5 i k = cycle5 j k) := by decide

theorem cycle5_selected_edges : cycle5 0 1 = true ∧ cycle5 0 2 = false := by decide

/-- The old edge 01 is red, the new edge 23 is blue, and the off-matching
crossing edges 03 and 12 are red. -/
def painted4 (i j : Fin 4) : Bool :=
  decide ((min i j, max i j) ∈ ([(0,1), (0,3), (1,2)] : List (Fin 4 × Fin 4)))

theorem painted4_avoids :
    ∀ i j k : Fin 4, i < j → j < k →
      ¬ (painted4 i j = painted4 i k ∧ painted4 i k = painted4 j k) := by decide

theorem painted4_matches_interface : painted4 0 1 = true ∧ painted4 2 3 = false ∧
    (⟨!painted4 0 2, !painted4 0 3, !painted4 1 2, !painted4 1 3⟩ : Grid Bool) =
      matching := by decide

#print axioms additive_bad_either
#print axioms interaction_prices
#print axioms matching_good
#print axioms matching_unique_minimum
#print axioms cycle5_avoids
#print axioms cycle5_selected_edges
#print axioms painted4_avoids
#print axioms painted4_matches_interface

end Erdos77TriangleSharpness
