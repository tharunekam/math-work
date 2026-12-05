import Mathlib

/-! The weighted nine-vertex sparse-half theorem, including zero weights and closed independent-set bounds. -/
namespace W160NineRouting
open scoped BigOperators
open W160NineMeaning W160LinearMeaning

def subset (mask : ℕ) : Finset V := Finset.univ.filter (fun x => mask.testBit x.val)

def unitOK (word : ℕ) (i : V) : Bool := (List.range 9).all (fun x =>
  decide (coeff word x = if i.val = x then 1 else 0))

theorem unit_row (word : ℕ) (i : V) (w : V → ℝ) (h : unitOK word i = true) :
    eval word w = w i := by
  simp only [unitOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  unfold eval
  calc
    _ = ∑ x : V, if i = x then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [h x.val x.isLt]
      by_cases hix : i = x
      · subst x
        simp
      · have hv : i.val ≠ x.val := fun hv => hix (Fin.ext hv)
        simp [hix,hv]
    _ = _ := by simp

def boundOK (word mask : ℕ) : Bool := (List.range 9).all (fun x =>
  decide (coeff word x = if mask.testBit x then -3 else 2))

theorem independent_row (word mask : ℕ) (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (h : boundOK word mask = true) (hw : (∑ x ∈ subset mask, w x) ≤ 2/5) :
    0 ≤ eval word w := by
  simp only [boundOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have ht : (∑ x : V, if x ∈ subset mask then w x else 0) = ∑ x ∈ subset mask, w x := by
    have he : Finset.univ.filter (fun x : V => x ∈ subset mask) = subset mask := by ext x; simp
    rw [← Finset.sum_filter, he]
  have he : eval word w = 2 * (∑ x, w x) - 5 * (∑ x ∈ subset mask, w x) := by
    rw [← ht]
    simp only [eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [h x.val x.isLt]
    cases hx : mask.testBit x.val <;> simp [subset, hx] <;> ring
  rw [he, hm]
  linarith

theorem nine_vertex_sparse_half (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : (∑ x, w x) = 1)
    (hind : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ rel x y) → (∑ x ∈ S, w x) ≤ 2/5) :
    ∃ t : V → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x, t x) = 1/2 ∧
      W160Interpolation.edge rel t t ≤ 1/25 := by
  apply sparse_of_base w hm
  intro r hr
  simp only [baseRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [unit_row 9150170671482913 0 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150170671482976 1 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150170671487008 2 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150170671745056 3 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150170688260128 4 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150171745224736 5 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9150239390959648 6 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9154568717994016 7 w (by decide +kernel)]
    exact hw _
  · rw [unit_row 9431645648193568 8 w (by decide +kernel)]
    exact hw _
  · exact independent_row 9722056337119069 15 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9722056254564189 19 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9722050969720989 37 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9722050885855389 49 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9721712739755874 74 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9721712657180514 82 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9700066104563874 140 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9700060737165474 164 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 9699722507200674 200 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 8314676002302114 304 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 8314337773627554 336 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 8292685853632674 416 w hm (by decide +kernel)
      (hind _ (by decide +kernel))
  · exact independent_row 8292347624958114 448 w hm (by decide +kernel)
      (hind _ (by decide +kernel))

end W160NineRouting
