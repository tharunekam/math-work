import W34GroupSmooth

/-! # The signed B3 bound tested against a nonnegative function -/

open scoped BigOperators

namespace W34SmoothFibers

open W34GroupSigned W34GroupSmooth

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem real_fiber_cap {A : Finset G} (hB3 : IsB3 A) (t : G) :
    ((tripleFiber A t).card:ℝ) ≤ 2 + (if t ∈ A then 2*(A.card:ℝ)-2 else 0) := by
  have hz : ((tripleFiber A t).card:ℤ) ≤
      2 + (if t ∈ A then 2*(A.card:ℤ)-2 else 0) := by
    rw [signed_fiber_indicator_identity hB3]
    unfold indicator
    split_ifs <;> omega
  by_cases h : t ∈ A
  · simp only [if_pos h] at hz ⊢
    exact_mod_cast hz
  · simp only [if_neg h] at hz ⊢
    exact_mod_cast hz

theorem sum_by_fibers (A : Finset G) (k : G → ℝ) :
    ∑ p ∈ (A ×ˢ A) ×ˢ A, k (signedValue p) =
      ∑ t : G, ((tripleFiber A t).card:ℝ)*k t := by
  classical
  calc
    _ = ∑ p ∈ (A ×ˢ A) ×ˢ A, ∑ t : G, if signedValue p = t then k t else 0 := by simp
    _ = ∑ t : G, ∑ p ∈ (A ×ˢ A) ×ˢ A, if signedValue p = t then k t else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter]
      simp [tripleFiber]

theorem third_by_fibers (A : Finset G) (w : G → ℝ) (x : G) :
    forward A (forward A (backward A w)) x =
      ∑ t : G, ((tripleFiber A t).card:ℝ)*w (x+t) := by
  rw [← sum_by_fibers A (fun t => w (x+t))]
  simp only [forward, backward, Finset.sum_product, signedValue]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  abel

theorem weighted_cap {A : Finset G} (hB3 : IsB3 A) {w : G → ℝ}
    (hw : ∀ x, 0 ≤ w x) (x : G) :
    forward A (forward A (backward A w)) x ≤
      2*(∑ t : G, w t)+(2*(A.card:ℝ)-2)*forward A w x := by
  classical
  let c : ℝ := 2*(A.card:ℝ)-2
  have hind : (∑ t : G, (if t ∈ A then c else 0)*w (x+t)) =
      c*forward A w x := by
    calc
      _ = ∑ t : G, if t ∈ A then c*w (x+t) else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h : t ∈ A <;> simp [h]
      _ = ∑ t ∈ A, c*w (x+t) := by simp
      _ = _ := by rw [forward, Finset.mul_sum]
  have hx : (∑ t : G, w (x+t)) = ∑ t : G, w t := by
    simpa only [add_comm x] using sum_translate w x
  calc
    _ = ∑ t : G, ((tripleFiber A t).card:ℝ)*w (x+t) := third_by_fibers A w x
    _ ≤ ∑ t : G, (2+(if t ∈ A then c else 0))*w (x+t) :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (real_fiber_cap hB3 t) (hw _))
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hind, hx, c]

end W34SmoothFibers
