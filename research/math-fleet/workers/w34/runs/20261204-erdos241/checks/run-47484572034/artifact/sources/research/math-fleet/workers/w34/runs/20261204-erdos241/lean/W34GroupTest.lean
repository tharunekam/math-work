import W34GroupSigned

/-! # Group-valued test functions for the exact signed-fiber identity -/

open scoped BigOperators

namespace W34GroupTest

open W34GroupSigned

variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]

theorem test_fibers (A : Finset G) (w : G → H) :
    (∑ x : G, ((tripleFiber A x).card:ℤ) • w x) =
      ∑ p ∈ (A ×ˢ A) ×ˢ A, w (signedValue p) := by
  classical
  calc
    _ = ∑ x : G, ∑ p ∈ (A ×ˢ A) ×ˢ A, if signedValue p=x then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      simp [tripleFiber]
    _ = ∑ p ∈ (A ×ˢ A) ×ˢ A, ∑ x : G, if signedValue p=x then w x else 0 :=
      Finset.sum_comm
    _ = _ := by simp

omit [AddCommGroup G] in
theorem test_indicator (D : Finset G) (w : G → H) :
    (∑ x : G, indicator D x • w x) = ∑ x ∈ D, w x := by
  classical
  calc
    _ = ∑ x : G, if x ∈ D then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : x ∈ D <;> simp [indicator,h]
    _ = _ := by simp

omit [Fintype G] in
theorem test_doubled {A : Finset G} (hB3 : IsB3 A) (w : G → H) :
    (∑ x ∈ doubledImage A, w x) = ∑ a ∈ A, ∑ b ∈ A, w (a+a-b) := by
  classical
  rw [doubledImage,Finset.sum_image (doubled_sub_injOn hB3)]
  simp only [Finset.sum_product]

theorem perfect_test {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (w : G → H) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, w (a+b-c)) +
      (∑ a ∈ A, ∑ b ∈ A, w (a+a-b)) =
      (2:ℤ) • (∑ x : G, w x) + (2*(A.card:ℤ)-2) • (∑ a ∈ A, w a) := by
  classical
  have he (x : G) :
      ((tripleFiber A x).card:ℤ) • w x =
        (2:ℤ) • (indicator (signedSupport A) x • w x) -
        indicator (doubledImage A) x • w x +
        (2*(A.card:ℤ)-2) • (indicator A x • w x) := by
    rw [signed_fiber_indicator_identity hB3]
    simp only [add_zsmul, sub_zsmul, mul_zsmul]
    abel
  have hs : (∑ x : G, ((tripleFiber A x).card:ℤ) • w x) =
      ∑ x : G, ((2:ℤ) • (indicator (signedSupport A) x • w x) -
        indicator (doubledImage A) x • w x +
        (2*(A.card:ℤ)-2) • (indicator A x • w x)) :=
    Finset.sum_congr rfl (fun x _ => he x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    test_indicator, test_fibers, hS, test_doubled hB3, Finset.sum_product, signedValue] at hs
  rw [hs]
  abel

end W34GroupTest
