import Mathlib

namespace Fleet661

theorem exceptionalLag_max_energy {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ M)
    (hs : (∑ i ∈ S, f i) ≤ 1) :
    (∑ i ∈ S, (f i)^2) ≤ M := by
  calc
    (∑ i ∈ S, (f i)^2) ≤ ∑ i ∈ S, M * f i :=
      Finset.sum_le_sum fun i hi => by
        have ht := mul_le_mul_of_nonneg_right (hf i hi).2 (hf i hi).1
        nlinarith
    _ = M * ∑ i ∈ S, f i := by rw [Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hs hM
    _ = M := mul_one M

theorem exceptionalLag_max_gap (E M S m d : ℝ)
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hmin : m ≤ M)
    (hE : E ≤ M*S) (hS : S ≤ 1-d) :
    m*d ≤ M-E := by
  have h1 := mul_le_mul_of_nonneg_left hS hM
  have h2 := mul_le_mul_of_nonneg_right hmin hd
  nlinarith

theorem exceptionalLag_shift_gap_scalar (q v l E : ℝ)
    (hq : 0 < q) (hE : 0 ≤ E) (hl : l ≤ q)
    (hv : 1 ≤ q*v^2) (hpath : v^2 ≤ l*E) :
    1 ≤ q^2*E := by
  have h1 := mul_le_mul_of_nonneg_right hl hE
  have h2 := mul_le_mul_of_nonneg_left (hpath.trans h1) hq.le
  nlinarith

end Fleet661
