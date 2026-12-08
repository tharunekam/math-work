import PrimeFieldTrace

namespace Erdos132.FourElementTrace

theorem fourth_power {K : Type*} [Field K] [CharP K 2] (x y : K) :
    (x + y)^4 = x^4 + y^4 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  calc
    (x + y)^4 = ((x + y)^2)^2 := by ring
    _ = (x^2)^2 + (y^2)^2 := by rw [add_pow_char, add_pow_char]
    _ = x^4 + y^4 := by ring

theorem third_or_fifth {K : Type*} [Field K] [CharP K 2] {x : K} (hx : x ≠ 0)
    (h : (x + x⁻¹)^4 = x + x⁻¹) : x^3 = 1 ∨ x^5 = 1 := by
  have fixed : x^4 + (x^4)⁻¹ = x + x⁻¹ := by
    simpa only [fourth_power, inv_pow] using h
  rcases Erdos132.PrimeFieldTrace.same_trace hx (pow_ne_zero 4 hx) fixed with h | h
  · left
    have p : x * (x^3 - 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left hx)
  · right
    calc
      x^5 = x^4*x := by ring
      _ = 1 := by rw [h, inv_mul_cancel₀ hx]

theorem common_root {K : Type*} [CommMonoid K] {x : K}
    (h3 : x^3 = 1) (h5 : x^5 = 1) : x = 1 := by
  calc
    x = x*x^5 := by rw [h5, mul_one]
    _ = (x^3)^2 := by simp [pow_succ, mul_assoc]
    _ = 1 := by rw [h3, one_pow]

theorem no_mixed_pair {K : Type*} [CommMonoid K] {x y : K}
    (hx : x^3 = 1) (hy : y^5 = 1)
    (h : (x*y)^3 = 1 ∨ (x*y)^5 = 1) : x = 1 ∨ y = 1 := by
  rcases h with h | h
  · right
    exact common_root (by simpa only [mul_pow, hx, one_mul] using h) hy
  · left
    exact common_root hx (by simpa only [mul_pow, hy, mul_one] using h)

theorem uniform_exponent {K : Type*} [CommMonoid K] (S : Set K)
    (single : ∀ x ∈ S, x^3 = 1 ∨ x^5 = 1)
    (pair : ∀ x ∈ S, ∀ y ∈ S, (x*y)^3 = 1 ∨ (x*y)^5 = 1) :
    (∀ x ∈ S, x^3 = 1) ∨ (∀ x ∈ S, x^5 = 1) := by
  classical
  by_cases h : ∀ x ∈ S, x^3 = 1
  · exact Or.inl h
  · push_neg at h
    obtain ⟨y, hy, h3⟩ := h
    have h5 := (single y hy).resolve_left h3
    right
    intro x hx
    rcases single x hx with x3 | x5
    · rcases no_mixed_pair x3 h5 (pair x hx y hy) with ex | ey
      · simp [ex]
      · exact False.elim (h3 (by simp [ey]))
    · exact x5

def dot (a b : ℝ × ℝ) : ℝ := a.1*b.1+a.2*b.2
def det (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

theorem product_trace_numerator (a b c d : ℝ × ℝ) :
    dot a b * dot c d - det a b * det c d =
      dot a b * dot c d - dot a c * dot b d + dot a d * dot b c := by
  unfold dot det
  ring

#print axioms fourth_power
#print axioms third_or_fifth
#print axioms common_root
#print axioms no_mixed_pair
#print axioms uniform_exponent
#print axioms product_trace_numerator

end Erdos132.FourElementTrace
