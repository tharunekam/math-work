import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

theorem gold_second_difference (j : ℕ) (x u v : K) :
    (x+u+v)^(2^j+1) + (x+u)^(2^j+1) + (x+v)^(2^j+1) + x^(2^j+1) =
      u^(2^j)*v + v^(2^j)*u := by
  let C := x^(2^j)*x+x^(2^j)*x+u^(2^j)*u+v^(2^j)*v+
    x^(2^j)*u+u^(2^j)*x+x^(2^j)*v+v^(2^j)*x
  calc
    _ = (C+C) + (u^(2^j)*v+v^(2^j)*u) := by
      dsimp [C]
      simp only [pow_succ,add_pow_char_pow]
      ring
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]

theorem binary_nonzero_corners (a b c d : ZMod 2) (h : a+b+c+d≠0) :
    a=0 ∨ b=0 ∨ c=0 ∨ d=0 := by
  by_contra hn
  push Not at hn
  have one_of_ne (z : ZMod 2) (hz : z ≠ 0) : z=1 := by
    fin_cases z <;> first | rfl | exact (hz rfl).elim
  obtain ⟨ha,hb,hc,hd⟩ := hn
  rw [one_of_ne a ha,one_of_ne b hb,one_of_ne c hc,one_of_ne d hd] at h
  exact h (by decide)

theorem trace_quadratic_slice_has_zero (j : ℕ) (T L₁ L₂ : K →+ ZMod 2)
    (x u v : K) (h1 : L₁ x = 1) (h2 : L₂ x = 1)
    (hu1 : L₁ u = 0) (hu2 : L₂ u = 0) (hv1 : L₁ v = 0) (hv2 : L₂ v = 0)
    (hB : T (u^(2^j)*v+v^(2^j)*u) ≠ 0) :
    ∃ y : K, L₁ y=1 ∧ L₂ y=1 ∧ T (y^(2^j+1))=0 := by
  have hsum := congrArg T (gold_second_difference j x u v)
  simp only [map_add] at hsum
  have hne : T ((x+u+v)^(2^j+1))+T ((x+u)^(2^j+1))+T ((x+v)^(2^j+1))+T (x^(2^j+1)) ≠ 0 := by
    intro hz
    apply hB
    rw [map_add]
    exact hsum.symm.trans hz
  rcases binary_nonzero_corners _ _ _ _ hne with h | h | h | h
  · exact ⟨x+u+v,by simp only [map_add,h1,hu1,hv1,add_zero],
      by simp only [map_add,h2,hu2,hv2,add_zero],h⟩
  · exact ⟨x+u,by rw [map_add,h1,hu1,add_zero],by rw [map_add,h2,hu2,add_zero],h⟩
  · exact ⟨x+v,by rw [map_add,h1,hv1,add_zero],by rw [map_add,h2,hv2,add_zero],h⟩
  · exact ⟨x,h1,h2,h⟩

omit [CharP K 2] in
theorem trace_reciprocal_gold_collision (j : ℕ) (T : K →+ ZMod 2) (ζ y : K)
    (hζ : ζ≠1) (hζp : ζ^(2^j+1)=1) (hy : T y=1) (hζy : T (ζ*y)=1)
    (hzero : T (y^(2^j+1))=0) :
    ∃ u v : K, u≠v ∧ T u⁻¹=1 ∧ T v⁻¹=1 ∧
      u^(2^j+1)=v^(2^j+1) ∧ T ((u^(2^j+1))⁻¹)=0 := by
  have hny : y≠0 := by
    intro h
    rw [h,map_zero] at hy
    exact zero_ne_one hy
  refine ⟨y⁻¹,(ζ*y)⁻¹,?_,by simpa only [inv_inv] using hy,
    by simpa only [inv_inv] using hζy,?_,?_⟩
  · intro h
    have hz : y=ζ*y := inv_injective h
    exact hζ (mul_right_cancel₀ hny (hz.symm.trans (one_mul y).symm))
  · rw [inv_pow, inv_pow, mul_pow, hζp, one_mul]
  · simpa only [inv_pow, inv_inv] using hzero

end MathFleet.W23.A401119
