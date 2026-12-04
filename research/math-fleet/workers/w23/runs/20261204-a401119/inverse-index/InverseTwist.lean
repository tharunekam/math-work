import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.InverseTwistCore
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

theorem inverse_twist_tag (d : ℕ) (x : K) :
    (x ^ 2 + x) ^ (d + 1) = x ^ (d + 1) * (x + 1) ^ (d + 1) := by
  rw [← mul_pow, show x ^ 2 + x = x * (x + 1) by ring]

theorem inverse_twist_cleared_derivative (d : ℕ) (x : K) :
    ((x + 1) ^ d + x ^ d) * (x * (x + 1)) =
      (x + 1) ^ (d + 1) * x + x ^ (d + 1) * (x + 1) := by
  simp only [pow_succ]
  ring

theorem inverse_twist_derivative {d : ℕ} {x t a b : K} (ht : t ≠ 0)
    (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) (ha : x ^ (d+1) = a)
    (hb : (x+1) ^ (d+1) = b) (he : x*(x+1) = t*(b*x + a*(x+1))) :
    (x+1)^d+x^d = t⁻¹ := by
  apply mul_right_cancel₀ (mul_ne_zero hx hx1)
  calc
    _ = b*x + a*(x+1) := by rw [inverse_twist_cleared_derivative,ha,hb]
    _ = t⁻¹ * (x*(x+1)) := by rw [he,← mul_assoc,inv_mul_cancel₀ ht,one_mul]

end

section

theorem inverse_twist_six_of_character_point {n m d : ℕ}
    {x y t η : GaloisField 2 n}
    (ht : t ≠ 0) (htfix : iterateFrobenius (GaloisField 2 n) 2 m t = t)
    (hη : η ≠ 1) (hηq : iterateFrobenius (GaloisField 2 n) 2 m η ≠ η)
    (hx : x ^ (d+1) = 1) (hx1 : (x+1) ^ (d+1) = η)
    (hy : y ^ (d+1) = 1) (hy1 : (y+1) ^ (d+1) = 1)
    (he : x*(x+1) = t*(η*x + (x+1))) (hb : y*(y+1) = t) :
    6 ≤ OMA.S_oeis_a401119.diffUnif n d := by
  let F := iterateFrobenius (GaloisField 2 n) 2 m
  change F t = t at htfix
  change F η ≠ η at hηq
  have hη0 : η ≠ 0 := by
    intro e
    exact hηq (by rw [e,map_zero])
  have hη1 : F η ≠ 1 := by
    intro e
    exact hη (F.injective (e.trans (map_one F).symm))
  have x0 : x ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : d+1 ≠ 0)] at hx
    exact zero_ne_one hx
  have x1 : x + 1 ≠ 0 := by
    intro e
    exact hη0 (hx1.symm.trans (by simp [e]))
  have y0 : y ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : d+1 ≠ 0)] at hy
    exact zero_ne_one hy
  have y1 : y + 1 ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : d+1 ≠ 0)] at hy1
    exact zero_ne_one hy1
  have dx := inverse_twist_derivative ht x0 x1 hx hx1 (by simpa only [one_mul] using he)
  have dy := inverse_twist_derivative ht y0 y1 hy hy1 (by
    simpa only [one_mul,← add_assoc,CharTwo.add_self_eq_zero,zero_add,mul_one] using hb)
  have df : (F x + 1)^d + (F x)^d = t⁻¹ := by
    simpa only [map_add,map_pow,map_one,map_inv₀,htfix] using congrArg (fun z => F z) dx
  have tx : (x^2+x)^(d+1)=η := by rw [inverse_twist_tag,hx,hx1,one_mul]
  have tf : ((F x)^2+F x)^(d+1)=F η := by
    simpa only [map_add,map_pow] using congrArg (fun z => F z) tx
  have ty : (y^2+y)^(d+1)=1 := by rw [inverse_twist_tag,hy,hy1,one_mul]
  have distinct {r s a b : GaloisField 2 n} (hr : r^(d+1)=a) (hs : s^(d+1)=b)
      (hn : a≠b) : r≠s :=
    fun e => hn (hr.symm.trans ((congrArg (fun z : GaloisField 2 n => z^(d+1)) e).trans hs))
  exact (six_fiber_of_three_pairs d t⁻¹ x (F x) y dx df dy
    (distinct tx tf hηq.symm) (distinct tx ty hη) (distinct tf ty hη1)).trans
    (ncard_differenceFiber_le_diffUnif n d 1 t⁻¹ one_ne_zero)

end

end MathFleet.W23.A401119
