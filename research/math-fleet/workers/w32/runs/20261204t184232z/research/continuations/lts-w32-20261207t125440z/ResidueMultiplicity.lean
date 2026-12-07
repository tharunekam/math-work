import Mathlib

namespace Fleet661

theorem rationalHeight_group_budget (s m R M t : ℝ)
    (ht : 0 < t) (hR : 0 ≤ R) (hsm : s ≤ m)
    (hslot : s ≤ 3*M*t) :
    s*(1+2*R/t) ≤ m+6*M*R := by
  have h : s/t ≤ 3*M := (div_le_iff₀ ht).2 hslot
  calc
    s*(1+2*R/t) = s + 2*R*(s/t) := by ring
    _ ≤ m + 2*R*(3*M) := add_le_add hsm
      (mul_le_mul_of_nonneg_left h (by positivity))
    _ = m+6*M*R := by ring

theorem rationalHeight_energy_bound (N K E T : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hT : 0 < T)
    (hCS : N^2/4 ≤ K*E) (hE : E ≤ N*T) :
    N ≤ 4*K*T := by
  by_cases hn : N = 0
  · rw [hn]
    positivity
  · have hn' : 0 < N := lt_of_le_of_ne hN (Ne.symm hn)
    have h := mul_le_mul_of_nonneg_left hE hK
    have hmul : N*N ≤ (4*K*T)*N := by nlinarith [hCS, h]
    exact (mul_le_mul_right hn').mp hmul

end Fleet661
