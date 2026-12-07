import W9061584.PowerLink

namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

/-- The complementary proper divisors sum to n after deleting a subset of excess weight. -/
theorem pseudo_of_subset {n : ℕ} {D : Finset ℕ} (P : Problem n) (hd : D ⊆ n.properDivisors)
    (hs : ∑ d ∈ D, d = sigma 1 n - 2*n) : n.Pseudoperfect := by
  refine ⟨P.abundant.pos, n.properDivisors \ D, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f:=fun d : ℕ => d) hd
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  have ha := Nat.abundant_iff_sum_divisors.mp P.abundant
  rw [sigma_one_apply] at hs
  omega

theorem cofactor_quantities {n a δ : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n a ps)
    (hδ : sigma 1 n = 2*n + δ) :
    0 < sigma 1 a ∧ 0 < numProd n ps ∧ numProd n ps ≤ (limit-1)/a ∧
    sigma 1 a * sigProd n ps = (2*a)*numProd n ps + δ ∧
      (2*a*numProd n ps+δ)/(sigma 1 a) = sigProd n ps := by
  have ha := h.m_pos P
  have hr := numProd_pos (n:=n) h.prime
  have hs : 0 < sigma 1 a := by
    have hab := P.abund
    rw [h.sigma_eq] at hab
    by_contra! hz
    have hz0 : sigma 1 a = 0 := by omega
    rw [hz0,Nat.zero_mul] at hab
    omega
  have htime := P.size
  change n < limit at htime
  have htop : numProd n ps ≤ (limit-1)/a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm,←h.eq_mul]
    omega
  have heq : sigma 1 a*sigProd n ps = (2*a)*numProd n ps+δ := by
    rw [←h.sigma_eq, mul_assoc,←h.eq_mul,hδ]
  refine ⟨hs,hr,htop,heq,?_⟩
  rw [←heq,Nat.mul_div_cancel_left _ hs]

theorem root_exponent_bound {n : ℕ} (P : Problem n) :
    n.factorization 3 ≤ 44 := by
  have hd := Nat.ordProj_dvd n 3
  change 3^(n.factorization 3) ∣ n at hd
  have hle := Nat.le_of_dvd P.abundant.pos hd
  by_contra! hs
  have hpow : 3^45 ≤ 3^(n.factorization 3) :=
    Nat.pow_le_pow_right (by decide) hs
  have hfixed : LIMIT ≤ 3^45 := by decide +kernel
  exact (not_le_of_gt P.size) (hfixed.trans (hpow.trans hle))

end W9061584.Search
