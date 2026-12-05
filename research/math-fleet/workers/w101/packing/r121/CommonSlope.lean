import Mathlib

open scoped BigOperators

namespace OblongPacking

private theorem variance_lower_bound {n : ℕ} (x : Fin n → ℤ) (hx : Function.Injective x) :
    (n : ℤ) * (n - 1 : ℤ) ≤
      2 * ((n : ℤ) * (∑ i, x i ^ 2) - (∑ i, x i) ^ 2) := by
  classical
  have lower (i j : Fin n) : (if j = i then 0 else 1 : ℤ) ≤ (x i - x j)^2 := by
    by_cases hij : j = i
    · simp [hij]
    · simp only [if_neg hij]
      have hne : x i ≠ x j := fun h => hij (hx h).symm
      rcases lt_or_gt_of_ne hne with h | h
      · have hd : x i - x j ≤ -1 := by omega
        nlinarith [sq_nonneg (x i - x j + 1)]
      · have hd : 1 ≤ x i - x j := by omega
        nlinarith [sq_nonneg (x i - x j - 1)]
  have indicator (i : Fin n) :
      (∑ j : Fin n, (if j = i then 0 else 1 : ℤ)) = (n : ℤ) - 1 := by
    calc
      _ = ∑ j : Fin n, (1 - (if j = i then 1 else 0) : ℤ) := by
        apply Finset.sum_congr rfl
        intro j _
        split <;> norm_num
      _ = _ := by simp [Finset.sum_sub_distrib]
  have squares (i : Fin n) :
      (∑ j : Fin n, (x i - x j)^2) =
        (n : ℤ) * (x i)^2 - (2*x i)*(∑ j, x j) + ∑ j, x j^2 := by
    calc
      _ = ∑ j : Fin n, ((x i)^2 - (2*x i)*(x j) + (x j)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (if j = i then 0 else 1 : ℤ) := by
      simp [indicator, nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => lower i j
    _ = _ := by
      simp_rw [squares]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- A fixed affine dissection into distinct oblong labels cannot give every tile
the same nonzero slope as the size parameter varies. The three area tests alone
already suffice. -/
theorem no_common_slope {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℤ)
    (hx : Function.Injective x) (a b d : ℤ) (ha : a ≠ 0) :
    ¬ ∀ t ∈ ({0, 1, 2} : Finset ℤ),
      (∑ i : Fin n, (a*t+x i)*(a*t+x i+1)) = (b*t+d)*(b*t+d+1) := by
  classical
  intro h
  set S : ℤ := ∑ i, x i
  set Q : ℤ := ∑ i, (x i)^2
  have area (t : ℤ) (ht : t ∈ ({0,1,2} : Finset ℤ)) :
      (n : ℤ)*((a*t)^2+a*t) + (2*a*t+1)*S + Q = (b*t+d)*(b*t+d+1) := by
    rw [← h t ht]
    calc
      _ = ∑ i : Fin n, (((a*t)^2+a*t) + (2*a*t+1)*x i + (x i)^2) := by
        simp [S, Q, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  have e0 := area 0 (by simp)
  have e1 := area 1 (by simp)
  have e2 := area 2 (by simp)
  have c0 : Q+S = d*(d+1) := by nlinarith only [e0]
  have c1 : a*(2*S+n) = b*(2*d+1) := by nlinarith only [e0,e1,e2]
  have c2 : (n : ℤ)*a^2 = b^2 := by nlinarith only [e0,e1,e2]
  have vanish : a^2*((2*S+n)^2 - (n : ℤ)*(2*d+1)^2) = 0 := by
    calc
      _ = (a*(2*S+n))^2 - ((n : ℤ)*a^2)*(2*d+1)^2 := by ring
      _ = 0 := by rw [c1,c2]; ring
  have v := (mul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ ha)
  have id : 4*((n : ℤ)*Q-S^2) = (n : ℤ)*(n-1 : ℤ) := by
    nlinarith only [v, congrArg (fun z : ℤ => (n : ℤ)*z) c0]
  have lb := variance_lower_bound x hx
  change (n : ℤ)*(n-1 : ℤ) ≤ 2*((n : ℤ)*Q-S^2) at lb
  have positive : (0 : ℤ) < (n : ℤ)*(n-1 : ℤ) := mul_pos (by omega) (by omega)
  linarith

#print axioms OblongPacking.no_common_slope

end OblongPacking
