import GeneralDefect

/-! Divisibility bounds obtained by taking differences of owners of common prime powers. -/
namespace JSP550Projection
open Finset JSP550Defect JSP550General

private theorem interval_ne_zero (a s : ℕ) : lcmInterval a s ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  have h := (mem_Ioc.mp hj).1
  change j ≠ 0
  omega

private theorem power_owner (a s p : ℕ) (hs : 0 < s) (hp : p.Prime) :
    ∃ j ∈ Ioc a (a+s), p^((lcmInterval a s).factorization p) ∣ j := by
  have hn : (Ioc a (a+s)).Nonempty := ⟨a+1, mem_Ioc.mpr (by omega)⟩
  have hz : ∀ j ∈ Ioc a (a+s), id j ≠ 0 := by
    intro j hj
    have h := (mem_Ioc.mp hj).1
    change j ≠ 0
    omega
  obtain ⟨j, hj, hsup⟩ := exists_mem_eq_sup (Ioc a (a+s)) hn (fun j => j.factorization p)
  refine ⟨j, hj, ?_⟩
  unfold lcmInterval
  rw [Finset.factorization_lcm hz p]
  change p^((Ioc a (a+s)).sup (fun j => j.factorization p)) ∣ j
  rw [hsup]
  exact (hp.pow_dvd_iff_le_factorization (hz j hj)).mpr le_rfl

/-- Any shared interval LCM divides the LCM of the positive differences between
later and earlier entries. These differences fill the displayed interval. -/
theorem collision_dvd_shifted_lcm {n m k : ℕ} (hk : 0 < k) (hgap : n+k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval (m-n-k) (2*k-1) := by
  apply (Nat.factorization_le_iff_dvd (interval_ne_zero _ _) (interval_ne_zero _ _)).mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨a, ha, hpa⟩ := power_owner n k p hk hp
    obtain ⟨b, hb, hpb⟩ := power_owner m k p hk hp
    rw [← heq] at hpa
    have hdiv := Nat.dvd_sub hpb hpa
    have ha' := mem_Ioc.mp ha
    have hb' := mem_Ioc.mp hb
    have hd : b-a ∈ Ioc (m-n-k) ((m-n-k)+(2*k-1)) := mem_Ioc.mpr (by omega)
    have hL : b-a ∣ lcmInterval (m-n-k) (2*k-1) := Finset.dvd_lcm hd
    exact (hp.pow_dvd_iff_le_factorization (interval_ne_zero _ _)).mp (hdiv.trans hL)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem product_choose (a s : ℕ) :
    blockProduct a s = s.factorial * (a+s).choose s := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction s with
  | zero => rfl
  | succ s ih => rw [blockProduct, Nat.ascFactorial_succ, ih]; congr 1; omega

/-- An interval LCM divides the binomial coefficient times the initial LCM. -/
theorem interval_dvd_choose (a s : ℕ) :
    lcmInterval a s ∣ lcmInterval 0 s * (a+s).choose s := by
  obtain ⟨t, ht⟩ := (defect_sandwich a s).1
  have hzero : blockDefect 0 s * lcmInterval 0 s = s.factorial := by
    rw [← blockProduct_eq, product_choose]
    simp
  have hpos : 0 < blockDefect 0 s := by
    by_contra! h
    have h' : blockDefect 0 s = 0 := by omega
    rw [h', zero_mul] at hzero
    exact s.factorial_ne_zero hzero.symm
  use t
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    _ = s.factorial * (a+s).choose s := by rw [← mul_assoc, hzero]
    _ = blockDefect a s * lcmInterval a s := (product_choose a s).symm.trans (blockProduct_eq a s)
    _ = _ := by rw [ht]; ac_rfl

theorem collision_dvd_shifted_choose {n m k : ℕ} (hk : 0 < k) (hgap : n+k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    lcmInterval m k ∣ lcmInterval 0 (2*k-1) * (m-n+k-1).choose (2*k-1) := by
  have ht : m-n-k+(2*k-1) = m-n+k-1 := by omega
  simpa only [ht] using (collision_dvd_shifted_lcm hk hgap heq).trans
    (interval_dvd_choose (m-n-k) (2*k-1))

private theorem pow_le_product (a s : ℕ) : (a+1)^s ≤ blockProduct a s := by
  induction s with
  | zero => simp [blockProduct]
  | succ s ih =>
    rw [pow_succ', blockProduct]
    exact Nat.mul_le_mul (by omega) ih

/-- A collision bounds the later starting point using only the displacement,
length, factorial, and the initial LCM of the difference interval. -/
theorem collision_power_bound {n m k : ℕ} (hk : 0 < k) (hgap : n+k ≤ m)
    (heq : lcmInterval m k = lcmInterval n k) :
    (m+1)^k ≤ (k-1).factorial *
      (lcmInterval 0 (2*k-1) * (m-n+k-1).choose (2*k-1)) := by
  have hT : 2*k-1 ≤ m-n+k-1 := by omega
  have hpos := Nat.mul_pos (Nat.pos_of_ne_zero (interval_ne_zero 0 (2*k-1)))
    (Nat.choose_pos hT)
  calc
    _ ≤ blockProduct m k := pow_le_product m k
    _ = _ := blockProduct_eq m k
    _ ≤ _ := Nat.mul_le_mul
      (Nat.le_of_dvd (Nat.factorial_pos _) (defect_sandwich m k).2)
      (Nat.le_of_dvd hpos (collision_dvd_shifted_choose hk hgap heq))

#print axioms collision_dvd_shifted_lcm
#print axioms interval_dvd_choose
#print axioms collision_dvd_shifted_choose
#print axioms collision_power_bound
end JSP550Projection
