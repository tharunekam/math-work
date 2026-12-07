import MannConductor

/-! Mann's theorem, with the redundant factors removed from an arbitrary
common root order by strong induction. Nondegeneracy means no nonempty proper
subsum vanishes. Terms may repeat and coefficients are rational. -/

namespace Erdos132.Mann

private theorem drop_constant {K I : Type*} [Field K] [Fintype I] {z : I → K}
    {t : K} (ht : t ≠ 0) (h : Minimal (fun i => z i * t)) : Minimal z := by
  simpa only [mul_assoc, mul_inv_cancel₀ ht, mul_one] using minimal_mul h t⁻¹ (inv_ne_zero ht)

/-- Multiplicative ratios in an arbitrary exponent presentation: no
minimal-conductor or generation assumption is required. -/
theorem exponent_powers {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (a : I → ℚ) (t : ℕ) (len : Fintype.card I ≤ t) :
    ∀ (n : ℕ), 0 < n → ∀ (z : K), IsPrimitiveRoot z n → ∀ (e : I → ℕ),
      Minimal (fun k => (a k : K) * z ^ e k) → ∀ i j,
        (z ^ e i) ^ primeProduct t = (z ^ e j) ^ primeProduct t := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn z hz e m i j
    by_cases gen : Generates n e
    · obtain ⟨l, eq⟩ := divides_primeProduct hn hz a e m gen len
      have zz : z ^ primeProduct t = 1 := by rw [eq, pow_mul, hz.pow_eq_one, one_pow]
      have allOne (k : I) : (z ^ e k) ^ primeProduct t = 1 := by
        rw [← pow_mul, Nat.mul_comm (e k), pow_mul, zz, one_pow]
      exact (allOne i).trans (allOne j).symm
    · unfold Generates at gen
      push_neg at gen
      obtain ⟨p, hp, dv, same⟩ := gen
      let c := z ^ (e i % p)
      have cn : c ≠ 0 := pow_ne_zero _ (hz.ne_zero hn.ne')
      have split (k : I) : z ^ e k = (z ^ p) ^ (e k / p) * c := by
        calc
          _ = z ^ (p * (e k / p) + e k % p) := by rw [Nat.div_add_mod]
          _ = _ := by rw [pow_add, pow_mul, same k i]
      have terms : (fun k => (a k : K) * z ^ e k) =
          (fun k => ((a k : K) * (z ^ p) ^ (e k / p)) * c) := by
        funext k
        rw [split k, mul_assoc]
      rw [terms] at m
      have hsmall := ih (n / p) (Nat.div_lt_self hn hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn dv) hp.pos) (z ^ p) (hz.pow_of_dvd hp.ne_zero dv)
        (fun k => e k / p) (drop_constant cn m) i j
      calc
        _ = ((z ^ p) ^ (e i / p)) ^ primeProduct t * c ^ primeProduct t := by
          rw [split i, mul_pow]
        _ = ((z ^ p) ^ (e j / p)) ^ primeProduct t * c ^ primeProduct t := by rw [hsmall]
        _ = _ := by rw [split j, mul_pow]

/-- General relative-order form of Mann's theorem for actual roots in a
characteristic-zero field, given any primitive root of a common order. -/
theorem ratio_order {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (x : I → K) (roots : ∀ i, x i ^ n = 1) (a : I → ℚ)
    (m : Minimal (fun i => (a i : K) * x i)) {t : ℕ} (len : Fintype.card I ≤ t)
    (i j : I) : (x i / x j) ^ primeProduct t = 1 := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  choose e small he using fun k => hz.eq_pow_of_pow_eq_one (roots k)
  have me : Minimal (fun k => (a k : K) * z ^ e k) := by simpa only [he] using m
  have eq := exponent_powers a t len n hn z hz e me i j
  simp only [he] at eq
  have xj : x j ≠ 0 := by
    intro h
    simpa [h, hn.ne'] using roots j
  rw [div_pow, eq, div_self (pow_ne_zero _ xj)]

theorem six {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (x : I → K) (roots : ∀ i, x i ^ n = 1) (a : I → ℚ)
    (m : Minimal (fun i => (a i : K) * x i)) (len : Fintype.card I ≤ 6)
    (i j : I) : (x i / x j) ^ 30 = 1 := by
  have eq : primeProduct 6 = 30 := by decide
  simpa only [eq] using ratio_order hn hz x roots a m len i j

theorem eight {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (x : I → K) (roots : ∀ i, x i ^ n = 1) (a : I → ℚ)
    (m : Minimal (fun i => (a i : K) * x i)) (len : Fintype.card I ≤ 8)
    (i j : I) : (x i / x j) ^ 210 = 1 := by
  have eq : primeProduct 8 = 210 := by decide
  simpa only [eq] using ratio_order hn hz x roots a m len i j

end Erdos132.Mann

#print axioms Erdos132.Mann.ratio_order
#print axioms Erdos132.Mann.six
#print axioms Erdos132.Mann.eight
