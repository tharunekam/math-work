import OMAStatements.S_oeis_a154404

namespace HouZengCertificate

open Finset OMA.S_oeis_a154404

/-- Truncation makes this zero whenever the two nonprime summands exceed the candidate. -/
def residual (n s t : ℕ) : ℕ :=
  n - (Nat.fib s + catalan t)

/-- A checkable obstruction to being an odd prime. A divisor must be proper. -/
def Rejected (r : ℕ) : Prop :=
  r < 3 ∨ ∃ d : ℕ, d ∣ r ∧ 2 ≤ d ∧ d < r

theorem rejected_iff (r : ℕ) : Rejected r ↔ ¬(r.Prime ∧ Odd r) := by
  constructor
  · rintro (hs | ⟨d, hd, htwo, hlt⟩) ⟨hp, ho⟩
    · exact (not_lt_of_ge (hp.odd_iff.mp ho)) hs
    · exact (Nat.not_prime_of_dvd_of_lt hd htwo hlt) hp
  · intro h
    by_cases hs : r < 3
    · exact Or.inl hs
    · apply Or.inr
      apply (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ r)).mp
      intro hp
      exact h ⟨hp, hp.odd_iff.mpr (by omega)⟩

theorem a_pos_iff_residual (n : ℕ) :
    0 < a n ↔
      ∃ s ∈ Icc 2 (n + 1), ∃ t ∈ Icc 1 n,
        (residual n s t).Prime ∧ Odd (residual n s t) := by
  classical
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨p, s, t⟩, hmem⟩
    obtain ⟨hbox, hp, ho, hsum⟩ := Finset.mem_filter.mp hmem
    obtain ⟨_, hpair⟩ := Finset.mem_product.mp hbox
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hpair
    change p + Nat.fib s + catalan t = n at hsum
    have hr : residual n s t = p := by unfold residual; omega
    refine ⟨s, hs, t, ht, ?_⟩
    rw [hr]
    exact ⟨hp, ho⟩
  · rintro ⟨s, hs, t, ht, hp, ho⟩
    have hsum : residual n s t + Nat.fib s + catalan t = n := by
      have htwo := hp.two_le
      unfold residual at htwo ⊢
      omega
    have hlt : residual n s t < n + 1 := by omega
    refine ⟨(residual n s t, s, t), Finset.mem_filter.mpr ?_⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
      Finset.mem_product.mpr ⟨hs, ht⟩⟩, hp, ho, hsum⟩

theorem pow_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [he, Nat.fib_add_two, pow_succ]
    have hm := Nat.fib_le_fib_succ (n := 2 * k + 2)
    omega

theorem twice_catalan_le_next (k : ℕ) (hk : 0 < k) :
    2 * catalan k ≤ catalan (k + 1) := by
  classical
  let f : ℕ × ℕ → ℕ := fun ij => catalan ij.1 * catalan ij.2
  have hne : ((0, k) : ℕ × ℕ) ≠ (k, 0) := by
    intro h
    have hzero := congrArg Prod.fst h
    change 0 = k at hzero
    omega
  have hsub : ({(0, k), (k, 0)} : Finset (ℕ × ℕ)) ⊆ antidiagonal k := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · subst z
      simp
    · have hz' := Finset.mem_singleton.mp h
      subst z
      simp
  have hsum : (∑ ij ∈ ({(0, k), (k, 0)} : Finset (ℕ × ℕ)), f ij) ≤
      ∑ ij ∈ antidiagonal k, f ij :=
    Finset.sum_le_sum_of_subset hsub
  rw [catalan_succ']
  simpa [f, hne, two_mul] using hsum

theorem catalan_monotone : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have h := twice_catalan_le_next (k + 1) (by omega)
    omega

theorem pow_le_catalan (k : ℕ) : 2 ^ k ≤ catalan (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := twice_catalan_le_next (k + 1) (by omega)
    rw [pow_succ]
    omega

theorem fib_index_le (n s : ℕ) (h : Nat.fib s ≤ n) :
    s ≤ 2 * Nat.log 2 n + 3 := by
  by_contra hn
  have hindex : 2 * (Nat.log 2 n + 1) + 2 ≤ s := by omega
  have hlarge := (pow_le_fib (Nat.log 2 n + 1)).trans (Nat.fib_mono hindex)
  have hpow := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  omega

theorem catalan_index_le (n t : ℕ) (h : catalan t ≤ n) :
    t ≤ Nat.log 2 n + 1 := by
  by_contra hn
  have hindex : (Nat.log 2 n + 1) + 1 ≤ t := by omega
  have hlarge := (pow_le_catalan (Nat.log 2 n + 1)).trans (catalan_monotone hindex)
  have hpow := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  omega

/-- This predicate has a logarithmic number of candidate indices along each axis. -/
def ResidualCertificate (n : ℕ) : Prop :=
  ∀ s ∈ Icc 2 (min (n + 1) (2 * Nat.log 2 n + 3)),
    ∀ t ∈ Icc 1 (min n (Nat.log 2 n + 1)), Rejected (residual n s t)

theorem a_zero_iff_certificate (n : ℕ) :
    a n = 0 ↔ ResidualCertificate n := by
  constructor
  · intro hz s hs t ht
    apply (rejected_iff _).mpr
    intro hr
    obtain ⟨hslo, hshi⟩ := Finset.mem_Icc.mp hs
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp ht
    have hp := (a_pos_iff_residual n).mpr
      ⟨s, Finset.mem_Icc.mpr ⟨hslo, hshi.trans (min_le_left _ _)⟩,
       t, Finset.mem_Icc.mpr ⟨htlo, hthi.trans (min_le_left _ _)⟩, hr⟩
    omega
  · intro hc
    by_contra hn
    obtain ⟨s, hs, t, ht, hp, ho⟩ := (a_pos_iff_residual n).mp (Nat.pos_of_ne_zero hn)
    have htwo := hp.two_le
    unfold residual at htwo
    have hfs : Nat.fib s ≤ n := by omega
    have hct : catalan t ≤ n := by omega
    obtain ⟨hslo, hshi⟩ := Finset.mem_Icc.mp hs
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp ht
    have hr := hc s (Finset.mem_Icc.mpr ⟨hslo, le_min hshi (fib_index_le n s hfs)⟩)
      t (Finset.mem_Icc.mpr ⟨htlo, le_min hthi (catalan_index_le n t hct)⟩)
    exact (rejected_iff _).mp hr ⟨hp, ho⟩

/-- A certificate for one input above the threshold suffices for the full negative answer. -/
theorem counterexample_of_certificate {n : ℕ} (hn : 4 < n) (hc : ResidualCertificate n) :
    ¬ (∀ m : ℕ, 4 < m → 0 < a m) := by
  intro h
  have hz := (a_zero_iff_certificate n).mpr hc
  have hp := h n hn
  omega

end HouZengCertificate
