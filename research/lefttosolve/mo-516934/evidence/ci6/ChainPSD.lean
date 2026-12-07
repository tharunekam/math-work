import Mathlib

open scoped BigOperators

namespace MO516934

/-- The ratio kernel is positive semidefinite on every finite strict chain
of positive integers. The chain may start at any positive integer. -/
def ChainPSD (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, 0 < k i) → StrictMono k →
    (∀ i j, i ≤ j → k i ∣ k j) → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j

private theorem twice_le_of_strict_dvd {a d : ℕ} (h : a < d) (hd : a ∣ d) :
    2 * a ≤ d := by
  obtain ⟨t, rfl⟩ := hd
  have ht : 2 ≤ t := by
    by_contra! hn
    interval_cases t <;> simp_all
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left a ht

private theorem quotient_ne_one {a d : ℕ} (h : a < d) (hd : a ∣ d) :
    d / a ≠ 1 := by
  intro hq
  have he := Nat.div_mul_cancel hd
  rw [hq, one_mul] at he
  omega

private theorem ratio_band {c : ℕ → ℝ} {b a d : ℕ}
    (hs : ∀ m, m ≠ 1 → c m ≠ 0 → b ≤ m ∧ m < 2 * b)
    (ha : 0 < a) (h : a < d) (hd : a ∣ d) (hne : c (d / a) ≠ 0) :
    b * a ≤ d ∧ d < 2 * (b * a) := by
  obtain ⟨hl, hu⟩ := hs _ (quotient_ne_one h hd) hne
  constructor
  · simpa only [Nat.div_mul_cancel hd] using Nat.mul_le_mul_right a hl
  · simpa only [Nat.div_mul_cancel hd, Nat.mul_assoc] using
      Nat.mul_lt_mul_of_pos_right hu ha

private theorem half_sum_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hb : ∀ i, |f i| ≤ 1 / 2)
    (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i, |f i| ≤ 1 / 2 := by
  classical
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have he : ∑ j, |f j| = |f i| := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        have hz : f j = 0 := by
          by_contra hn
          exact hj (hu j i hn hi)
        simp [hz]
      · simp
    rw [he]
    exact hb i
  · push_neg at h
    norm_num [h]

private theorem nonneg_pair (r x y : ℝ) :
    0 ≤ |r| * x ^ 2 + |r| * y ^ 2 + 2 * (x * r * y) := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    nlinarith [mul_nonneg hr (sq_nonneg (x + y))]
  · have hs : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
    rw [abs_of_nonpos hs]
    nlinarith [mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg (x - y))]

private theorem psd_of_half_sums {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ι → ℝ) (x : ι → ℝ)
    (hr : ∀ i, ∑ j, |u i j| ≤ 1 / 2)
    (hc : ∀ j, ∑ i, |u i j| ≤ 1 / 2) :
    0 ≤ ∑ i, ∑ j, x i * ((if i = j then 1 else 0) + u i j + u j i) * x j := by
  classical
  have hrow (v : ι → ι → ℝ) (hv : ∀ i, ∑ j, |v i j| ≤ 1 / 2) :
      (∑ i, ∑ j, |v i j| * x i ^ 2) ≤ (∑ i, x i ^ 2) * (1 / 2) := by
    calc
      (∑ i, ∑ j, |v i j| * x i ^ 2) = ∑ i, (∑ j, |v i j|) * x i ^ 2 := by
        simp only [Finset.sum_mul]
      _ ≤ ∑ i, (1 / 2 : ℝ) * x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_comm]
  have hcol : (∑ i, ∑ j, |u i j| * x j ^ 2) ≤ (∑ i, x i ^ 2) * (1 / 2) := by
    rw [Finset.sum_comm]
    exact hrow (fun j i => u i j) hc
  have hpair : 0 ≤ ∑ i, ∑ j,
      (|u i j| * x i ^ 2 + |u i j| * x j ^ 2 + 2 * (x i * u i j * x j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      nonneg_pair (u i j) (x i) (x j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpair
  have hswap : (∑ i, ∑ j, x i * u j i * x j) = (∑ i, ∑ j, x i * u i j * x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hexp (i j : ι) :
      x i * ((if i = j then 1 else 0) + u i j + u j i) * x j =
        (if j = i then x i ^ 2 else 0) + x i * u i j * x j + x i * u j i * x j := by
    by_cases hij : i = j
    · subst j
      simp <;> ring
    · simp [hij, Ne.symm hij] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [hswap]
  linarith [hrow u hr]

/-- Any half-open multiplicative band of width two can contain at most one
successor ratio and one predecessor ratio at each vertex of a strict chain. -/
theorem chainPSD_of_band (c : ℕ → ℝ) (b : ℕ) (hb : 1 < b) (h1 : c 1 = 1)
    (habs : ∀ m, m ≠ 1 → |c m| ≤ 1 / 2)
    (hsupp : ∀ m, m ≠ 1 → c m ≠ 0 → b ≤ m ∧ m < 2 * b) : ChainPSD c := by
  classical
  intro n k hk hm hd x
  let u : Fin n → Fin n → ℝ := fun i j => if i < j then c (k j / k i) else 0
  have hu (i j : Fin n) : |u i j| ≤ 1 / 2 := by
    by_cases h : i < j
    · simpa [u, h] using habs _ (quotient_ne_one (hm h) (hd i j h.le))
    · simp [u, h]
  have band (i j : Fin n) (hne : u i j ≠ 0) :
      b * k i ≤ k j ∧ k j < 2 * (b * k i) := by
    by_cases h : i < j
    · exact ratio_band hsupp (hk i) (hm h) (hd i j h.le) (by simpa [u, h] using hne)
    · simp [u, h] at hne
  have dbl (i j : Fin n) (h : i < j) : 2 * k i ≤ k j :=
    twice_le_of_strict_dvd (hm h) (hd i j h.le)
  have right_exclude (i j l : Fin n) (hjl : j < l)
      (hj : u i j ≠ 0) (hl : u i l ≠ 0) : False := by
    have hlow := (band i j hj).1
    have hhigh := (band i l hl).2
    have hdbl := dbl j l hjl
    omega
  have left_exclude (i j l : Fin n) (hjl : j < l)
      (hj : u j i ≠ 0) (hl : u l i ≠ 0) : False := by
    have hlow := (band l i hl).1
    have hhigh := (band j i hj).2
    have d : 2 * (b * k j) ≤ b * k l := by
      calc
        2 * (b * k j) = b * (2 * k j) := by ring
        _ ≤ _ := Nat.mul_le_mul_left b (dbl j l hjl)
    omega
  have hr (i : Fin n) : ∑ j, |u i j| ≤ 1 / 2 := by
    apply half_sum_of_unique _ (hu i)
    intro j l hj hl
    rcases lt_trichotomy j l with h | h | h
    · exact (right_exclude i j l h hj hl).elim
    · exact h
    · exact (right_exclude i l j h hl hj).elim
  have hc (j : Fin n) : ∑ i, |u i j| ≤ 1 / 2 := by
    apply half_sum_of_unique _ (fun i => hu i j)
    intro i l hi hl
    rcases lt_trichotomy i l with h | h | h
    · exact (left_exclude j i l h hi hl).elim
    · exact h
    · exact (left_exclude j l i h hl hi).elim
  have hentry (i j : Fin n) :
      c (max (k i) (k j) / min (k i) (k j)) =
        (if i = j then 1 else 0) + u i j + u j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [u, h, not_lt.mpr h.le, ne_of_lt h, max_eq_right (hm h).le, min_eq_left (hm h).le]
    · subst j
      simp [u, Nat.div_self (hk i), h1]
    · simp [u, h, not_lt.mpr h.le, ne_of_gt h, max_eq_left (hm h).le, min_eq_right (hm h).le]
  simp_rw [hentry]
  exact psd_of_half_sums u x hr hc

end MO516934
