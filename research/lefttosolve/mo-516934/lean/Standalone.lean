import Mathlib

/-! Standalone source for MO516934Standalone, chain-sufficiency counterexample.
Generated from the hash-bound reviewed modules; the complete source proposition
is included, and `main` proves it without additional hypotheses. -/


/-!
Frozen mathematical statement for the second question in MathOverflow 516934.
The source asks whether positivity on all divisibility chains guarantees a
covariance extension to all positive integers. We formalize its negation.
The restriction to strict chains loses no test: repeated values can be grouped
by adding their coefficients. The full covariance condition quantifies over
every finite family of positive integer indices, including repetitions.
-/

namespace MO516934Standalone

open scoped BigOperators

def DivisibilityChainPSD (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, 0 < k i) → StrictMono k →
    (∀ i j, i ≤ j → k i ∣ k j) → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j

def HasCovarianceExtension (c : ℕ → ℝ) : Prop :=
  ∃ K : ℕ → ℕ → ℝ,
    (∀ m n, 0 < m → 0 < n → K m n = K n m) ∧
    (∀ n, 0 < n → K n n = 1) ∧
    (∀ m n, 0 < m → 0 < n → m ∣ n → K m n = c (n / m)) ∧
    ∀ (ι : Type) [Fintype ι] (k : ι → ℕ), (∀ i, 0 < k i) → ∀ x : ι → ℝ,
      0 ≤ ∑ i, ∑ j, x i * K (k i) (k j) * x j

def ChainSufficiencyFalse : Prop :=
  ∃ c : ℕ → ℝ, c 1 = 1 ∧ DivisibilityChainPSD c ∧ ¬HasCovarianceExtension c

/-- The original chain condition, including arbitrary repetitions. -/
def AllDivisibilityChainPSD (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ), (∀ i, 0 < k i) →
    (∀ i j, i ≤ j → k i ∣ k j) → ∀ x : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j

def FullChainSufficiencyFalse : Prop :=
  ∃ c : ℕ → ℝ, c 1 = 1 ∧ AllDivisibilityChainPSD c ∧ ¬HasCovarianceExtension c

end MO516934Standalone


/-!
# A partial correlation matrix without a positive semidefinite completion

The rows of the order-eight Walsh matrix specify the cross covariances. The
eight test vectors have left block (2I) and right block (-H). Their Gram
matrix determines the sum of the associated quadratic forms, including the
cancellation of all unspecified entries in both diagonal blocks.
-/

namespace MO516934Standalone

open scoped BigOperators

abbrev Vertex := Fin 8 ⊕ Fin 8

def walshSign : Fin 8 → Fin 8 → ℤ :=
  ![![1,  1,  1,  1,  1,  1,  1,  1],
    ![1, -1,  1, -1,  1, -1,  1, -1],
    ![1,  1, -1, -1,  1,  1, -1, -1],
    ![1, -1, -1,  1,  1, -1, -1,  1],
    ![1,  1,  1,  1, -1, -1, -1, -1],
    ![1, -1,  1, -1, -1,  1, -1,  1],
    ![1,  1, -1, -1, -1, -1,  1,  1],
    ![1, -1, -1,  1, -1,  1,  1, -1]]

def walsh (i j : Fin 8) : ℝ := walshSign i j

theorem walshSign_unit : ∀ i j, walshSign i j = 1 ∨ walshSign i j = -1 := by
  decide

theorem abs_walsh (i j : Fin 8) : |walsh i j| = 1 := by
  rcases walshSign_unit i j with h | h <;> norm_num [walsh, h]

private def coefficient (i : Fin 8) : Vertex → ℤ :=
  Sum.elim (fun j => if j = i then 2 else 0) (fun j => -walshSign i j)

private def gram (u v : Vertex) : ℤ :=
  ∑ i : Fin 8, coefficient i u * coefficient i v

set_option maxRecDepth 10000 in
private theorem gramBlocks :
    (∀ i j : Fin 8, gram (.inl i) (.inl j) = if j = i then 4 else 0) ∧
    (∀ i j : Fin 8, gram (.inr i) (.inr j) = if j = i then 8 else 0) ∧
    (∀ i j : Fin 8, gram (.inl i) (.inr j) = -2 * walshSign i j) ∧
    (∀ i j : Fin 8, gram (.inr j) (.inl i) = -2 * walshSign i j) := by
  decide

/-- The sixteen unit variances and sixty-four cross covariances alone
contradict nonnegativity of all quadratic forms. -/
theorem noCompletion (K : Vertex → Vertex → ℝ)
    (hsymm : ∀ u v, K u v = K v u)
    (hdiag : ∀ u, K u u = 1)
    (hcross : ∀ i j : Fin 8, K (.inl i) (.inr j) = walsh i j / 2)
    (hpsd : ∀ w : Vertex → ℝ, 0 ≤ ∑ u, ∑ v, w u * K u v * w v) : False := by
  classical
  obtain ⟨hLL, hRR, hLR, hRL⟩ := gramBlocks
  have leftBlock (i j : Fin 8) :
      (gram (.inl i) (.inl j) : ℝ) * K (.inl i) (.inl j) =
        if j = i then 4 else 0 := by
    by_cases h : j = i
    · subst j
      simp [hLL, hdiag]
    · simp [hLL, h]
  have rightBlock (i j : Fin 8) :
      (gram (.inr i) (.inr j) : ℝ) * K (.inr i) (.inr j) =
        if j = i then 8 else 0 := by
    by_cases h : j = i
    · subst j
      simp [hRR, hdiag]
    · simp [hRR, h]
  have crossBlock (i j : Fin 8) :
      (gram (.inl i) (.inr j) : ℝ) * K (.inl i) (.inr j) = -1 := by
    rcases walshSign_unit i j with h | h <;> norm_num [hLR, hcross, walsh, h]
  have reverseBlock (i j : Fin 8) :
      (gram (.inr j) (.inl i) : ℝ) * K (.inr j) (.inl i) = -1 := by
    rw [hsymm (.inr j) (.inl i), hRL, ← hLR]
    exact crossBlock i j
  have total : (∑ u : Vertex, ∑ v : Vertex, (gram u v : ℝ) * K u v) = -32 := by
    simp only [Fintype.sum_sum_type, leftBlock, rightBlock, crossBlock, reverseBlock]
    norm_num
  have collect (u v : Vertex) :
      (∑ i : Fin 8, (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ)) =
        (gram u v : ℝ) * K u v := by
    unfold gram
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have nonnegative :
      0 ≤ ∑ i : Fin 8, ∑ u : Vertex, ∑ v : Vertex,
        (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ) :=
    Finset.sum_nonneg fun i _ => hpsd (fun u => (coefficient i u : ℝ))
  have regroup :
      (∑ i : Fin 8, ∑ u : Vertex, ∑ v : Vertex,
        (coefficient i u : ℝ) * K u v * (coefficient i v : ℝ)) =
        ∑ u : Vertex, ∑ v : Vertex, (gram u v : ℝ) * K u v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => collect u v)
  rw [regroup, total] at nonnegative
  norm_num at nonnegative

end MO516934Standalone


open scoped BigOperators

namespace MO516934Standalone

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

end MO516934Standalone


/-! A divisibility chain may repeat a value. Grouping the test coefficients at
each distinct value gives precisely the quadratic form of its strict chain. -/

namespace MO516934Standalone

open scoped BigOperators

private noncomputable def fiberWeight {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (a : κ) : ℝ :=
  ∑ i, if f i = a then x i else 0

private theorem fiberWeight_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (g : κ → ℝ) :
    (∑ a, fiberWeight f x a * g a) = ∑ i, x i * g (f i) := by
  unfold fiberWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

private theorem groupQuadraticForm {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : ι → ℝ) (F : κ → κ → ℝ) :
    (∑ a, ∑ b, fiberWeight f x a * F a b * fiberWeight f x b) =
      ∑ i, ∑ j, x i * F (f i) (f j) * x j := by
  have right (g : κ → ℝ) :
      (∑ a, g a * fiberWeight f x a) = ∑ i, g (f i) * x i := by
    simpa only [mul_comm] using fiberWeight_sum f x g
  calc
    (∑ a, ∑ b, fiberWeight f x a * F a b * fiberWeight f x b) =
        ∑ a, fiberWeight f x a * ∑ b, F a b * fiberWeight f x b := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ a, fiberWeight f x a * ∑ j, F a (f j) * x j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [right (F a)]
    _ = ∑ i, x i * ∑ j, F (f i) (f j) * x j :=
      fiberWeight_sum f x (fun a => ∑ j, F a (f j) * x j)
    _ = ∑ i, ∑ j, x i * F (f i) (f j) * x j := by
      simp only [Finset.mul_sum, mul_assoc]

/-- Positivity for strict chains implies the original test with arbitrary
repetitions. With positive integer entries, the oriented divisibility
condition already implies monotonicity in the usual order. -/
theorem chainPSD_with_repetitions {c : ℕ → ℝ} (hc : DivisibilityChainPSD c)
    (n : ℕ) (k : Fin n → ℕ) (hpos : ∀ i, 0 < k i)
    (hdiv : ∀ i j, i ≤ j → k i ∣ k j) (x : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * c (max (k i) (k j) / min (k i) (k j)) * x j := by
  classical
  let s := Finset.univ.image k
  let e : Fin s.card ≃o ↥s := s.orderIsoOfFin rfl
  let a (i : Fin s.card) : ℕ := (e i).val
  have increasing : StrictMono a := fun i j h => e.strictMono h
  have representative (i : Fin s.card) : ∃ u, k u = a i := by
    have hm : a i ∈ Finset.univ.image k := (e i).property
    obtain ⟨u, _, h⟩ := Finset.mem_image.mp hm
    exact ⟨u, h⟩
  have positive (i : Fin s.card) : 0 < a i := by
    obtain ⟨u, hu⟩ := representative i
    rw [← hu]
    exact hpos u
  have monotone : Monotone k := fun i j h => Nat.le_of_dvd (hpos j) (hdiv i j h)
  have divides (i j : Fin s.card) (hij : i ≤ j) : a i ∣ a j := by
    rcases eq_or_lt_of_le hij with h | h
    · subst j
      exact dvd_refl _
    obtain ⟨u, hu⟩ := representative i
    obtain ⟨v, hv⟩ := representative j
    have huv : u ≤ v := by
      by_contra! hrev
      have hle := monotone hrev.le
      rw [hu, hv] at hle
      exact (not_le_of_gt (increasing h)) hle
    rw [← hu, ← hv]
    exact hdiv u v huv
  let f (i : Fin n) : Fin s.card :=
    e.symm ⟨k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have recover (i : Fin n) : a (f i) = k i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let F (i j : Fin s.card) := c (max (a i) (a j) / min (a i) (a j))
  have h : 0 ≤ ∑ i, ∑ j, fiberWeight f x i * F i j * fiberWeight f x j :=
    hc s.card a positive increasing divides (fiberWeight f x)
  rw [groupQuadraticForm f x F] at h
  simpa only [F, recover] using h

end MO516934Standalone


/-!
An explicit unconditional counterexample to the divisibility-chain criterion.
The finite arithmetic assertions below are checked by Lean's kernel with
`decide`; neither primality or external numerical certificates are assumed.
-/

namespace MO516934Standalone

open scoped BigOperators

private def p : Fin 8 → ℕ := ![1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]
private def q : Fin 8 → ℕ := ![1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def code (e : Fin 8 × Fin 8) : ℕ := p e.1 * q e.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem code_injective : Function.Injective code := by decide

set_option maxRecDepth 10000 in
private theorem code_band : ∀ e, 1000000 ≤ code e ∧ code e < 2 * 1000000 := by
  decide

private theorem code_ne_one (e : Fin 8 × Fin 8) : code e ≠ 1 := by
  have h := (code_band e).1
  omega

noncomputable def counterexampleCoefficient (n : ℕ) : ℝ := by
  classical
  exact if n = 1 then 1 else
    if h : ∃ e, code e = n then walsh h.choose.1 h.choose.2 / 2 else 0

theorem coefficient_one : counterexampleCoefficient 1 = 1 := by
  simp [counterexampleCoefficient]

private theorem coefficient_code (e : Fin 8 × Fin 8) :
    counterexampleCoefficient (code e) = walsh e.1 e.2 / 2 := by
  classical
  have h : ∃ f, code f = code e := ⟨e, rfl⟩
  have he : h.choose = e := code_injective h.choose_spec
  simp only [counterexampleCoefficient, if_neg (code_ne_one e), dif_pos h, he]

theorem coefficient_abs (n : ℕ) (hn : n ≠ 1) :
    |counterexampleCoefficient n| ≤ 1 / 2 := by
  classical
  unfold counterexampleCoefficient
  simp only [if_neg hn]
  split_ifs with h
  · rw [abs_div, abs_walsh]
    norm_num
  · norm_num

theorem coefficient_support (n : ℕ) (hn : n ≠ 1)
    (h : counterexampleCoefficient n ≠ 0) :
    1000000 ≤ n ∧ n < 2 * 1000000 := by
  classical
  by_cases he : ∃ e, code e = n
  · simpa only [he.choose_spec] using code_band he.choose
  · simp [counterexampleCoefficient, hn, he] at h

theorem coefficient_chainPSD : DivisibilityChainPSD counterexampleCoefficient := by
  exact chainPSD_of_band counterexampleCoefficient 1000000 (by decide)
    coefficient_one coefficient_abs coefficient_support

private def common : ℕ := 1234384785740842318568899
private def embedding : Vertex → ℕ :=
  Sum.elim (fun i => common / p i) (fun j => common * q j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_positive : ∀ v, 0 < embedding v := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_divides :
    ∀ i j, embedding (.inl i) ∣ embedding (.inr j) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem embedding_ratio :
    ∀ i j, embedding (.inr j) / embedding (.inl i) = code (i, j) := by decide

theorem coefficient_noExtension : ¬HasCovarianceExtension counterexampleCoefficient := by
  classical
  rintro ⟨K, hsymm, hdiag, hcross, hpsd⟩
  apply noCompletion (fun u v => K (embedding u) (embedding v))
  · intro u v
    exact hsymm _ _ (embedding_positive u) (embedding_positive v)
  · intro u
    exact hdiag _ (embedding_positive u)
  · intro i j
    rw [hcross _ _ (embedding_positive (.inl i)) (embedding_positive (.inr j))
      (embedding_divides i j), embedding_ratio i j, coefficient_code]
  · intro w
    exact hpsd Vertex embedding embedding_positive w

/-- All chain covariance tests pass, while a full covariance extension is impossible. -/
theorem chainSufficiencyFalse : ChainSufficiencyFalse := by
  exact ⟨counterexampleCoefficient, coefficient_one,
    coefficient_chainPSD, coefficient_noExtension⟩

/-- The source chain condition holds even with repetitions, but no full
covariance matrix exists. There are no additional mathematical hypotheses. -/
theorem fullCounterexample : FullChainSufficiencyFalse := by
  refine ⟨counterexampleCoefficient, coefficient_one, ?_, coefficient_noExtension⟩
  exact chainPSD_with_repetitions coefficient_chainPSD

end MO516934Standalone

theorem main : MO516934Standalone.FullChainSufficiencyFalse := MO516934Standalone.fullCounterexample
