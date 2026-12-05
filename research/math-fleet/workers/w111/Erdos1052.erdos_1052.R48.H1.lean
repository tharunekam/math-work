import OMAReductions.R_Erdos1052_erdos_1052_R48
import Mathlib

/-!
# Goto's bound for unitary perfect numbers

Takeshi Goto, *Upper bounds for unitary perfect numbers and unitary harmonic numbers*
(2007), DOI 10.1216/rmjm/1194275935, gives the number-theoretic bound.
For the denominator inequality we adapt the comparison argument in
Pace P. Nielsen, *Odd perfect numbers, Diophantine equations, and upper bounds*
(2015), Lemmas 1.1–1.3, DOI 10.1090/S0025-5718-2015-02941-X.
The unitary-divisor product argument is adapted from the canonical R1 reduction
by @adammcarter. The proof concerns the R48.H1 size bound.
-/

namespace Goto

/-- Ordered rangeProduct product over indices strictly below the supplied length. -/
def rangeProduct (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => rangeProduct f n * f n

private theorem prefix_pos (f : Nat → Nat) (n : Nat) (hf : ∀ i < n, 0 < f i) :
    0 < rangeProduct f n := by
  induction n with
  | zero => simp [rangeProduct]
  | succ n ih =>
    exact Nat.mul_pos (ih (fun i hi => hf i (by omega))) (hf n (by omega))

private theorem prefix_split (f : Nat → Nat) (j d : Nat) :
    rangeProduct f (j+d) = rangeProduct f j * rangeProduct (fun i => f (j+i)) d := by
  induction d with
  | zero => simp [rangeProduct]
  | succ d ih =>
    change rangeProduct f (j+d) * f (j+d) = _
    rw [ih]
    simp [rangeProduct, Nat.mul_assoc]

private theorem prefix_predecessors_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n)
    (hf : ∀ i < n, 1 < f i) : rangeProduct (fun i => f i - 1) n < rangeProduct f n := by
  cases n with
  | zero => omega
  | succ n =>
    have hle : rangeProduct (fun i => f i - 1) n ≤ rangeProduct f n := by
      induction n with
      | zero => simp [rangeProduct]
      | succ n ih =>
        exact Nat.mul_le_mul (ih (by omega) (fun i hi => hf i (by omega))) (Nat.sub_le _ _)
    have hpos := prefix_pos f n (fun i hi => Nat.lt_trans (by decide) (hf i (by omega)))
    have hlast := hf n (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle)
      (Nat.mul_lt_mul_of_pos_left (show f n - 1 < f n by omega) hpos)

private def tower (a i : Nat) := (a + 1) ^ (2 ^ i)
private def refTerm (a i : Nat) := tower a i + 1

private theorem tower_succ (a i : Nat) : tower a (i+1) = tower a i * tower a i := by
  simp only [tower, Nat.pow_succ 2 i, Nat.pow_mul, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem ref_identities (a r : Nat) :
    a * rangeProduct (refTerm a) r + 1 = tower a r ∧
    (a+1) * rangeProduct (fun i => refTerm a i - 1) r = tower a r := by
  induction r with
  | zero => simp [rangeProduct, tower]
  | succ r ih =>
    rcases ih with ⟨h₁,h₂⟩
    simp only [rangeProduct, refTerm, Nat.add_sub_cancel, tower_succ]
    constructor
    · rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, ← h₁]
      grind
    · simp only [refTerm, Nat.add_sub_cancel] at h₂
      rw [← Nat.mul_assoc, h₂]

/-- The monotone-product comparison used in Nielsen's argument. -/
def ProductComparison : Prop :=
  ∀ (r : Nat) (x y : Nat → Nat), (∀ i < r, 1 < x i) → (∀ i < r, 1 < y i) →
  (∀ i j, i ≤ j → j < r → x i ≤ x j) → (∀ i j, i ≤ j → j < r → y i ≤ y j) →
  (∀ k ≤ r, rangeProduct x k ≤ rangeProduct y k) →
  rangeProduct (fun i => x i - 1) r * rangeProduct y r ≤
    rangeProduct (fun i => y i - 1) r * rangeProduct x r

/-- A denominator bound for exact products of rational factors. -/
theorem nielsen_bound (compare : ProductComparison) (r a b : Nat) (y : Nat → Nat)
    (ha : 0 < a) (hab : a < b) (hy : ∀ i < r, 1 < y i)
    (hmy : ∀ i j, i ≤ j → j < r → y i ≤ y j)
    (hbal : b * rangeProduct (fun i => y i - 1) r = a * rangeProduct y r) :
    a * rangeProduct y r < (a + 1) ^ (2 ^ r) := by
  induction r using Nat.strongRecOn generalizing a b y with
  | ind r ih =>
    by_cases hcut : ∃ j, 0 < j ∧ j < r ∧ a * rangeProduct y j + 1 ≤ tower a j
    · obtain ⟨j,hj,hjr,hsmall⟩ := hcut
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hjr)
      have hd : 0 < d := by omega
      let t : Nat → Nat := fun i => y (j+i)
      let A := a * rangeProduct y j
      let B := b * rangeProduct (fun i => y i - 1) j
      have ht : ∀ i < d, 1 < t i := fun i hi => hy (j+i) (by omega)
      have hmt : ∀ i k, i ≤ k → k < d → t i ≤ t k :=
        fun i k hik hk => hmy _ _ (by omega) (by omega)
      have hA : 0 < A := Nat.mul_pos ha (prefix_pos y j (fun i hi => by
        have := hy i (by omega)
        omega))
      have hB : 0 < B := Nat.mul_pos (by omega) (prefix_pos _ j (fun i hi => by
        have := hy i (by omega)
        change 0 < y i - 1
        omega))
      have heq : B * rangeProduct (fun i => t i - 1) d = A * rangeProduct t d := by
        rw [prefix_split _ j d, prefix_split y j d] at hbal
        simpa [B, A, t, Nat.mul_assoc] using hbal
      have hlt := prefix_predecessors_lt t hd ht
      have hAB : A < B := by
        apply Nat.lt_of_mul_lt_mul_right (a := rangeProduct t d)
        rw [← heq]
        exact Nat.mul_lt_mul_of_pos_left hlt hB
      have htail := ih d (by omega) A B t hA hAB ht hmt heq
      rw [prefix_split y j d, ← Nat.mul_assoc]
      apply Nat.lt_of_lt_of_le htail
      calc
        (A+1) ^ (2^d) ≤ (tower a j) ^ (2^d) := Nat.pow_le_pow_left hsmall _
        _ = (a+1) ^ (2 ^ (j+d)) := by rw [tower, ← Nat.pow_mul, ← Nat.pow_add]
    · apply Classical.byContradiction
      intro hlarge
      have hgoal : tower a r ≤ a * rangeProduct y r := Nat.le_of_not_gt hlarge
      have hprefix : ∀ k ≤ r, rangeProduct (refTerm a) k ≤ rangeProduct y k := by
        intro k hk
        by_cases hzero : k = 0
        · subst k
          exact Nat.le_refl _
        apply Nat.le_of_mul_le_mul_left _ ha
        have he := (ref_identities a k).1
        by_cases heq : k = r
        · subst k
          omega
        have hk' : k < r := by omega
        have hn : ¬ a * rangeProduct y k + 1 ≤ tower a k := fun h =>
          hcut ⟨k,by omega,hk',h⟩
        omega
      have hz : ∀ i < r, 1 < refTerm a i := by
        intro i _
        exact Nat.succ_lt_succ (Nat.pow_pos (n := 2^i) (show 0 < a+1 by omega))
      have hmz : ∀ i j, i ≤ j → j < r → refTerm a i ≤ refTerm a j := by
        intro i j hij _
        exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < a+1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) hij)) 1
      have hc := compare r (refTerm a) y hz hy hmz hmy hprefix
      let P := rangeProduct (refTerm a) r
      let Q := rangeProduct (fun i => refTerm a i - 1) r
      let Y := rangeProduct y r
      let V := rangeProduct (fun i => y i - 1) r
      have hY : 0 < Y := prefix_pos y r (fun i hi => Nat.lt_trans (by decide) (hy i hi))
      have hbound : ((a+1)*Q)*Y ≤ (a*P)*Y :=
        calc ((a+1)*Q)*Y = (a+1)*(Q*Y) := Nat.mul_assoc _ _ _
             _ ≤ b*(V*P) := Nat.mul_le_mul (by omega) hc
             _ = (b*V)*P := (Nat.mul_assoc _ _ _).symm
             _ = (a*Y)*P := congrArg (fun n => n * P) hbal
             _ = (a*P)*Y := by ac_rfl
      have hbad := Nat.le_of_mul_le_mul_right hbound hY
      obtain ⟨h₁,h₂⟩ := ref_identities a r
      change (a+1) * rangeProduct (fun i => refTerm a i - 1) r ≤ a * rangeProduct (refTerm a) r at hbad
      omega

end Goto

open Finset

namespace Goto

/-- Bernoulli's inequality gives the multiplicative supporting line at Y. -/
private theorem nielsen_tangent (X Y : ℚ) (d : ℕ) (hX : 1 < X) (hY : 1 < Y)
    (hd : (d : ℚ) = Y - 1) :
    (((X - 1) / X) / ((Y - 1) / Y)) ^ d ≤ X / Y := by
  let t := ((X - 1) / X) / ((Y - 1) / Y)
  have hx : 0 < X := by linarith
  have hy : 0 < Y := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have balance : Y / X = 1 + (d : ℚ) * (1 - t) := by
    dsimp [t]
    rw [hd]
    field_simp <;> ring
  have ht' : 1 - t ≤ t⁻¹ - 1 := by
    have h : (1 - t + 1) * t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    have h' : 1 - t + 1 ≤ 1 / t := (le_div_iff₀ ht).2 h
    simpa [one_div] using (le_sub_iff_add_le.mpr h')
  have hu : Y / X ≤ (t⁻¹) ^ d := calc
    Y / X = 1 + (d : ℚ) * (1 - t) := balance
    _ ≤ 1 + (d : ℚ) * (t⁻¹ - 1) := by gcongr
    _ ≤ (t⁻¹) ^ d := one_add_mul_sub_le_pow (by positivity) d
  simpa only [← inv_pow, inv_inv, inv_div] using inv_anti₀ (div_pos hy hx) hu

/-- Descending nonnegative integer weights turn prefix-product bounds into a weighted bound. -/
private theorem nielsen_prefix_weight (r : ℕ) (z : ℕ → ℚ) (w : ℕ → ℕ)
    (hz : ∀ i < r, 0 ≤ z i)
    (hw : ∀ i j, i ≤ j → j < r → w j ≤ w i)
    (hp : ∀ k ≤ r, (∏ i ∈ range k, z i) ≤ 1) :
    ∀ t : ℕ, (∀ i < r, t ≤ w i) → (∏ i ∈ range r, z i ^ (w i - t)) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro t ht
    have hprefix := ih (fun i hi => hz i (by omega))
      (fun i j hij hj => hw i j hij (by omega)) (fun k hk => hp k (by omega))
      (w r) (fun i hi => hw i r (by omega) (by omega))
    have hr := ht r (by omega)
    have split : (∏ i ∈ range (r+1), z i ^ (w i - t)) =
        (∏ i ∈ range r, z i ^ (w i - w r)) * (∏ i ∈ range (r+1), z i) ^ (w r - t) := by
      rw [prod_range_succ, prod_range_succ (f := z), mul_pow, ← mul_assoc, ← prod_pow, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro i hi
      have hwri := hw i r (Nat.le_of_lt (mem_range.mp hi)) (by omega)
      rw [← pow_add]
      congr 1
      omega
    rw [split]
    have hnon : 0 ≤ ∏ i ∈ range (r+1), z i :=
      prod_nonneg fun i hi => hz i (mem_range.mp hi)
    exact (mul_le_mul_of_nonneg_right hprefix (pow_nonneg hnon _)).trans
      (by simpa using (pow_le_one₀ (n := w r - t) hnon (hp _ le_rfl)))

/-- Ordered prefix-product comparison (Nielsen, Lemma 1.2).
The right-hand list's order is enough for the weak inequality. -/
theorem nielsen_major (r : ℕ) (x y : ℕ → ℕ) (hx : ∀ i < r, 1 < x i)
    (hy : ∀ i < r, 1 < y i) (_hmx : ∀ i j, i ≤ j → j < r → x i ≤ x j)
    (hmy : ∀ i j, i ≤ j → j < r → y i ≤ y j)
    (hprefix : ∀ k ≤ r, (∏ i ∈ range k, x i) ≤ ∏ i ∈ range k, y i) :
    (∏ i ∈ range r, (x i - 1)) * (∏ i ∈ range r, y i) ≤
      (∏ i ∈ range r, (y i - 1)) * (∏ i ∈ range r, x i) := by
  let d (i : ℕ) := y i - 1
  let D := ∏ i ∈ range r, d i
  let w (i : ℕ) := D / d i
  let z (i : ℕ) : ℚ := (x i : ℚ) / y i
  let v (i : ℕ) : ℚ := ((x i - 1 : ℕ) : ℚ) / (x i : ℚ) / (((y i - 1 : ℕ) : ℚ) / (y i : ℚ))
  have hd (i) (hi : i < r) : 0 < d i := by have := hy i hi; dsimp [d]; omega
  have hD : 0 < D := prod_pos (fun i hi => hd i (mem_range.mp hi))
  have hzw := nielsen_prefix_weight r z w (fun i hi => by dsimp [z]; positivity)
    (fun i j hij hj => Nat.div_le_div_left (Nat.sub_le_sub_right (hmy i j hij hj) 1)
      (hd i (lt_of_le_of_lt hij hj))) (fun k hk => by
        dsimp [z]
        rw [prod_div_distrib]
        apply (div_le_one (prod_pos fun i hi => by
          have := hy i (lt_of_lt_of_le (mem_range.mp hi) hk)
          positivity)).2
        exact_mod_cast hprefix k hk) 0 (fun _ _ => Nat.zero_le _)
  simp only [Nat.sub_zero] at hzw
  have hv (i) (hi : i < r) : 0 ≤ v i := by dsimp [v]; positivity
  have hstep (i) (hi : i < r) : v i ^ D ≤ z i ^ w i := by
    have hx' := hx i hi
    have hy' := hy i hi
    have hdi : d i ∣ D := Finset.dvd_prod_of_mem d (mem_range.mpr hi)
    have hmul : d i * w i = D := by
      dsimp [w]
      simpa only [Nat.mul_comm (d i)] using Nat.div_mul_cancel hdi
    have hd' : ((d i : ℕ) : ℚ) = (y i : ℚ) - 1 := Nat.cast_sub (by omega)
    have ht : v i ^ d i ≤ z i := by
      dsimp [v, z]
      rw [Nat.cast_sub (show 1 ≤ x i by omega), Nat.cast_sub (show 1 ≤ y i by omega)]
      simpa only [Nat.cast_one] using
        nielsen_tangent (x i) (y i) (d i) (by exact_mod_cast hx') (by exact_mod_cast hy') hd'
    calc
      v i ^ D = (v i ^ d i) ^ w i := by rw [← pow_mul, hmul]
      _ ≤ z i ^ w i := pow_le_pow_left₀ (pow_nonneg (hv i hi) _) ht _
  have hpower : (∏ i ∈ range r, v i) ^ D ≤ 1 := by
    rw [← prod_pow]
    exact (prod_le_prod (fun i hi => pow_nonneg (hv i (mem_range.mp hi)) _)
      (fun i hi => hstep i (mem_range.mp hi))).trans hzw
  have hfinal := (pow_le_one_iff_of_nonneg (prod_nonneg fun i hi => hv i (mem_range.mp hi))
    hD.ne').1 hpower
  dsimp [v] at hfinal
  simp only [prod_div_distrib] at hfinal
  have hxp : (0 : ℚ) < ∏ i ∈ range r, (x i : ℚ) :=
    prod_pos fun i hi => by have := hx i (mem_range.mp hi); positivity
  have hyp : (0 : ℚ) < ∏ i ∈ range r, (y i : ℚ) :=
    prod_pos fun i hi => by have := hy i (mem_range.mp hi); positivity
  have hym : (0 : ℚ) < ∏ i ∈ range r, ((y i - 1 : ℕ) : ℚ) :=
    prod_pos fun i hi => by exact_mod_cast hd i (mem_range.mp hi)
  have h := (div_le_div_iff₀ hxp hyp).1 ((div_le_one (div_pos hym hyp)).1 hfinal)
  exact_mod_cast h

end Goto

namespace Goto

-- The unitary divisor product formula below follows @adammcarter, OMA reduction R1
-- (blob 10c01c7ff558c9e08596993653aaa0a764ad4189).
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

/-- The denominators in the product equation are the full prime powers plus one. -/
theorem unitary_denominators {k n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hk : (n.primeFactors.erase 2).card ≤ k) :
    ∃ s : Finset ℕ, s.card ≤ k + 1 ∧ (∀ y ∈ s, 1 < y) ∧
      (∏ y ∈ s, y - 1) = n ∧ (∏ y ∈ s, y) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hpos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p : ℕ => p ^ n.factorization p + 1) n.primeFactors := by
    intro p hp q hq he
    have he' : p ^ n.factorization p = q ^ n.factorization q := Nat.add_right_cancel he
    have hpf := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    rw [he', Nat.primeFactors_prime_pow (hexp q hq).ne' (Nat.prime_of_mem_primeFactors hq)] at hpf
    exact (Finset.singleton_inj.mp hpf).symm
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p + 1), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    have := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (n.factorization p)
    omega
  · rw [Finset.prod_image hinj]
    simpa using prod_primeFactors_pow_self hpos.ne'
  · rw [Finset.prod_image hinj]
    simpa only [Nat.add_comm 1] using hsum

/-- An increasing enumeration of a finite set, extended outside the index range. -/
noncomputable def denomAt (s : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else 2

theorem denomAt_mem (s : Finset ℕ) {i : ℕ} (hi : i < s.card) : denomAt s i ∈ s := by
  simpa only [denomAt, dif_pos hi] using s.orderEmbOfFin_mem rfl ⟨i, hi⟩

theorem denomAt_mono (s : Finset ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < s.card) :
    denomAt s i ≤ denomAt s j := by
  have hi := lt_of_le_of_lt hij hj
  simp only [denomAt, dif_pos hi, dif_pos hj]
  exact (s.orderEmbOfFin rfl).monotone (show (⟨i, hi⟩ : Fin s.card) ≤ ⟨j, hj⟩ from hij)

/-- Both products over the enumeration are the products used to extract the factors. -/
theorem prod_denomAt (s : Finset ℕ) (g : ℕ → ℕ) :
    (∏ i ∈ Finset.range s.card, g (denomAt s i)) = ∏ y ∈ s, g y := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => g (denomAt s i))]
  calc
    (∏ i : Fin s.card, g (denomAt s i)) =
        ∏ i : Fin s.card, g (s.orderEmbOfFin rfl i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [denomAt, i.isLt]
    _ = ∏ y ∈ s, g y := by
      conv_rhs => rw [← s.map_orderEmbOfFin_univ (h := rfl)]
      rw [Finset.prod_map]
      rfl

end Goto

namespace Goto

theorem rangeProduct_eq_prod_range (f : ℕ → ℕ) (m : ℕ) :
    rangeProduct f m = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp [rangeProduct]
  | succ m ih => rw [rangeProduct, ih, Finset.prod_range_succ]

theorem productComparison_of_finset : ProductComparison := by
  intro r x y hx hy hmx hmy hp
  simp only [rangeProduct_eq_prod_range] at hp ⊢
  exact nielsen_major r x y hx hy hmx hmy hp

end Goto

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48.H1 := by
  intro k n hn hk
  obtain ⟨s, hcard, hpositive, hminus, hprod⟩ := Goto.unitary_denominators hn hk
  let y := Goto.denomAt s
  have hden : Goto.rangeProduct y s.card = 2 * n := by
    rw [Goto.rangeProduct_eq_prod_range]
    exact (Goto.prod_denomAt s id).trans hprod
  have hnum : Goto.rangeProduct (fun i => y i - 1) s.card = n := by
    rw [Goto.rangeProduct_eq_prod_range]
    exact (Goto.prod_denomAt s (fun v => v - 1)).trans hminus
  have h := Goto.nielsen_bound Goto.productComparison_of_finset s.card 1 2 y
    (by decide) (by decide) (fun i hi => hpositive _ (Goto.denomAt_mem s hi))
    (fun i j hij hj => Goto.denomAt_mono s hij hj) (by rw [hnum, hden, Nat.one_mul])
  rw [Nat.one_mul, hden] at h
  apply Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (show n ≤ 2 * n by omega) h)
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hcard)
