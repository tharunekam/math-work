import OMAStatements.S_mo_361229

/-
Adapted from AxiomMath/RiemannJensen, commit 99f4e82d63ea2decb9a671d7e49595b7f79dcee6.
Original file: RiemannJensen/Dedekind/EulerProductBridge.lean.
Released under Apache-2.0; full license and original source are preserved with this packet.
Changes: retain the Dirichlet-series Euler identity and prime-log summability only;
replace the newer finite norm-fiber API with the pinned Mathlib theorem.
-/

namespace RiemannJensen

set_option autoImplicit false

noncomputable section

open NumberField Filter Complex
open scoped Topology Classical

namespace EulerProductBridge

namespace P6B

namespace ZetaNeZero

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n`. -/
def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- The Dedekind zeta function is the L-series of the ideal-counting function `idealCount K`. -/
theorem dedekindZeta_eq_LSeries (z : ℂ) :
    dedekindZeta K z = LSeries (fun n => (idealCount K n : ℂ)) z := rfl

/-- There are finitely many ideals of `𝓞 K` of a given absolute norm. -/
scoped instance finite_fiber (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
  (Ideal.finite_setOfPred_absNorm_eq n).to_subtype

/-- There is exactly one ideal of absolute norm `0`, the zero ideal. -/
@[simp]
theorem idealCount_zero : idealCount K 0 = 1 := by
  rw [idealCount]
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
    { default := ⟨⊥, Ideal.absNorm_eq_zero_iff.mpr rfl⟩
      uniq := fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2) }
  exact Nat.card_unique

/-- The number of nonzero ideals of norm at most `n`, divided by `n`, tends to the residue
`dedekindZeta_residue K`. -/
theorem tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  rw [dedekindZeta_residue]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = idealCount K 0 from (idealCount_zero K).symm,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le)]
  simp only [idealCount]
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The number of nonzero ideals of norm at most `n` is `O(n)`. -/
theorem isBigO_sum_idealCount :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (tendsto_sum_idealCount_div K)
    filter_upwards [eventually_ne_atTop 0] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr hn)
  exact h1.congr_right fun n => (Real.rpow_one _).symm

/-- The L-series of `idealCount K` converges absolutely for `Re z > 1`. -/
theorem LSeriesSummable_idealCount {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) z := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
      (isBigO_sum_idealCount K) (fun n => Nat.cast_nonneg _) zero_le_one hz

/-- For real `σ > 1`, the series `∑ N(I)^(-σ)` over the ideals of `𝓞 K` converges. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ) := by
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  rw [← e.summable_iff]
  have hnn : ∀ p, 0 ≤ ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) p := fun p =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) ⟨n, c⟩ = (n : ℝ) ^ (-σ) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  simp_rw [hfib, tsum_const, nsmul_eq_mul]
  have hL : Summable fun n => ‖LSeries.term (fun n => (idealCount K n : ℂ)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_idealCount K (z := σ) (by simpa using hσ))
  refine hL.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (by linarith : σ ≠ 0)), mul_zero]
  · rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    rfl

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` converges absolutely. -/
theorem summable_norm_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)‖ := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  refine (summable_absNorm_rpow K hz).congr fun I => ?_
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h | h
  · rw [h, Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow hz0, norm_zero,
      Real.zero_rpow (neg_ne_zero.mpr (by linarith : z.re ≠ 0))]
  · rw [Complex.norm_natCast_cpow_of_pos h, Complex.neg_re]

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` is summable. -/
theorem summable_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) :=
  (summable_norm_absNorm_cpow K hz).of_norm

/-- For `Re z > 1`, `dedekindZeta K z` is the sum of `N(I)^(-z)` over the ideals `I` of `𝓞 K`. -/
theorem tsum_absNorm_cpow_eq_dedekindZeta {z : ℂ} (hz : 1 < z.re) :
    ∑' I : Ideal (𝓞 K), ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) = dedekindZeta K z := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  have hs : Summable ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) :=
    e.summable_iff.mpr (summable_absNorm_cpow K hz)
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) ⟨n, c⟩ = (n : ℂ) ^ (-z) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  rw [← e.tsum_eq, show (fun c => (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) (e c))
      = (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e from rfl, hs.tsum_sigma,
    dedekindZeta_eq_LSeries, LSeries]
  refine tsum_congr fun n => ?_
  simp_rw [hfib]
  rw [tsum_const, ← idealCount, nsmul_eq_mul, LSeries.term_def]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Complex.zero_cpow hz0, mul_zero]
  · rw [Complex.cpow_neg, div_eq_mul_inv]

/-- The prime ideals of `𝓞 K`. -/
abbrev Primes : Type u := {Q : Ideal (𝓞 K) // Prime Q}

/-- The nonzero ideals of `𝓞 K` all of whose prime divisors lie in the finite set `T`. -/
def primeSet (T : Finset (Primes K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T}

omit [NumberField K] in
/-- An ideal lies in `primeSet K T` iff it is nonzero and all its prime divisors lie in `T`. -/
@[simp]
theorem mem_primeSet_iff {T : Finset (Primes K)} {I : Ideal (𝓞 K)} :
    I ∈ primeSet K T ↔ I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T := Iff.rfl

/-- The only nonzero ideal with no prime divisors is the unit ideal. -/
theorem primeSet_empty : primeSet K ∅ = {⊤} := by
  ext I
  simp only [primeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hI0, hprime⟩
    by_contra hne
    have hnu : ¬IsUnit I := fun h => hne (Ideal.isUnit_iff.mp h)
    obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_factors hI0 hnu
    exact absurd (hprime ⟨P, UniqueFactorizationMonoid.prime_of_factor P hP⟩
      (UniqueFactorizationMonoid.dvd_of_mem_factors hP)) (Finset.notMem_empty _)
  · rintro rfl
    exact ⟨Ideal.one_eq_top (R := 𝓞 K) ▸ one_ne_zero, fun Q hdvd =>
      absurd (Ideal.isUnit_iff.mpr (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd))) Q.2.not_isUnit⟩

/-- A prime ideal has absolute norm at least `2`. -/
theorem two_le_absNorm (Q : Primes K) : 2 ≤ Ideal.absNorm Q.1 := by
  have h0 : Ideal.absNorm Q.1 ≠ 0 := fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff])
  have h1 : Ideal.absNorm Q.1 ≠ 1 := fun h =>
    Q.2.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

/-- For a prime ideal `Q` and `Re s > 0`, `‖N(Q)^(-s)‖ < 1`. -/
theorem norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    ‖((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_absNorm K Q
  rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
  have h1 : (1 : ℝ) < (Ideal.absNorm Q.1 : ℕ) := by exact_mod_cast h2
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

/-- For a prime ideal `Q` and `Re s > 0`, the Euler factor `1 - N(Q)^(-s)` is nonzero. -/
theorem one_sub_absNorm_cpow_ne_zero {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    (1 : ℂ) - ((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h =>
  (norm_absNorm_cpow_neg_lt_one K hs Q).ne' (by rw [← sub_eq_zero.mp h, norm_one])

/-- For natural numbers `m`, `k` and complex `v`, `(m ^ k) ^ v = (m ^ v) ^ k`. -/
theorem cpow_pow_natCast (m k : ℕ) (v : ℂ) :
    ((m ^ k : ℕ) : ℂ) ^ v = ((m : ℂ) ^ v) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- Multiplying an ideal of `primeSet K T` by a power of `P` gives an ideal of
`primeSet K (insert P T)`. -/
theorem pow_mul_mem_primeSet_insert (P : Primes K) {T : Finset (Primes K)} (k : ℕ)
    {c : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) : P.1 ^ k * c ∈ primeSet K (insert P T) := by
  refine ⟨mul_ne_zero (pow_ne_zero k P.2.ne_zero) hc.1, fun Q hdvd => ?_⟩
  rcases (Prime.dvd_mul Q.2).mp hdvd with hQP | hQc
  · obtain rfl : Q = P := Subtype.ext
      (associated_iff_eq.mp (Prime.associated_of_dvd Q.2 P.2 (Q.2.dvd_of_dvd_pow hQP)))
    exact Finset.mem_insert_self _ T
  · exact Finset.mem_insert_of_mem (hc.2 Q hQc)

/-- For `P ∉ T` and `c ∈ primeSet K T`, `P ^ k * c = P ^ k' * c'` with `k ≤ k'` forces
`k = k'` and `c = c'`. -/
theorem eq_of_pow_mul_eq_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T)
    {k k' : ℕ} {c c' : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) (hkk : k ≤ k')
    (h : P.1 ^ k * c = P.1 ^ k' * c') : k = k' ∧ c = c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  rw [pow_add, mul_assoc] at h
  have hcc : c = P.1 ^ d * c' := mul_left_cancel₀ (pow_ne_zero k P.2.ne_zero) h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨rfl, by simpa using hcc⟩
  · exact (hPT (hc.2 P (hcc ▸ dvd_mul_of_dvd_left (dvd_pow_self P.1 hd.ne') c'))).elim

/-- For `P ∉ T`, the map `(k, c) ↦ P ^ k * c` is a bijection from `ℕ × primeSet K T` onto
`primeSet K (insert P T)`. -/
theorem bijective_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T) :
    Function.Bijective fun kc : ℕ × primeSet K T =>
      (⟨P.1 ^ kc.1 * kc.2.1, pow_mul_mem_primeSet_insert K P kc.1 kc.2.2⟩ :
        primeSet K (insert P T)) := by
  constructor
  · rintro ⟨k, c⟩ ⟨k', c'⟩ hab
    have hval : P.1 ^ k * c.1 = P.1 ^ k' * c'.1 := congrArg Subtype.val hab
    rcases le_total k k' with hkk | hkk
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c.2 hkk hval
      exact Prod.ext h1 (Subtype.ext h2)
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c'.2 hkk hval.symm
      exact Prod.ext h1.symm (Subtype.ext h2.symm)
  · rintro ⟨J, hJ0, hJmem⟩
    obtain ⟨c, hc, hPc⟩ :=
      (FiniteMultiplicity.of_not_isUnit P.2.not_isUnit hJ0).exists_eq_pow_mul_and_not_dvd
    have hc0 : c ≠ 0 := fun h => hJ0 (by rw [hc, h, mul_zero])
    have hcmem : c ∈ primeSet K T := by
      refine ⟨hc0, fun Q hQc => ?_⟩
      rcases Finset.mem_insert.mp (hJmem Q (hc ▸ dvd_mul_of_dvd_right hQc _)) with rfl | hQT
      · exact absurd hQc hPc
      · exact hQT
    exact ⟨⟨multiplicity P.1 J, ⟨c, hcmem⟩⟩, Subtype.ext hc.symm⟩

/-- For `Re s > 1` and a prime `P ∉ T`, adjoining `P` to `T` multiplies the sum of `N(I)^(-s)`
over `primeSet K T` by the Euler factor `(1 - N(P)^(-s))⁻¹`. -/
theorem tsum_primeSet_insert {s : ℂ} (hs : 1 < s.re) (P : Primes K)
    {T : Finset (Primes K)} (hPT : P ∉ T) :
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let e := Equiv.ofBijective _ (bijective_pow_mul_primeSet K P hPT)
  calc
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
        = ∑' kc : ℕ × primeSet K T,
            ((Ideal.absNorm (e kc).1 : ℕ) : ℂ) ^ (-s) :=
      (e.tsum_eq _).symm
    _ = ∑' kc : ℕ × primeSet K T,
          ((((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ kc.1
            * ((Ideal.absNorm kc.2.1 : ℕ) : ℂ) ^ (-s)) := by
      refine tsum_congr fun kc => ?_
      rw [show (e kc).1 = P.1 ^ kc.1 * kc.2.1 from rfl, map_mul, map_pow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, cpow_pow_natCast]
    _ = (∑' k : ℕ, (((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ k)
          * ∑' J : primeSet K T, ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) :=
      (tsum_mul_tsum_of_summable_norm
        (summable_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)).norm
        ((summable_norm_absNorm_cpow K hs).subtype _)).symm
    _ = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
      rw [tsum_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)]

/-- For `Re s > 1` and a finite set `T` of primes, the sum of `N(I)^(-s)` over `primeSet K T` is
the product of the Euler factors `(1 - N(P)^(-s))⁻¹` over `P ∈ T`. -/
theorem tsum_primeSet_eq_prod {s : ℂ} (hs : 1 < s.re) (T : Finset (Primes K)) :
    ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [primeSet_empty,
      tsum_singleton ⊤ (fun J : Ideal (𝓞 K) => ((Ideal.absNorm J : ℕ) : ℂ) ^ (-s)),
      Finset.prod_empty, Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow]
  | insert P T hPT ih =>
    rw [tsum_primeSet_insert K hs P hPT, Finset.prod_insert hPT, ih]

/-- A nonzero ideal whose prime factors all lie in `T` belongs to `primeSet K T`. -/
theorem mem_primeSet_of_factors {I : Ideal (𝓞 K)} (hI : I ≠ 0) {T : Finset (Primes K)}
    (hT : ∀ Q : Primes K, Q.1 ∈ UniqueFactorizationMonoid.factors I → Q ∈ T) :
    I ∈ primeSet K T := by
  refine ⟨hI, fun Q hdvd => ?_⟩
  obtain ⟨R, hR, hQR⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hI Q.2.irreducible hdvd
  exact hT Q (associated_iff_eq.mp hQR ▸ hR)

omit [NumberField K] in
/-- If every nonzero ideal of `F` lies in `S`, then for a nonnegative `g` with `g 0 = 0`, the
indicator of `g` on `Sᶜ` is bounded by its indicator on `Fᶜ`. -/
theorem indicator_compl_le_of_subset_ne_zero {S F : Set (Ideal (𝓞 K))} {g : Ideal (𝓞 K) → ℝ}
    (hg : ∀ I, 0 ≤ g I) (hg0 : g 0 = 0) (hin : ∀ I ∈ F, I ≠ 0 → I ∈ S) (I : Ideal (𝓞 K)) :
    Sᶜ.indicator g I ≤ Fᶜ.indicator g I := by
  by_cases hI0 : I = 0
  · calc Sᶜ.indicator g I ≤ g I := Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => hg I)
      _ = 0 := by rw [hI0, hg0]
      _ ≤ Fᶜ.indicator g I := Set.indicator_nonneg (fun _ _ => hg _) _
  · by_cases hmem : I ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      exact Set.indicator_nonneg (fun _ _ => hg _) _
    · rw [Set.indicator_of_mem (Set.mem_compl hmem),
        Set.indicator_of_mem (Set.mem_compl fun h => hmem (hin I h hI0))]

/-- For an absolutely summable `f` on ideals with `f 0 = 0`, the sums of `f` over `primeSet K T`
tend to the sum of `f` over all ideals as the finite set `T` of primes grows. -/
theorem tendsto_tsum_primeSet_of_summable {f : Ideal (𝓞 K) → ℂ}
    (hf : Summable fun I => ‖f I‖) (hf0 : f 0 = 0) :
    Tendsto (fun T : Finset (Primes K) => ∑' I : primeSet K T, f I) atTop (𝓝 (∑' I, f I)) := by
  have htail : Tendsto (fun F : Finset (Ideal (𝓞 K)) =>
      ∑' I, ((↑F : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (fun I => ‖f I‖)).congr fun F =>
      tsum_subtype ((↑F : Set (Ideal (𝓞 K)))ᶜ) (fun I => ‖f I‖)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine ⟨F₀.biUnion (fun I =>
      ((UniqueFactorizationMonoid.factors I).toFinset).subtype Prime), fun T hT => ?_⟩
  have hin : ∀ I ∈ F₀, I ≠ 0 → I ∈ primeSet K T := fun I hI hI0 =>
    mem_primeSet_of_factors K hI0 fun Q hQ => hT <|
      Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_subtype.mpr (Multiset.mem_toFinset.mpr hQ)⟩
  have hbound := hF₀ F₀ le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun I =>
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) I)] at hbound
  have hsplit := hf.of_norm.tsum_subtype_add_tsum_subtype_compl (primeSet K T)
  rw [dist_eq_norm, show (∑' I : primeSet K T, f I) - ∑' I, f I = -∑' I : ↥(primeSet K T)ᶜ, f I by
    rw [← hsplit, sub_add_cancel_left], norm_neg]
  calc ‖∑' I : ↥(primeSet K T)ᶜ, f I‖
      ≤ ∑' I : ↥(primeSet K T)ᶜ, ‖f I‖ := norm_tsum_le_tsum_norm (hf.subtype _)
    _ = ∑' I, ((primeSet K T)ᶜ).indicator (fun I => ‖f I‖) I :=
      tsum_subtype ((primeSet K T)ᶜ) (fun I => ‖f I‖)
    _ ≤ ∑' I, ((↑F₀ : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I :=
      Summable.tsum_le_tsum
        (indicator_compl_le_of_subset_ne_zero K (g := fun I => ‖f I‖) (fun _ => norm_nonneg _)
          (by rw [hf0, norm_zero]) fun I hI => hin I (Finset.mem_coe.mp hI))
        (hf.indicator _) (hf.indicator _)
    _ < ε := hbound

/-- For `Re s > 1`, `dedekindZeta K s` is the exponential of the sum of `-log (1 - N(P)^(-s))`
over the prime ideals `P`. -/
theorem dedekindZeta_eq_exp_tsum_neg_log {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))) := by
  have hsz : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)
  have hsum : Summable (fun P : Primes K => ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_absNorm_cpow K hs).comp_injective Subtype.val_injective
  have hlim1 : Tendsto (fun T : Finset (Primes K) =>
      ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹) atTop
      (𝓝 (cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))))) := by
    refine ((Complex.continuous_exp.tendsto _).comp hsum.clog_one_sub.neg.hasSum).congr fun T => ?_
    simp only [Function.comp_apply]
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun P _ => by
      rw [exp_neg, exp_log (one_sub_absNorm_cpow_ne_zero K (zero_lt_one.trans hs) P)]
  have h := tendsto_tsum_primeSet_of_summable K
    (f := fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s))
    (summable_norm_absNorm_cpow K hs)
    (by simp [Complex.zero_cpow hsz])
  rw [tsum_absNorm_cpow_eq_dedekindZeta K hs] at h
  exact tendsto_nhds_unique (h.congr fun T => tsum_primeSet_eq_prod K hs T) hlim1

/-- The Dedekind zeta function does not vanish for `Re s > 1`. -/
theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
  exact Complex.exp_ne_zero _

end P6B.ZetaNeZero

end EulerProductBridge

/-- The height-one primes of `𝓞 K` are equivalent to its prime ideals. -/
def dedekindPrimesEquiv (K : Type) [Field K] [NumberField K] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ EulerProductBridge.P6B.ZetaNeZero.Primes K where
  toFun v := ⟨v.asIdeal, v.prime⟩
  invFun Q := ⟨Q.1, Ideal.isPrime_of_prime Q.2, fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  left_inv v := rfl
  right_inv Q := rfl

/-- The ideal underlying `dedekindPrimesEquiv K v` is `v.asIdeal`. -/
@[simp]
theorem dedekindPrimesEquiv_apply_coe (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : (dedekindPrimesEquiv K v).1 = v.asIdeal :=
  rfl

/-- The ideal of the height-one prime `(dedekindPrimesEquiv K).symm Q` is `Q`. -/
@[simp]
theorem dedekindPrimesEquiv_symm_apply_asIdeal (K : Type) [Field K] [NumberField K]
    (Q : EulerProductBridge.P6B.ZetaNeZero.Primes K) :
    ((dedekindPrimesEquiv K).symm Q).asIdeal = Q.1 :=
  rfl

/-- For `Re s > 1`, the series of `-log (1 - N(p)^(-s))` over the height-one primes `p` is
summable. -/
theorem dedekindPrimeLog_summable (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-s))) :=
  (dedekindPrimesEquiv K).symm.summable_iff.mp
    ((EulerProductBridge.P6B.ZetaNeZero.summable_absNorm_cpow K hs).comp_injective
      Subtype.val_injective).clog_one_sub.neg


end

end RiemannJensen









namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Error when the logarithm of an Euler factor is replaced by its first term. -/
noncomputable def remainder (x : ℝ) : ℝ := -Real.log (1-x) - x

theorem remainder_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 ≤ remainder x ∧ remainder x ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hinv := Real.one_sub_inv_le_log_of_pos hp
  unfold remainder
  constructor
  · linarith
  · have hh : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      have := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)
      nlinarith
    linarith

/-- A summable square majorant controls the entire infinite Euler-log tail by a fixed
constant, independently of the real parameter tending to the convergence boundary. -/
theorem tsum_remainder_bounds {ι : Type*} (x b : ι → ℝ)
    (hc : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) (hb : ∀ i, (x i)^2 ≤ b i) (h : Summable b) :
    0 ≤ ∑' i, remainder (x i) ∧ (∑' i, remainder (x i)) ≤ ∑' i, 2 * b i := by
  have h0 (i : ι) := (remainder_bounds (hc i).1 (hc i).2).1
  have h2 (i : ι) : remainder (x i) ≤ 2*b i :=
    ((remainder_bounds (hc i).1 (hc i).2).2).trans (by linarith [hb i])
  have hs : Summable (fun i => 2*b i) := h.mul_left 2
  have hr : Summable (fun i => remainder (x i)) := .of_nonneg_of_le h0 h2 hs
  exact ⟨tsum_nonneg h0, hr.tsum_le_tsum h2 hs⟩

/-- In particular these higher Euler-log terms contribute zero to logarithmic
component growth. One only needs a common summable square majorant. -/
theorem normalized_remainder_tendsto_zero {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ)
    (hc : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (hb : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i) (h : Summable b) :
    Tendsto (fun t : ℝ => (∑' i, remainder (x t i)) / Real.log (1/t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Real.log (1/t) := hl.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => (∑' i, 2*b i) / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht,hd] with t ht hd
    exact div_nonneg (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).1 hd.le
  · filter_upwards [ht,hd] with t ht hd
    exact div_le_div_of_nonneg_right (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).2 hd.le

end ProfiniteDomain.LogEulerTail





namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Only a real-axis leading term is required: t^k exp(L(t)) tending to a
positive constant forces L(t)/log(1/t) to tend to k. -/
theorem normalized_log_of_real_pole (L : ℝ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (L t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => L t / Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have hd : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp pole
  have hcorr : Tendsto (fun t : ℝ => Real.log (t^k * Real.exp (L t)) / Real.log (1/t))
      (𝓝[>] 0) (𝓝 0) := hlog.div_atTop hd
  have hconst : Tendsto (fun _ : ℝ => (k:ℝ)) (𝓝[>] 0) (𝓝 (k:ℝ)) := tendsto_const_nhds
  have hcomb := hconst.add hcorr
  rw [add_zero] at hcomb
  apply hcomb.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hd.eventually (eventually_gt_atTop 0)] with t ht htlog
  simp only [Pi.add_apply, Real.log_mul (pow_ne_zero _ ht.ne') (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,one_div,Real.log_inv] at *
  have hn : Real.log t ≠ 0 := by linarith
  field_simp
  <;> ring

/-- A positive arithmetic Euler-product pole with summable first terms and a square
majorant gives the leading coefficient of the prime (closed-point) terms alone. -/
theorem first_terms_of_pole {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ) (k : ℕ) {c : ℝ}
    (hc : 0 < c) (hb : Summable b)
    (small : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (major : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i)
    (sum : ∀ t > 0, Summable (x t))
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (∑' i, -Real.log (1-x t i)))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i)/Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have full := normalized_log_of_real_pole (fun t => ∑' i, -Real.log (1-x t i)) k hc pole
  have er := normalized_remainder_tendsto_zero x b small major hb
  have h := full.sub er
  rw [sub_zero] at h
  apply h.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have hr : Summable (fun i => remainder (x t i)) := by
    apply Summable.of_nonneg_of_le (fun i => (remainder_bounds (small t ht i).1 (small t ht i).2).1)
      (fun i => ((remainder_bounds (small t ht i).1 (small t ht i).2).2).trans
        (show 2 * (x t i)^2 ≤ 2*b i by linarith [major t ht i])) (hb.mul_left 2)
  have heq : (fun i => -Real.log (1-x t i)) = fun i => x t i + remainder (x t i) := by
    funext i
    unfold remainder
    ring
  simp only [Pi.sub_apply,heq,(sum t ht).tsum_add hr,add_div,add_sub_cancel_right]

end ProfiniteDomain.LogEulerTail





namespace ProfiniteDomain.ArithmeticPole

open Filter Topology

noncomputable def shiftedDedekindReal (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  (NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ)).re

/-- The existing class number formula gives a positive real-axis residue
after translating the pole from one to zero. -/
theorem dedekind_real_residue (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => t * shiftedDedekindReal K t) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have hshift : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => t + 1) := by fun_prop
      simpa using (h.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 1 < t + 1
      change 0 < t at ht
      linarith
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hshift
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, shiftedDedekindReal, Complex.mul_re] using hr

/-- Every number field contributes one logarithmic pole. This conclusion uses
the proved class number formula and no unproved analytic assumptions. -/
theorem dedekind_log_order_one (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => Real.log (shiftedDedekindReal K t) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hp := dedekind_real_residue K
  have hc := NumberField.dedekindZeta_residue_pos K
  have hpos := (tendsto_order.1 hp).1 0 hc
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp (Real.log (shiftedDedekindReal K t)))
      (𝓝[>] 0) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin, hpos] with t ht hprod
    have ht' : 0 < t := ht
    have hz : 0 < shiftedDedekindReal K t := pos_of_mul_pos_left (by simpa only [mul_comm] using hprod) ht'.le
    simp only [pow_one, Real.exp_log hz]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.normalized_log_of_real_pole
      (fun t => Real.log (shiftedDedekindReal K t)) 1 hc hpole)

end ProfiniteDomain.ArithmeticPole





namespace ProfiniteDomain.PrimeIdealMass

open Filter Topology IsDedekindDomain
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

noncomputable def primeWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Ideal.absNorm p.asIdeal : ℝ) ^ (-(t + 1))

theorem primeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) => p.asIdeal) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem primeWeight_small (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ primeWeight K t p ∧ primeWeight K t p ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  have hpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  unfold primeWeight
  calc
    _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by nlinarith)

theorem primeWeight_square_le (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (primeWeight K t p)^2 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  unfold primeWeight
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (-(t + 1)) 2]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)

theorem primeWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (primeWeight K t) :=
  (summable_absNorm_rpow K (show 1 < t + 1 by linarith)).comp_injective
    (primeIdeal_injective K)

theorem primeSquareMajorant_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
  (summable_absNorm_rpow K (σ := 2) (by norm_num)).comp_injective
    (primeIdeal_injective K)

/-- The actual Dedekind function is the exponential of the real Euler logarithm. -/
theorem dedekind_real_euler (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t) :
    Real.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      -Real.log (1 - primeWeight K t p)) =
      ProfiniteDomain.ArithmeticPole.shiftedDedekindReal K t := by
  have hs : 1 < (((t + 1 : ℝ) : ℂ)).re := by simpa using (show 1 < t + 1 by linarith)
  have heuler :
      NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ) =
      Complex.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) := by
    rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
    exact congrArg Complex.exp
      ((RiemannJensen.dedekindPrimesEquiv K).tsum_eq
        (fun P => -Complex.log
          (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))))).symm
  have hterm (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))) =
        ((-Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    have hcp : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)) =
        (primeWeight K t p : ℂ) := by
      simpa only [primeWeight, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow (Nat.cast_nonneg (Ideal.absNorm p.asIdeal)) (-(t + 1))).symm
    rw [hcp]
    have hnonneg : 0 ≤ 1 - primeWeight K t p := by
      have h := (primeWeight_small K t ht p).2
      linarith
    simpa only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] using
      congrArg Neg.neg (Complex.ofReal_log hnonneg).symm
  have hsum :
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) =
      ((∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hsum, ← Complex.ofReal_exp] at heuler
  have hr := congrArg Complex.re heuler
  simpa only [Complex.ofReal_re, ProfiniteDomain.ArithmeticPole.shiftedDedekindReal] using hr.symm

/-- Each number field contributes exactly one logarithmic unit of prime-ideal mass. -/
theorem primeIdeal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K), primeWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp
        (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
          -Real.log (1 - primeWeight K t p))) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply (ProfiniteDomain.ArithmeticPole.dedekind_real_residue K).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pow_one, dedekind_real_euler K t ht]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.first_terms_of_pole
      (primeWeight K)
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) 1
      (NumberField.dedekindZeta_residue_pos K)
      (primeSquareMajorant_summable K) (primeWeight_small K)
      (primeWeight_square_le K) (primeWeight_summable K) hpole)

end ProfiniteDomain.PrimeIdealMass

#print axioms RiemannJensen.EulerProductBridge.P6B.ZetaNeZero.dedekindZeta_eq_exp_tsum_neg_log

#print axioms ProfiniteDomain.ArithmeticPole.dedekind_real_residue

#print axioms ProfiniteDomain.PrimeIdealMass.primeWeight_small

#print axioms ProfiniteDomain.PrimeIdealMass.primeWeight_square_le

#print axioms ProfiniteDomain.PrimeIdealMass.primeWeight_summable

#print axioms ProfiniteDomain.PrimeIdealMass.primeSquareMajorant_summable

#print axioms ProfiniteDomain.PrimeIdealMass.dedekind_real_euler

#print axioms ProfiniteDomain.PrimeIdealMass.primeIdeal_mass_order_one





namespace ProfiniteDomain.MassEstimates

open Filter Topology IsDedekindDomain
open ProfiniteDomain.PrimeIdealMass
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

/-- A single summable error majorant preserves the logarithmic mass limit. -/
theorem tendsto_normalized_tsum_of_summable_error {ι : Type*}
    (x y : ℝ → ι → ℝ) (b : ι → ℝ) (c : ℝ) (hb : Summable b)
    (hy : ∀ t > 0, Summable (y t))
    (herror : ∀ t > 0, ∀ i, |x t i - y t i| ≤ b i)
    (hlim : Tendsto (fun t : ℝ => (∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 c) := by
  have hd (t : ℝ) (ht : 0 < t) : Summable (fun i => x t i - y t i) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hx (t : ℝ) (ht : 0 < t) : Summable (x t) :=
    ((hd t ht).add (hy t ht)).congr (fun i => sub_add_cancel (x t i) (y t i))
  have hbound (t : ℝ) (ht : 0 < t) :
      |(∑' i, x t i) - ∑' i, y t i| ≤ ∑' i, b i := by
    calc
      _ ≤ ∑' i, |x t i - y t i| := by
        simpa only [Real.norm_eq_abs, (hx t ht).tsum_sub (hy t ht)] using
          norm_tsum_le_tsum_norm ((hd t ht).norm)
      _ ≤ ∑' i, b i := by
        have hn := (hd t ht).norm
        simpa only [Real.norm_eq_abs] using
          hn.tsum_le_tsum
            (fun i => by simpa only [Real.norm_eq_abs] using herror t ht i) hb
  have hlog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hu : Tendsto (fun t : ℝ => (∑' i, b i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t)| ≤
        (∑' i, b i) / Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)] with t ht hl
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hbound t ht) hl.le
  have herr : Tendsto
      (fun t : ℝ => ((∑' i, x t i) - ∑' i, y t i) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hu.neg) hu ?_ ?_
    · exact he.mono fun t h => (abs_le.mp h).1
    · exact he.mono fun t h => (abs_le.mp h).2
  have h := herr.add hlim
  rw [zero_add] at h
  apply h.congr
  intro t
  dsimp only
  ring

theorem higher_prime_powers_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Summable (fun n : ℕ => primeWeight K t p ^ (n + 2)) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  simpa only [pow_add] using
    (summable_geometric_of_norm_lt_one hn).mul_right (primeWeight K t p ^ 2)

theorem higher_prime_powers_bound (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (∑' n : ℕ, primeWeight K t p ^ (n + 2)) ≤
      2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hs := primeWeight_small K t ht p
  have hn : ‖primeWeight K t p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    linarith [hs.2]
  have hu : (1 - primeWeight K t p)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith [hs.2])).2 (by linarith [hs.2])
  calc
    _ = (1 - primeWeight K t p)⁻¹ * primeWeight K t p ^ 2 := by
      simp_rw [pow_add]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hn]
    _ ≤ 2 * primeWeight K t p ^ 2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ ≤ 2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (primeWeight_square_le K t ht p) (by norm_num)

/-- Uniformly bounded normalized degree coefficients have a square-norm majorant
for their entire contribution in degrees at least two. -/
theorem bounded_higher_prime_powers (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * primeWeight K t p ^ (n + 2)) ∧
    0 ≤ (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ∧
    (∑' n : ℕ, a n * primeWeight K t p ^ (n + 2)) ≤
      2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have hx := (primeWeight_small K t ht p).1
  have h0 (n : ℕ) : 0 ≤ a n * primeWeight K t p ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) :
      a n * primeWeight K t p ^ (n + 2) ≤ M * primeWeight K t p ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hm := (higher_prime_powers_summable K t ht p).mul_left M
  have hs := Summable.of_nonneg_of_le h0 hle hm
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * primeWeight K t p ^ (n + 2) := hs.tsum_le_tsum hle hm
    _ = M * ∑' n : ℕ, primeWeight K t p ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (higher_prime_powers_bound K t ht p) hM
    _ = _ := by ring

/-- A square-root point-count error and the higher-degree square-norm tail are
both summable over the actual primes of a number field. -/
theorem summable_arithmetic_error (K : Type) [Field K] [NumberField K] (C M : ℝ) :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
        2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) := by
  have hhalf := (summable_absNorm_rpow K (σ := (3 / 2 : ℝ)) (by norm_num)).comp_injective
    (primeIdeal_injective K)
  exact (hhalf.mul_left C).add ((primeSquareMajorant_summable K).mul_left (2 * M))

theorem arithmetic_mass_order_one_of_error (K : Type) [Field K] [NumberField K]
    (A : ℝ → HeightOneSpectrum (NumberField.RingOfIntegers K) → ℝ) (C M : ℝ)
    (herror : ∀ t > 0, ∀ p,
      |A t p - primeWeight K t p| ≤
        C * (Ideal.absNorm p.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) +
          2 * M * (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :
    Tendsto (fun t : ℝ => (∑' p, A t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
  tendsto_normalized_tsum_of_summable_error A (primeWeight K) _ 1
    (summable_arithmetic_error K C M) (primeWeight_summable K)
    herror (primeIdeal_mass_order_one K)

end ProfiniteDomain.MassEstimates

#print axioms ProfiniteDomain.PrimeIdealMass.primeIdeal_mass_order_one

#print axioms ProfiniteDomain.MassEstimates.tendsto_normalized_tsum_of_summable_error

#print axioms ProfiniteDomain.MassEstimates.higher_prime_powers_summable

#print axioms ProfiniteDomain.MassEstimates.higher_prime_powers_bound

#print axioms ProfiniteDomain.MassEstimates.bounded_higher_prime_powers

#print axioms ProfiniteDomain.MassEstimates.summable_arithmetic_error

#print axioms ProfiniteDomain.MassEstimates.arithmetic_mass_order_one_of_error
