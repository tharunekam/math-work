import QuadraticResidual
import Mathlib.NumberTheory.Chebyshev

/-! # A quadratic Jacobsthal bound and the canonical covering length

The argument in the FormalConjectures notes on Erdős 687 applies the quadratic
Jacobsthal estimate to the primorial, which has exactly π(x) prime factors.
The CRT translation follows H. J. van Veen's JacobsthalTo687 development in
30k30/scholia. Here it uses the canonical natural-valued covering residues.
The quadratic premise matches the target in openai/math; it remains an explicit
hypothesis throughout this file. -/

namespace Fleet687.PrimeCount

open Filter Asymptotics

/-- Every integer interval of length m contains an integer coprime to n when
n has at most k distinct prime divisors. -/
def UniformCoprimeWindow (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- The quadratic Jacobsthal estimate, uniform in the number of prime factors. -/
def QuadraticJacobsthal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    ∃ m : ℕ, UniformCoprimeWindow k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2

/-- CRT maps each covered position to a multiple of a factor of the primorial. -/
theorem covered_lt_window {x y m : ℕ} (covered : Green46.IsCoveredByResidues x y)
    (window : ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime (primorial x)) :
    y < m := by
  obtain ⟨residue, cover⟩ := covered
  by_contra! hmy
  have nonzero : ∀ p ∈ Nat.primesLE x, (fun q : ℕ => q) p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have pairwise : Set.Pairwise (Nat.primesLE x : Set ℕ)
      (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun _ hp _ hq hpq =>
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq
  obtain ⟨shift, hshift⟩ :=
    Nat.chineseRemainderOfFinset residue (fun q : ℕ => q) (Nat.primesLE x) nonzero pairwise
  obtain ⟨i, hi, coprime⟩ := window (1 - (shift : ℤ))
  obtain ⟨p, hpx, hp, hit⟩ :=
    cover (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpS := Nat.mem_primesLE.mpr ⟨hpx, hp⟩
  have congruence : shift ≡ i + 1 [MOD p] := (hshift p hpS).trans hit.symm
  have intCongruence : (shift : ℤ) ≡ ((i + 1 : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    Int.natCast_modEq_iff.mpr congruence
  have difference : ((i + 1 : ℕ) : ℤ) - (shift : ℤ) = 1 - (shift : ℤ) + (i : ℤ) := by
    push_cast
    ring
  have divides : (p : ℤ) ∣ 1 - (shift : ℤ) + (i : ℤ) := by
    rw [← difference]
    exact intCongruence.dvd
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes coprime (Int.natCast_dvd.mp divides)
    (hp.dvd_primorial_iff.mpr hpx))

/-- The exact prime factor count of the primorial gives a uniform estimate on Y. -/
theorem prime_count_majorant (hypothesis : QuadraticJacobsthal) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      (Erdos687.Y x : ℝ) < C * (x.primeCounting : ℝ) ^ 2 := by
  obtain ⟨C, hC, bound⟩ := hypothesis
  refine ⟨C, hC, fun x hx => ?_⟩
  have positive : 0 < x.primeCounting := by
    by_contra! h
    have hz : x.primeCounting = 0 := by omega
    have := Nat.primeCounting_eq_zero_iff.mp hz
    omega
  obtain ⟨m, window, hm⟩ := bound x.primeCounting positive
  have cardinality : (primorial x).primeFactors.card = x.primeCounting := by
    rw [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  have hlt := covered_lt_window (Fleet687.Quadratic.attained x)
    (window (primorial x) (primorial_pos x) cardinality.le)
  have cast_lt : (Erdos687.Y x : ℝ) < (m : ℝ) := by exact_mod_cast hlt
  exact cast_lt.trans_le hm

/-- Chebyshev's bound supplies two powers of log in the denominator. -/
theorem eventually_log_square (hypothesis : QuadraticJacobsthal) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      (Erdos687.Y x : ℝ) ≤ C * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
  obtain ⟨C, hC, majorant⟩ := prime_count_majorant hypothesis
  let B : ℝ := Real.log 4 + 1
  have hB : 0 < B := by
    have h4 := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    dsimp [B]
    linarith
  refine ⟨C * B ^ 2, mul_pos hC (sq_pos_of_pos hB), ?_⟩
  have cofinal : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have chebyshev := cofinal.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  filter_upwards [chebyshev, eventually_ge_atTop (2 : ℕ)] with x hpi hx
  have hpi' : (x.primeCounting : ℝ) ≤ B * ((x : ℝ) / Real.log (x : ℝ)) := by
    simpa [B, mul_div_assoc] using hpi
  have squares := mul_self_le_mul_self (Nat.cast_nonneg x.primeCounting : (0 : ℝ) ≤ _) hpi'
  calc
    (Erdos687.Y x : ℝ) ≤ C * (x.primeCounting : ℝ) ^ 2 := (majorant x hx).le
    _ ≤ C * (B * ((x : ℝ) / Real.log (x : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (by simpa only [pow_two] using squares) hC.le
    _ = (C * B ^ 2) * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by ring

/-- The logarithmic saving implies the little-o version of the Erdős upper bound. -/
theorem little_o_of_quadratic (hypothesis : QuadraticJacobsthal) :
    (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ) ^ 2) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨C, hC, majorant⟩ := eventually_log_square hypothesis
  have cofinal : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logCofinal := Real.tendsto_log_atTop.comp cofinal
  filter_upwards [majorant, logCofinal.eventually_ge_atTop (C / ε + 1)] with x hx hlog
  set L := Real.log (x : ℝ)
  change C / ε + 1 ≤ L at hlog
  have hL : 1 ≤ L := by
    have := div_nonneg hC.le hε.le
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlinear : C ≤ L * ε := (div_le_iff₀ hε).mp (by linarith)
  have hsq : L ≤ L ^ 2 := by nlinarith [mul_nonneg hLpos.le (sub_nonneg.mpr hL)]
  have coeff : C ≤ ε * L ^ 2 := by
    calc C ≤ ε * L := by simpa only [mul_comm] using hlinear
         _ ≤ ε * L ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le
  change ‖(Erdos687.Y x : ℝ)‖ ≤ ε * ‖(x : ℝ) ^ 2‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  calc
    (Erdos687.Y x : ℝ) ≤ C * ((x : ℝ) / L) ^ 2 := hx
    _ = (C * (x : ℝ) ^ 2) / L ^ 2 := by rw [div_pow, mul_div_assoc]
    _ ≤ ε * (x : ℝ) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr (by
      calc
        C * (x : ℝ) ^ 2 ≤ (ε * L ^ 2) * (x : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right coeff (sq_nonneg (x : ℝ))
        _ = ε * (x : ℝ) ^ 2 * L ^ 2 := by ring)

/-- The registered residual follows with the same single analytic premise. -/
theorem residual_of_quadratic (hypothesis : QuadraticJacobsthal) : Fleet687.Quadratic.H1 :=
  Fleet687.Quadratic.residual_of_little_o (little_o_of_quadratic hypothesis)

#print axioms covered_lt_window
#print axioms prime_count_majorant
#print axioms eventually_log_square
#print axioms little_o_of_quadratic
#print axioms residual_of_quadratic

end Fleet687.PrimeCount
