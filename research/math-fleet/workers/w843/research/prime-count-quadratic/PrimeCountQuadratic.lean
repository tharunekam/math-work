import QuadraticResidual
import Mathlib.NumberTheory.Chebyshev

/-! Specializing a uniform quadratic Jacobsthal bound to the actual number of
prime factors of the primorial. The hypothesis is the literal signed-origin
quadratic statement of the OpenAI Math Jacobsthal release. This module proves
its consequences for the canonical Erdős 687 covering length. -/

namespace Fleet687.QuadraticTransfer

open Filter Asymptotics

def UniformQuadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ m : ℕ,
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ∧
    (m : ℝ) ≤ C * (k : ℝ) ^ 2

private theorem covered_lt {x y m : ℕ} (covered : Green46.IsCoveredByResidues x y)
    (hit : ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime (primorial x)) :
    y < m := by
  apply lt_of_not_ge
  intro tooLong
  obtain ⟨a, cover⟩ := covered
  have nonzero : ∀ p ∈ Nat.primesLE x, id p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have coprime : Set.Pairwise (Nat.primesLE x : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq different =>
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
        (Nat.prime_of_mem_primesLE hq)).mpr different
  let shift := Nat.chineseRemainderOfFinset a id (Nat.primesLE x) nonzero coprime
  obtain ⟨i, hi, good⟩ := hit (1 - ((shift : ℕ) : ℤ))
  obtain ⟨p, hpx, prime, residue⟩ :=
    cover (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have mem := Nat.mem_primesLE.mpr ⟨hpx, prime⟩
  have same : (shift : ℕ) ≡ i+1 [MOD p] := (shift.2 p mem).trans residue.symm
  have signed : ((shift : ℕ) : ℤ) ≡ ((i+1 : ℕ) : ℤ) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr same
  have difference : ((i+1 : ℕ) : ℤ) - ((shift : ℕ) : ℤ) =
      1 - ((shift : ℕ) : ℤ) + (i : ℤ) := by push_cast; ring
  have divides := signed.dvd
  rw [difference] at divides
  exact prime.one_lt.ne' (Nat.eq_one_of_dvd_coprimes good
    (Int.natCast_dvd.mp divides) (prime.dvd_primorial_iff.mpr hpx))

theorem prime_count_bound (hJ : UniformQuadratic) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      (Erdos687.Y x : ℝ) < C * (x.primeCounting : ℝ)^2 := by
  obtain ⟨C, positive, bound⟩ := hJ
  refine ⟨C, positive, fun x hx => ?_⟩
  have many : 0 < x.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hx, Nat.prime_two⟩⟩
  obtain ⟨m, hits, size⟩ := bound x.primeCounting many
  have factors : (primorial x).primeFactors.card = x.primeCounting := by
    rw [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  have shorter := covered_lt (Fleet687.Quadratic.attained x)
    (hits (primorial x) (primorial_pos x) factors.le)
  exact (show (Erdos687.Y x : ℝ) < (m : ℝ) by exact_mod_cast shorter).trans_le size

theorem logarithmic_gain (hJ : UniformQuadratic) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℕ in atTop,
      (Erdos687.Y x : ℝ) * (Real.log (x : ℝ))^2 ≤ A * (x : ℝ)^2 := by
  obtain ⟨C, hC, bound⟩ := prime_count_bound hJ
  have coefficient : 0 < Real.log 4 + 1 := by
    have pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  refine ⟨C * (Real.log 4 + 1)^2, mul_pos hC (sq_pos_of_pos coefficient), ?_⟩
  have casts : Filter.Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [casts.eventually (Chebyshev.eventually_primeCounting_le
    (by norm_num : (0 : ℝ) < 1)), eventually_ge_atTop (2 : ℕ)] with x estimate hx
  have logpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have piBound : (x.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (x : ℝ) / Real.log (x : ℝ) := by
    simpa only [Nat.floor_natCast] using estimate
  have scaled := (le_div_iff₀ logpos).mp piBound
  have nonnegative : 0 ≤ (x.primeCounting : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) logpos.le
  calc
    (Erdos687.Y x : ℝ) * (Real.log (x : ℝ))^2
        ≤ (C * (x.primeCounting : ℝ)^2) * (Real.log (x : ℝ))^2 :=
      mul_le_mul_of_nonneg_right (bound x hx).le (sq_nonneg _)
    _ = C * ((x.primeCounting : ℝ) * Real.log (x : ℝ))^2 := by ring
    _ ≤ C * ((Real.log 4 + 1) * (x : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonnegative scaled 2) hC.le
    _ = (C * (Real.log 4 + 1)^2) * (x : ℝ)^2 := by ring

theorem subquadratic (hJ : UniformQuadratic) :
    (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ)^2) := by
  obtain ⟨A, hA, gain⟩ := logarithmic_gain hJ
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have casts : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have large := (Real.tendsto_log_atTop.comp casts).eventually_ge_atTop (A/c+1)
  filter_upwards [gain, large] with x bound logLarge
  change A/c+1 ≤ Real.log (x : ℝ) at logLarge
  have nonnegative : 0 ≤ A/c := div_nonneg hA.le hc.le
  have one : 1 ≤ Real.log (x : ℝ) := by linarith
  have first : A ≤ Real.log (x : ℝ) * c :=
    (div_le_iff₀ hc).mp (by linarith)
  have second : Real.log (x : ℝ) ≤ (Real.log (x : ℝ))^2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ Real.log (x : ℝ)) (sub_nonneg.mpr one)]
  have scalar : A ≤ c * (Real.log (x : ℝ))^2 := by
    calc
      A ≤ Real.log (x : ℝ) * c := first
      _ = c * Real.log (x : ℝ) := mul_comm _ _
      _ ≤ c * (Real.log (x : ℝ))^2 := mul_le_mul_of_nonneg_left second hc.le
  have compare : (Erdos687.Y x : ℝ) * (Real.log (x : ℝ))^2 ≤
      (c * (x : ℝ)^2) * (Real.log (x : ℝ))^2 := by
    calc
      _ ≤ A * (x : ℝ)^2 := bound
      _ ≤ (c * (Real.log (x : ℝ))^2) * (x : ℝ)^2 :=
        mul_le_mul_of_nonneg_right scalar (sq_nonneg _)
      _ = _ := by ring
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (Erdos687.Y x)),
    abs_of_nonneg (sq_nonneg (x : ℝ))]
  have pos : 0 < (Real.log (x : ℝ))^2 := sq_pos_of_pos (by linarith)
  exact le_of_not_gt fun bad => (not_lt_of_ge compare) (mul_lt_mul_of_pos_right bad pos)

theorem residual_of_uniform_quadratic (hJ : UniformQuadratic) : Fleet687.Quadratic.H1 :=
  Fleet687.Quadratic.residual_of_little_o (subquadratic hJ)

end Fleet687.QuadraticTransfer

#print axioms Fleet687.QuadraticTransfer.prime_count_bound
#print axioms Fleet687.QuadraticTransfer.logarithmic_gain
#print axioms Fleet687.QuadraticTransfer.subquadratic
#print axioms Fleet687.QuadraticTransfer.residual_of_uniform_quadratic
