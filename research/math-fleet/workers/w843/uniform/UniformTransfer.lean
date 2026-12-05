import FormalConjectures.ErdosProblems.«687»
import FactorialUniform
import Mathlib.NumberTheory.Chebyshev

/-! Transfer from a uniform Jacobsthal interval bound to the primorial cover.
The two input predicates are the exact FormalConjectures definitions. -/

namespace Fleet687.Uniform

open Filter Asymptotics

/-- A covered primorial interval is strictly shorter than every uniform
Jacobsthal bound at the corresponding prime count. -/
theorem cover_lt_uniform {x y m : ℕ} (cover : Green46.IsCoveredByResidues x y)
    (bound : Erdos970.IsJacobsthalBound x.primeCounting m) : y < m := by
  classical
  obtain ⟨a, covers⟩ := cover
  let S := (Finset.range (x+1)).filter Nat.Prime
  have nonzero : ∀ p ∈ S, (fun q : ℕ => q) p ≠ 0 :=
    fun p hp => (Finset.mem_filter.mp hp).2.ne_zero
  have pairwise : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun p hp q hq neq => (Nat.coprime_primes (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2).mpr neq
  let t := Nat.chineseRemainderOfFinset a (fun p => p) S nonzero pairwise
  have ht : (t : ℕ) < primorial x := Nat.chineseRemainderOfFinset_lt_prod _ _ nonzero pairwise
  have number : (primorial x).primeFactors.card ≤ x.primeCounting := by
    rw [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  by_contra! short
  let A := primorial x - (t : ℕ) + 1
  obtain ⟨i, im, unit⟩ := bound (primorial x) (primorial_pos x) number (A : ℤ)
  change (A+i).Coprime (primorial x) at unit
  obtain ⟨p, px, hp, eq⟩ := covers (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have pS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have same : i+1 ≡ (t : ℕ) [MOD p] := eq.trans (t.2 p pS).symm
  have moved := same.add_left (primorial x - (t : ℕ))
  rw [Nat.sub_add_cancel ht.le] at moved
  have dvdP := hp.dvd_primorial_iff.mpr px
  have zero := moved.trans (Nat.modEq_zero_iff_dvd.mpr dvdP)
  have dv : p ∣ A+i := by
    dsimp [A]
    simpa only [Nat.add_assoc, Nat.add_comm 1 i] using Nat.modEq_zero_iff_dvd.mp zero
  have common := Nat.dvd_gcd dv dvdP
  rw [unit.gcd_eq_one] at common
  exact hp.not_dvd_one common

theorem Y_lt_uniform {x m : ℕ} (bound : Erdos970.IsJacobsthalBound x.primeCounting m) :
    Erdos687.Y x < m := by
  apply cover_lt_uniform _ bound
  let A := {k : ℕ | Green46.IsCoveredByResidues x k}
  change sSup A ∈ A
  apply Nat.sSup_mem
  · exact ⟨0, fun _ => 0, by simp⟩
  · exact ⟨primorial x, fun _ hk => (Erdos687.lt_primorial_of_isCoveredByResidues hk).le⟩

/-- The uniform quadratic input includes an actual admissible interval bound.
This avoids making any nonemptiness assumption about an infimum implicitly. -/
def UniformQuadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ m : ℕ,
    Erdos970.IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ)^2

/-- An explicit useful saving follows already from a quadratic bound in
the number of distinct prime factors. -/
theorem log_square_saving (uniform : UniformQuadratic) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      (Erdos687.Y x : ℝ) ≤ D * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
  obtain ⟨C, pos, uniform⟩ := uniform
  let K := Real.log 4 + 1
  have kpos : 0 < K := by dsimp [K]; positivity
  refine ⟨C*K^2, mul_pos pos (sq_pos_of_pos kpos), ?_⟩
  have cast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have counts := cast.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [counts, eventually_ge_atTop (2 : ℕ)] with x estimate hx
  have positive : 0 < x.primeCounting := Nat.pos_of_ne_zero (by
    intro zero
    have := Nat.primeCounting_eq_zero_iff.mp zero
    omega)
  obtain ⟨m, bound, size⟩ := uniform x.primeCounting positive
  have prior : (Erdos687.Y x : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Y_lt_uniform bound).le
  have pi : (x.primeCounting : ℝ) ≤ K*((x : ℝ)/Real.log (x : ℝ)) := by
    simpa only [Nat.floor_natCast, K, mul_div_assoc] using estimate
  have sq : (x.primeCounting : ℝ)^2 ≤ (K*((x : ℝ)/Real.log (x : ℝ)))^2 := by
    gcongr
  calc
    (Erdos687.Y x : ℝ) ≤ C*(x.primeCounting : ℝ)^2 := prior.trans size
    _ ≤ C*(K*((x : ℝ)/Real.log (x : ℝ)))^2 := mul_le_mul_of_nonneg_left sq pos.le
    _ = (C*K^2)*((x : ℝ)/Real.log (x : ℝ))^2 := by ring

theorem little_o_of_uniform (uniform : UniformQuadratic) :
    (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ)^2) := by
  obtain ⟨D, hD, bound⟩ := log_square_saving uniform
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have cast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logs := (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop (max 1 (D/c))
  filter_upwards [bound, logs] with x b l
  change max 1 (D/c) ≤ Real.log (x : ℝ) at l
  have one : 1 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans l
  have dc : D ≤ Real.log (x : ℝ)*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans l)
  have lp : 0 < Real.log (x : ℝ) := by linarith
  have sq : Real.log (x : ℝ) ≤ (Real.log (x : ℝ))^2 := by
    nlinarith [mul_nonneg lp.le (sub_nonneg.mpr one)]
  have coeff : D ≤ c*(Real.log (x : ℝ))^2 := by
    nlinarith [mul_le_mul_of_nonneg_left sq hc.le]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _)]
  calc
    (Erdos687.Y x : ℝ) ≤ D*((x : ℝ)/Real.log (x : ℝ))^2 := b
    _ = (D*(x : ℝ)^2)/(Real.log (x : ℝ))^2 := by rw [div_pow, mul_div_assoc]
    _ ≤ c*(x : ℝ)^2 := (div_le_iff₀ (sq_pos_of_pos lp)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right coeff (sq_nonneg (x : ℝ))])

/-- The defining infimum is attained by the preceding factorial argument. -/
theorem Y_lt_jacobsthalFunction (x : ℕ) :
    Erdos687.Y x < Erdos970.jacobsthalFunction x.primeCounting :=
  Y_lt_uniform (least_is_admissible _)

/-- The public 970 and 687 statements appear only as types. The argument
uses no proof term from either FormalConjectures declaration. -/
theorem part_ii_of_970 (bound : type_of% @Erdos970.erdos_970) :
    type_of% @Erdos687.erdos_687.parts.ii := by
  obtain ⟨C,pos,estimate⟩ := bound
  apply little_o_of_uniform
  exact ⟨C,pos, fun k hk =>
    ⟨Erdos970.jacobsthalFunction k, least_is_admissible k, estimate k hk⟩⟩

#print axioms Y_lt_jacobsthalFunction
#print axioms part_ii_of_970
#print axioms cover_lt_uniform
#print axioms Y_lt_uniform
#print axioms log_square_saving
#print axioms little_o_of_uniform

end Fleet687.Uniform
