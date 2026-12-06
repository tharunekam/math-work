import FormalConjectures.ErdosProblems.«687»
import FactorialUniform
import PrimeCountBridge

/-! Transfer from a uniform Jacobsthal interval bound to the primorial cover.
The two input predicates are the exact FormalConjectures definitions. -/

namespace Fleet687.Uniform

open Filter Asymptotics

/-- A covered primorial interval is strictly shorter than every uniform
Jacobsthal bound at the corresponding prime count. -/
theorem cover_lt_uniform {x y m : ℕ} (cover : Green46.IsCoveredByResidues x y)
    (bound : Erdos970.IsJacobsthalBound x.primeCounting m) : y < m := by
  have cardinality : (primorial x).primeFactors.card = x.primeCounting := by
    rw [primeFactors_primorial, Nat.primesLE_card_eq_primeCounting]
  exact Fleet687.PrimeCount.covered_lt_window cover
    (bound (primorial x) (primorial_pos x) cardinality.le)

theorem Y_lt_uniform {x m : ℕ} (bound : Erdos970.IsJacobsthalBound x.primeCounting m) :
    Erdos687.Y x < m := by
  exact cover_lt_uniform (Fleet687.Quadratic.attained x) bound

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
  exact Fleet687.PrimeCount.eventually_log_square uniform

theorem little_o_of_uniform (uniform : UniformQuadratic) :
    (fun x : ℕ => (Erdos687.Y x : ℝ)) =o[atTop] (fun x : ℕ => (x : ℝ)^2) := by
  exact Fleet687.PrimeCount.little_o_of_quadratic uniform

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
