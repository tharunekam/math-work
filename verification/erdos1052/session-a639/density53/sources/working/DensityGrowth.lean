import Init

namespace BinaryCofactorDensity

/-- Cross-multiplied form of a density starting at most one and decreasing
by at least a quarter-step in its reciprocal at every stage. -/
theorem reciprocal_growth (phi modulus : Nat → Nat)
    (positive : ∀ j, 0 < phi j)
    (initial : phi 0 ≤ modulus 0)
    (step : ∀ j, (4 * modulus j + phi j) * phi (j+1) ≤
      (4 * modulus (j+1)) * phi j) :
    ∀ j, (j+4) * phi j ≤ 4 * modulus j := by
  intro j
  induction j with
  | zero => exact Nat.mul_le_mul_left 4 initial
  | succ j ih =>
    have increment : (j+1+4) * phi j ≤ 4 * modulus j + phi j := by
      rw [show j+1+4 = (j+4)+1 by omega, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right ih _
    have total := Nat.le_trans (Nat.mul_le_mul_right (phi (j+1)) increment) (step j)
    apply Nat.le_of_mul_le_mul_right (c := phi j) _ (positive j)
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using total

/-- Convert the number of permitted entries per complete period into a
counting estimate, including the incomplete last period. -/
theorem count_bound {j phi M X count : Nat} (ratio : (j+4)*phi ≤ 4*M)
    (periods : count ≤ (2*phi)*(X/(8*M)+1)) :
    (j+4)*count ≤ X+(j+4)*(2*phi) := by
  have coefficient : (j+4)*(2*phi) ≤ 8*M := by
    calc
      (j+4)*(2*phi) = 2*((j+4)*phi) := Nat.mul_left_comm _ _ _
      _ ≤ 2*(4*M) := Nat.mul_le_mul_left 2 ratio
      _ = 8*M := (Nat.mul_assoc 2 4 M).symm
  have whole := Nat.le_trans (Nat.mul_le_mul_right (X/(8*M)) coefficient)
    (Nat.mul_div_le X (8*M))
  calc
    (j+4)*count ≤ (j+4)*((2*phi)*(X/(8*M)+1)) := Nat.mul_le_mul_left _ periods
    _ = (j+4)*(2*phi)*(X/(8*M)) + (j+4)*(2*phi) := by
      rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    _ ≤ _ := Nat.add_le_add_right whole _

/-- Integer epsilon criterion for zero density. Every prescribed multiple
of the counting function is eventually bounded by the argument. -/
theorem zero_density_of_bounds (count error : Nat → Nat)
    (bounds : ∀ j X, (j+4)*count X ≤ X+(j+4)*error j) :
    ∀ k : Nat, ∃ threshold : Nat, ∀ X ≥ threshold, k*count X ≤ X := by
  intro k
  refine ⟨(2*k+4)*error (2*k), ?_⟩
  intro X hX
  have twice : 2*(k*count X) ≤ 2*X := by
    calc
      2*(k*count X) = (2*k)*count X := (Nat.mul_assoc ..).symm
      _ ≤ (2*k+4)*count X := Nat.mul_le_mul_right _ (by omega)
      _ ≤ X + (2*k+4)*error (2*k) := bounds (2*k) X
      _ ≤ 2*X := by omega
  exact Nat.le_of_mul_le_mul_left twice (by decide)

/-- The finite reciprocal and periodic-count estimates suffice for a
zero-density conclusion without real limits or a prime distribution theorem. -/
theorem zero_density_of_sieve (count phi modulus : Nat → Nat)
    (positive : ∀ j, 0 < phi j) (initial : phi 0 ≤ modulus 0)
    (step : ∀ j, (4 * modulus j + phi j) * phi (j+1) ≤
      (4 * modulus (j+1)) * phi j)
    (periods : ∀ j X, count X ≤ (2*phi j)*(X/(8*modulus j)+1)) :
    ∀ k : Nat, ∃ threshold : Nat, ∀ X ≥ threshold, k*count X ≤ X := by
  apply zero_density_of_bounds count (fun j => 2*phi j)
  intro j X
  exact count_bound (reciprocal_growth phi modulus positive initial step j) (periods j X)

#print axioms reciprocal_growth
#print axioms count_bound
#print axioms zero_density_of_bounds
#print axioms zero_density_of_sieve

end BinaryCofactorDensity
