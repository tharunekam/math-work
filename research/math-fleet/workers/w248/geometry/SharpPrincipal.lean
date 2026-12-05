import Init

namespace MO515077.SharpPrincipal

/-- The explicit cyclic norm gap separates every non-optimal spelling as soon
as the modulus reaches 21. All constants have been cleared of denominators. -/
theorem principal_margin (n : Nat) (hn : 21 ≤ n) :
    100 * (n*n) < 101 * (n*n-3) := by
  have hsq : 441 ≤ n*n := Nat.mul_le_mul hn hn
  omega

theorem strict_square_windows (v n : Nat) (hv : 2 ≤ v) (hvn : v < n) :
    v*v < n*n ∧ v*v+4 < n*n := by
  have hle : v+1 ≤ n := hvn
  have hsq : (v+1)*(v+1) ≤ n*n := Nat.mul_le_mul hle hle
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
  omega

/-- The odd norm-minus-one Lucas index cannot give a principal trace at the
borderline radius: the two candidates are positive and smaller than n squared. -/
theorem odd_index_excluded (v n : Nat) (hv : 2 ≤ v) (hvn : v < n) :
    ¬ (n*n ∣ v*v) ∧ ¬ (n*n ∣ v*v+4) := by
  obtain ⟨h₁,h₂⟩ := strict_square_windows v n hv hvn
  have hpos : 0 < v*v := Nat.mul_pos (by omega) (by omega)
  constructor
  · intro h
    have hle := Nat.le_of_dvd hpos h
    omega
  · intro h
    have hle := Nat.le_of_dvd (by omega : 0 < v*v+4) h
    omega

/-- In the remaining (even-index) trace window the candidate modulus is
forced to be the Lucas integer itself. -/
theorem even_index_forced (L n : Nat) (hL : 2 ≤ L) (lower : L ≤ n)
    (hdiv : n*n ∣ L*L) : n = L := by
  have hpos : 0 < L*L := Nat.mul_pos (by omega) (by omega)
  have hle := Nat.le_of_dvd hpos hdiv
  by_cases eq : n = L
  · exact eq
  · have hlt := (strict_square_windows L n hL (by omega)).1
    omega

/-- Integer certificates for the run-length norm gaps. The lower bound
337/250 is raised to the requisite power. The other three rationals are
upper bounds on the respective shear norms. -/
theorem norm_gap_rationals :
    101*1619*250^2 < 100*1000*337^2 ∧
    101*2415*250^3 < 100*1000*337^3 ∧
    101*4237*250^5 < 100*1000*337^5 ∧
    (101:Nat)^2*83*250^16 < 100^2*337^16 := by decide +kernel

/-- Finitely many small-level comparisons used to exclude shorter
hyperbolic congruence words. -/
theorem small_hyperbolic_bound : (List.range 18).all (fun j =>
    decide (27^(j+2) < ((j+3)*(j+3)-3)*20^(j+2))) = true := by
  decide +kernel

end MO515077.SharpPrincipal

#print axioms MO515077.SharpPrincipal.principal_margin
#print axioms MO515077.SharpPrincipal.strict_square_windows
#print axioms MO515077.SharpPrincipal.odd_index_excluded
#print axioms MO515077.SharpPrincipal.even_index_forced
#print axioms MO515077.SharpPrincipal.norm_gap_rationals
#print axioms MO515077.SharpPrincipal.small_hyperbolic_bound
