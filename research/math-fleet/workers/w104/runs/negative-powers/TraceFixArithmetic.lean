import Init

namespace MathFleet.W104.TraceFixArithmetic

/-- Number of roots of the binary trace polynomial fixed by half-field Frobenius,
as given by restricting the trace to the common subfield. -/
def orbitFixedCount (m L : Nat) : Nat :=
  let g := Nat.gcd m L
  if (L / g) % 2 = 0 then 2^g else 2^(g-1)

theorem doubled_gcd (m L : Nat) (hm : 0 < m) :
    Nat.gcd (2*m) L = Nat.gcd 2 (L / Nat.gcd m L) * Nat.gcd m L := by
  let g := Nat.gcd m L
  have h1 : m/g*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m L)
  have h2 : L/g*g = L := Nat.div_mul_cancel (Nat.gcd_dvd_right m L)
  have hc : Nat.gcd (m/g) (L/g) = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hm
  calc
    Nat.gcd (2*m) L = Nat.gcd ((2*(m/g))*g) ((L/g)*g) := by rw [Nat.mul_assoc,h1,h2]
    _ = Nat.gcd (2*(m/g)) (L/g) * g := Nat.gcd_mul_right _ _ _
    _ = Nat.gcd 2 (L/g) * g := by rw [Nat.gcd_mul_left_left_of_gcd_eq_one hc]

private theorem power_eq_two (j : Nat) : 2^j = 2 ↔ j = 1 := by
  constructor
  · intro h
    cases j with
    | zero => contradiction
    | succ i =>
      cases i with
      | zero => rfl
      | succ k =>
        rw [Nat.pow_succ,Nat.pow_succ] at h
        omega
  · rintro rfl
    rfl

theorem fixed_two_iff (m L : Nat) (hm : 0 < m) :
    orbitFixedCount m L = 2 ↔ Nat.gcd (2*m) L = 2 := by
  let g := Nat.gcd m L
  have hg : 0 < g := Nat.gcd_pos_of_pos_left L hm
  change (if (L/g)%2 = 0 then 2^g else 2^(g-1)) = 2 ↔ _
  rw [doubled_gcd m L hm]
  change _ ↔ Nat.gcd 2 (L/g) * g = 2
  rw [Nat.gcd_rec 2 (L/g)]
  by_cases he : (L/g)%2 = 0
  · rw [if_pos he, he, Nat.gcd_zero_left, power_eq_two]
    omega
  · have ho : (L/g)%2 = 1 := by omega
    rw [if_neg he, ho, Nat.gcd_one_left, Nat.one_mul, power_eq_two]
    omega

#print axioms doubled_gcd
#print axioms fixed_two_iff

end MathFleet.W104.TraceFixArithmetic
