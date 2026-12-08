import Init

namespace Erdos132.ConcurrentLines
set_option maxHeartbeats 4000000

/-- The noncommensurable or large-difference-set alternative. -/
theorem large_difference_set {b d : Nat} (bound : 3*b ≤ 2*d+4) :
    32*b ≤ 22*d+1132 := by omega

/-- Integer lattice slopes up to denominator ten, holes in the progression,
and the two-to-one incidence of nonintegral radii. -/
theorem short_progression {b d e span integral : Nat}
    (holes : span+1 ≤ b+2*e)
    (slopes : 11*integral ≤ 1111+span)
    (radii : 3*b+2*e ≤ 2*d+2+integral) :
    32*b ≤ 22*d+1132 := by omega

theorem line_cap {b d n : Nat} (slope : 32*b ≤ 22*d+1132) (rare : 2*d ≤ n) :
    32*b ≤ 11*n+1132 := by omega

/-- After removing the richest line and its perpendicular, another line
contains at least n/14 sites in the range used in the incidence argument. -/
theorem rich_partner {b c n : Nat} (hn : 90000 ≤ n) (a : 32*b ≤ 11*n+1132)
    (split : n ≤ 1+2*b+4*c) : n ≤ 14*c := by omega

theorem cutoff {n d p : Nat} (pos : 0<n) (rich : n^2 ≤ 38*p)
    (incidence : 1000*p^2 ≤ 531441*d^3) (rare : 2*d ≤ n) :
    n ≤ 95925 := by
  have h := Nat.pow_le_pow_left rich 2
  rw [Nat.mul_pow] at h
  change (n^2)^2 ≤ 1444*p^2 at h
  have h' := Nat.pow_le_pow_left rare 3
  rw [Nat.mul_pow] at h'
  change 8*d^3 ≤ n^3 at h'
  have fin : 8000*(n^2)^2 ≤ 767400804*n^3 := by omega
  have ident : (n^2)^2 = n*n^3 := by simp [Nat.pow_succ,Nat.mul_assoc]
  have fin' : (8000*n)*n^3 ≤ 767400804*n^3 := by
    simpa only [ident,Nat.mul_assoc] using fin
  have z := Nat.le_of_mul_le_mul_right fin' (Nat.pow_pos pos)
  omega

#print axioms large_difference_set
#print axioms short_progression
#print axioms line_cap
#print axioms rich_partner
#print axioms cutoff
end Erdos132.ConcurrentLines
