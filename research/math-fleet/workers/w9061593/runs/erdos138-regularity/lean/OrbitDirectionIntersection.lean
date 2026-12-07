import Init

namespace E138Regularity.Higher

/-- When L² ≤ p, two length-L orbit segments of directions 1 and L can
intersect only at their origin. Thus individual long cyclic orbit tests
do not themselves furnish a nontrivial shared progression of points. -/
theorem different_orbits_can_meet_only_at_zero {p L i j : Nat} (hL : 2 ≤ L)
    (room : L^2 ≤ p) (hi : i < L) (hj : j < L)
    (meet : i % p = (j*L) % p) : i=0 ∧ j=0 := by
  have lp : L ≤ p := (Nat.le_trans (Nat.le_mul_of_pos_left L (by omega))
    (show L*L ≤ p by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using room))
  have jcap : j*L < p := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj (by omega))
    (show L*L ≤ p by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using room)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi lp), Nat.mod_eq_of_lt jcap] at meet
  by_cases zero : j=0
  · exact ⟨by simpa [zero] using meet,zero⟩
  · have lower := Nat.mul_le_mul_right L (show 1 ≤ j by omega)
    rw [Nat.one_mul] at lower
    omega

/-- The same obstruction persists for the polynomially long scale
L ≤ p^(1/r) with any integer r ≥ 2. -/
theorem no_common_progression_at_power_scales {r L p i j : Nat} (hr : 2 ≤ r) (hL : 2 ≤ L)
    (room : L^r ≤ p) (hi : i < L) (hj : j < L) (meet : i%p=(j*L)%p) :
    i=0 ∧ j=0 :=
  different_orbits_can_meet_only_at_zero hL
    (Nat.le_trans (Nat.pow_le_pow_right (show 0 < L by omega) hr) room) hi hj meet

end E138Regularity.Higher
