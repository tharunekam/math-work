import JointSectorBudget

/-! Exact refinement of the repeated-41 two-sector bound.
In a family below the proposed cutoff, the joint budget forces two
shifted rows. Their total lattice charge must vanish. Inverting
the associated coefficient modulo 3317 then fixes the residue of
the total 41-exponent.
-/

namespace Erdos1052.Prime41JointChargeCongruence

open JointSectorBudget RotationSectorCut

private theorem nonnegative_charge {s : Sector} (ok : Admissible s) (five : s.five = 1) :
    3317 * s.r ≤ 17771 * s.v + 7701 + 3317 * s.B := by
  have h := sectorCharge s ok
  dsimp only [unshifted, exponent, S, L, H, remainder, delta] at h
  rw [five] at h
  omega

private theorem required_residue {v B r : Nat}
    (h : 17771*v + 15402 + 3317*B = 3317*r) :
    ∃ j : Int, (v : Int) = 3317*j + 1570 := by
  refine ⟨2794*((r : Int)-(B : Int))-14969*(v : Int)-12974, ?_⟩
  omega

private theorem two_shifted {s t : Sector} (hs : Admissible s) (ht : Admissible t)
    (fs : s.five = 1) (ft : t.five = 1)
    (joint : exponent s + exponent t ≤ capExponent+3+(s.r+t.r)*S)
    (old : 2063620 ≤ s.v+t.v) : 2064744 ≤ s.v+t.v := by
  apply Nat.le_of_not_gt
  intro small
  have c₁ := nonnegative_charge hs fs
  have c₂ := nonnegative_charge ht ft
  dsimp only [exponent, S, H, L, capExponent] at joint
  rw [fs,ft] at joint
  have upper : 17771*(s.v+t.v) + 15402 + 3317*(s.B+t.B) ≤ 3317*(s.r+t.r) := by
    omega
  have eqn : 17771*(s.v+t.v) + 15402 + 3317*(s.B+t.B) = 3317*(s.r+t.r) := by omega
  obtain ⟨j, hj⟩ := required_residue eqn
  omega

/-- At least two admissible rows under the common ambient cap require
at least 2,064,744 factors of 41 in total. -/
theorem two_sector_minimum {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) (hn : 2 ≤ rows.length) :
    2064744 ≤ sumBy Sector.v rows := by
  apply Nat.le_of_not_gt
  intro short
  have budget := aggregateBudget ok ambient
  have old := JointSectorBudget.two_sector_minimum ok ambient hn
  have joint := jointExponent ok ambient
  dsimp only [S, remainder, delta, capExponent] at budget
  have count : rows.length = 2 := by omega
  have allShifted : sumBy unshifted rows = 0 := by omega
  match rows with
  | [s,t] =>
    have hs := ok s (by simp)
    have ht := ok t (by simp)
    have bs := hs.bit
    have bt := ht.bit
    simp only [sumBy, unshifted, Nat.add_zero] at allShifted
    have fs : s.five = 1 := by omega
    have ft : t.five = 1 := by omega
    simp only [sumBy, List.length_cons, List.length_nil, Nat.add_zero] at old joint short
    have first := two_shifted hs ht fs ft joint old
    omega
  | [] | [_] | _ :: _ :: _ :: _ => simp_all

set_option exponentiation.threshold 11061974 in
private theorem binary_cutoff : 2^11061973 < (41 : Nat)^2064744 := by decide

set_option exponentiation.threshold 11061974 in
/-- The corresponding exponent of two is at least 11,061,978 after
the binary gap and the congruence modulo four are imposed. -/
theorem three_prime_bound {rows : List Sector} {D b a : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows) (hn : 2 ≤ rows.length)
    (disjoint : sumBy Sector.v rows ≤ D) (binary : 41^D < 2^b)
    (gap : b+2 ≤ a) (cong : a%4 = 2) :
    2064744 ≤ D ∧ 11061978 ≤ a := by
  have lower := Nat.le_trans (two_sector_minimum ok ambient hn) disjoint
  have bound := Nat.lt_trans (Nat.lt_of_lt_of_le binary_cutoff
    (Nat.pow_le_pow_right (by decide : 0 < 41) lower)) binary
  have bmin := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 bound
  exact ⟨lower, by omega⟩

#print axioms two_sector_minimum
#print axioms three_prime_bound

end Erdos1052.Prime41JointChargeCongruence
