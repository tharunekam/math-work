import Lean

theorem w35_five_dvd_of_mod25 {n : Nat} (h : n % 25 = 5) : 5 ∣ n := by
  omega

theorem w35_double_le_of_residue {d m : Nat}
    (hmd : d < m) (hr : m % (2*d) = d) : 2*d ≤ m := by
  apply Classical.byContradiction
  intro hn
  have hh : m < 2*d := by omega
  rw [Nat.mod_eq_of_lt hh] at hr
  omega

#print axioms w35_five_dvd_of_mod25
#print axioms w35_double_le_of_residue
