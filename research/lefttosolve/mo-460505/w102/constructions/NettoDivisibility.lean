prelude
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.Grind
import Init.Data.Int.OfNat

namespace NettoObstruction

/-- In the cubic Netto case a plane has size p (the prime characteristic).
The plane partition through a triple gives p - 3 ∣ p³ - 3. -/
theorem cubic_partition_forces_seven (p : Nat) (hresidue : p % 12 = 7)
    (hpartition : p - 3 ∣ p ^ 3 - 3) : p = 7 := by
  have hp : 3 ≤ p := by omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hp
  subst p
  have hfactor :
      (3 + u) ^ 3 - 3 = u * (u * u + 9 * u + 27) + 24 := by
    have h : (3 + u) ^ 3 = u * (u * u + 9 * u + 27) + 27 := by grind
    omega
  simp only [Nat.add_sub_cancel_left] at hpartition
  rw [hfactor] at hpartition
  have hsmall : u ∣ 24 := (Nat.dvd_add_right (Nat.dvd_mul_right u _)).mp hpartition
  have hub := Nat.le_of_dvd (by decide : 0 < 24) hsmall
  have hcase : u = 4 ∨ u = 16 := by omega
  rcases hcase with rfl | rfl
  · decide
  · exact ((by decide : ¬ 16 ∣ 24) hsmall).elim

#print axioms cubic_partition_forces_seven

end NettoObstruction
