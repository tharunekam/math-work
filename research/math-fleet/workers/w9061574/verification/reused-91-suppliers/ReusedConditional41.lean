import ReusedConditional41Data

namespace Erdos203Work.ReusedConditional41

open PeriodicDiagonal StripeCertificate
open IncompletePencil41 (valid_of_fast23)

/-- All high coordinates and all four low parity branches are covered. -/
theorem cell (u v : ℕ) : Protected A m (2^(9+H*u)*3^(1+H*v)) := by
  let i : Fin 82 := ⟨u%82, Nat.mod_lt _ (by decide)⟩
  let j : Fin 82 := ⟨v%82, Nat.mod_lt _ (by decide)⟩
  let r:=divisors (pick i j)
  obtain ⟨valid,ha,hb⟩ := divisorFacts (pick i j)
  have test : RowCheck r (9+H*i.val) (1+H*j.val) (H*82) :=
    ⟨complete i j,ha,hb⟩
  have got := row_cell (valid_of_fast23 valid) test (u/82) (v/82)
  have lift (a t : ℕ) : a+H*(t%82)+(H*82)*(t/82) = a+H*t := by
    calc
      _ = a+H*(t%82+82*(t/82)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  simpa only [i,j,lift] using got

theorem nonprime (s u v : ℕ) :
    ¬ Nat.Prime (2^(9+H*u)*3^(1+H*v)*(m+A*s)+1) := by
  let C := 2^(9+H*u)*3^(1+H*v)
  change ¬ Nat.Prime (C*(m+A*s)+1)
  obtain ⟨p,hp,hle,hA,hseed⟩ := cell u v
  have hbase : p ∣ C*m+1 := hseed
  have hmore : p ∣ C*(A*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hA s) C
  have hall : p ∣ C*(m+A*s)+1 := by
    rw [Nat.mul_add, add_right_comm (C*m) (C*(A*s)) 1]
    exact dvd_add hbase hmore
  have hc : 0<C := by dsimp [C]; positivity
  have hmle : m+A*s ≤ C*(m+A*s) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (m+A*s) (show 1≤C by omega)
  intro hp'
  rcases (Nat.dvd_prime hp').mp hall with hh | hh <;> omega

end Erdos203Work.ReusedConditional41
