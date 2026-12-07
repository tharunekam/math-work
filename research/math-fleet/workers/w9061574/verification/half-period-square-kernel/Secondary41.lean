import Secondary41Data

namespace Erdos203Work.Secondary41

open PeriodicDiagonal StripeCertificate

theorem fullCell : Cell A m 9 1 H := by
  apply split_cell (n:=82) (by decide)
  intro i j
  have hc := mainFacts i j
  by_cases hd : tag i j < 100
  · rw [if_pos hd] at hc
    exact row_cell (valid_of_fast29 (divisorFacts (mainRow i j))) hc
  · rw [if_neg hd] at hc
    obtain ⟨hu,hv⟩ := hc
    let g := gap i j
    have core : Cell A m (9+H*gapU g) (1+H*gapV g) (H*82) := by
      apply split_cell (n:=6) (by decide)
      intro a b
      exact row_cell (valid_of_fast29 (divisorFacts (auxiliaryRow g a b))) (auxiliaryFacts g a b)
    exact (congrArg₂ (fun x y : ℕ => Cell A m (9+H*x) (1+H*y) (H*82)) hu hv).mpr core

theorem cell (u v : ℕ) : Protected A m (2^(9+H*u)*3^(1+H*v)) := fullCell u v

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

end Erdos203Work.Secondary41
