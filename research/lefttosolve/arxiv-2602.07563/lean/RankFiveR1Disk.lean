import RankFiveEquationElimination
import RankFiveDirectDiskJoined

noncomputable section
namespace WastlundRankFiveR1
open WastlundRankFiveBoxRecurrence WastlundRankFiveDirectDisk

/-- Every rectangle of integer dimensions satisfies the enlarged closed-disk
rank-five nonvanishing conclusion whenever its literal R1 array exists. -/
theorem r1_closed (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hz : ‖z‖ ≤ (26/125 : ℝ)*m*n)
    (L : ℕ → ℕ → ℂ) (hzero : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 5 + i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) * L i j =
        ((n-5+i : ℕ) : ℂ) * L (i-1) j +
          if j = 0 then 0 else ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * L i (j-1) +
            ((m-j : ℕ) : ℂ) * ((n-5+i : ℕ) : ℂ) * L (i-1) (j-1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ((n-5+i : ℕ) : ℂ) * L i i =
      z * L i (i-1) + ((n-5+i : ℕ) : ℂ) * L (i-1) (i-1)) : L 5 5 ≠ 0 := by
  have h := spectral_closed (m := (m:ℝ)) (n := (n:ℝ))
    (by exact_mod_cast hm) (by exact_mod_cast hn) z hz
  exact r1_nonzero_of_forward m n hm hn z (by simpa using h) L hzero hoff hdiag

/-- The exact open-disk algebraic assertion in canonical reduction R1. -/
theorem r1_H2 (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hz : ‖z‖ < ((m:ℝ)*n)/5)
    (L : ℕ → ℕ → ℂ) (hzero : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 5 + i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) * L i j =
        ((n-5+i : ℕ) : ℂ) * L (i-1) j +
          if j = 0 then 0 else ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * L i (j-1) +
            ((m-j : ℕ) : ℂ) * ((n-5+i : ℕ) : ℂ) * L (i-1) (j-1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ((n-5+i : ℕ) : ℂ) * L i i =
      z * L i (i-1) + ((n-5+i : ℕ) : ℂ) * L (i-1) (i-1)) : L 5 5 ≠ 0 := by
  apply r1_closed m n hm hn z _ L hzero hoff hdiag
  have hmn : 0 ≤ (m:ℝ)*n := by positivity
  nlinarith

end WastlundRankFiveR1
