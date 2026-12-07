import Mathlib

namespace Erdos203Work.PeriodicDiagonal

/-- Thirteen of the fourth-diagonal prime fibers. Both coordinates have period 720. -/
def baseHit (k l : ℕ) : Bool :=
  ((1 * k + 3 * l) % 4 == 3) ||
  ((2 * k + 1 * l) % 6 == 2) ||
  ((1 * k + 26 * l) % 36 == 28) ||
  ((14 * k + 1 * l) % 16 == 7) ||
  ((24 * k + 1 * l) % 30 == 25) ||
  ((1 * k + 4 * l) % 12 == 8) ||
  ((17 * k + 35 * l) % 48 == 40) ||
  ((1 * k + 13 * l) % 18 == 10) ||
  ((4 * k + 3 * l) % 36 == 11) ||
  ((1 * k + 8 * l) % 10 == 3) ||
  ((1 * k + 6 * l) % 60 == 35) ||
  ((1 * k + 56 * l) % 180 == 55) ||
  ((95 * k + 91 * l) % 120 == 44)

/-- Number of covered cells in sixteen consecutive rows of the 720 by 720 torus. -/
def blockCount (b : Fin 45) : ℕ :=
  (List.range 16).foldl (fun acc j =>
    acc + (List.range 720).countP (fun k => baseHit k (16 * b.val + j))) 0

private def expected : Fin 45 → ℕ :=
  ![7060, 7233, 7064, 7146, 7150, 7147, 7093, 7145, 7137, 7086, 7221, 7049, 7133, 7192, 7126, 7078, 7213, 7104, 7108, 7182, 7109, 7101, 7137, 7139, 7112, 7201, 7083, 7101, 7228, 7090, 7090, 7197, 7098, 7130, 7160, 7147, 7069, 7169, 7101, 7132, 7189, 7081, 7121, 7198, 7126]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem blockCount_exact (b : Fin 45) : blockCount b = expected b := by
  fin_cases b <;> decide

theorem base_count_exact : (∑ b : Fin 45, blockCount b) = 320976 := by
  simp_rw [blockCount_exact]
  decide

/-- For each residue pair modulo 720, the independent horizontal phase
modulo 253 covers 33 of 253 residues, even when the base pair is uncovered. -/
theorem lifted_count_exact :
    (∑ b : Fin 45, blockCount b) * 253 +
    (720 ^ 2 - ∑ b : Fin 45, blockCount b) * 33 = 87721920 := by
  rw [base_count_exact]
  decide

theorem lifted_proportion :
    (87721920 : ℚ) / (720 ^ 2 * 253) = 923 / 1380 ∧ (2 : ℚ) / 3 < 923 / 1380 := by
  norm_num

end Erdos203Work.PeriodicDiagonal
