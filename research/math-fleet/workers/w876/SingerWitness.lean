import FormalConjectures.ErdosProblems.«1191»

/-!
# A finite Sidon witness with 64 marks

The coordinates come from the six affine Singer blocks in `SingerPacking.py`,
for block indices 2 through 7. The proof below checks their sums directly.
The lookup table stores each coordinate under its remainder modulo 386,
and zero in unused slots. Its generator and its correctness need no trust:
the kernel checks the recovered smaller summand for each pair of coordinates.
-/

namespace SidonSingerWitness

def coordinates : List ℕ :=
  [16, 20, 22, 64, 65, 78, 88, 93,
    256, 264, 276, 303, 310, 1024, 1049, 1060,
    1079, 1196, 1218, 1253, 1322, 1353, 1385, 4096,
    4113, 4203, 4378, 4538, 4613, 4954, 4970, 5088,
    5203, 5291, 5603, 5644, 5662, 5821, 5977, 16384,
    16536, 16574, 16876, 17363, 17587, 17959, 18146, 18778,
    19208, 19346, 19839, 20456, 20569, 21036, 21152, 21692,
    21918, 22847, 23268, 23488, 23830, 24015, 24320, 24385]

def marks : Finset ℕ := coordinates.toFinset

private def residueTable : Array ℕ :=
  #[0, 0, 24320, 0, 18146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    16, 0, 0, 0, 20, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 5821,
    0, 0, 0, 0, 0, 0, 1196, 0, 0, 0, 0, 0, 0, 0, 19346, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1218, 0, 0, 0,
    64, 65, 0, 24385, 0, 0, 5088, 0, 0, 22847, 0, 0, 21692, 0, 78, 0,
    0, 0, 0, 24015, 0, 0, 0, 0, 88, 0, 0, 0, 0, 93, 0, 1253,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23268, 0, 0, 20569,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 4378, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 19839, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1322, 0, 0, 0, 0, 0, 0, 0, 16384, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 5203, 0, 5977, 0, 0, 0, 0,
    21036, 0, 0, 1353, 0, 0, 0, 5603, 0, 0, 0, 17959, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 17587, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1385, 0, 0, 0, 0, 0, 0, 0, 0, 4096, 0, 0, 0,
    5644, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18778, 0, 1024, 4113, 0, 0,
    256, 0, 5662, 0, 0, 0, 0, 0, 264, 0, 0, 0, 0, 0, 0, 0,
    0, 5291, 0, 0, 276, 1049, 16876, 0, 0, 0, 0, 0, 23830, 0, 0, 0,
    1060, 0, 0, 0, 4538, 0, 19208, 0, 0, 0, 0, 0, 0, 0, 21918, 303,
    0, 0, 0, 1079, 21152, 0, 310, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 4954, 0, 16536, 0, 0, 0, 23488, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 4970, 0, 0, 0, 0, 4203, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16574, 0, 0, 0, 0, 4613,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17363, 0, 0, 0, 0,
    20456, 0]

/-- Search for the smaller coordinate in a representation of a sum. -/
private def lowerSummand (s : ℕ) : ℕ :=
  (coordinates.find? fun x =>
    decide (x ≤ s / 2) && (residueTable[(s - x) % 386]! == s - x)).getD 0

private def correctRow (a : ℕ) : Bool :=
  coordinates.all fun b => decide (lowerSummand (a + b) = min a b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem certificate : coordinates.all correctRow = true := by
  decide +kernel

private theorem recovers_lower {a b : ℕ} (ha : a ∈ coordinates)
    (hb : b ∈ coordinates) : lowerSummand (a + b) = min a b := by
  have row : correctRow a = true := List.all_eq_true.mp certificate a ha
  exact of_decide_eq_true (List.all_eq_true.mp row b hb)

theorem card_marks : marks.card = 64 := by decide +kernel

theorem isSidon_marks : IsSidon (marks : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  have hmem {x : ℕ} (hx : x ∈ (marks : Set ℕ)) : x ∈ coordinates :=
    List.mem_toFinset.mp hx
  have hmin : min a b = min c d := by
    rw [← recovers_lower (hmem ha) (hmem hb), ← recovers_lower (hmem hc) (hmem hd), hsum]
  rcases le_total a b with h₁ | h₁ <;> rcases le_total c d with h₂ | h₂ <;>
    simp only [min_eq_left, min_eq_right, h₁, h₂] at hmin <;> omega

end SidonSingerWitness
