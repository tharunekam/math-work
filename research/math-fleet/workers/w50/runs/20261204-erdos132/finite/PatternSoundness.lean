import MixedGram

/-! Soundness of distance-colouring obstruction certificates for planar point sets. -/
namespace Erdos132.PatternSoundness
open Erdos132.PlanarGram Erdos132.MixedGram

/-- Only entries above the diagonal in the colour table are read. -/
noncomputable def distanceTable {n k : ℕ} (colour : Fin n → Fin n → Fin k)
    (x : Fin k → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else x (colour (min i j) (max i j))

/-- One hypothesis per unordered edge determines the full symmetric table. -/
theorem realizes_table {n k : ℕ} (p : Fin n → Plane) (colour : Fin n → Fin n → Fin k)
    (x : Fin k → ℝ) (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colour i j))
    (i j : Fin n) : sqDist (p i) (p j) = distanceTable colour x i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [distanceTable, if_neg (ne_of_lt h), min_eq_left h.le, max_eq_right h.le]
      using edge i j h
  · simp [distanceTable, sqDist]
  · calc
      sqDist (p i) (p j) = sqDist (p j) (p i) :=
        congrArg (fun t : ℝ => t^2) (dist_comm (p i) (p j))
      _ = x (colour j i) := edge j i h
      _ = distanceTable colour x i j := by
        simp only [distanceTable, if_neg (ne_of_gt h), min_eq_right h.le, max_eq_left h.le]

/-- Realized colours on edges joining distinct sites are positive squared lengths. -/
theorem colour_ne_zero {n k : ℕ} (p : Fin n → Plane) (hp : Function.Injective p)
    (colour : Fin n → Fin n → Fin k) (x : Fin k → ℝ)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colour i j))
    (hits : ∀ c, ∃ i j, i < j ∧ colour i j = c) (c : Fin k) : x c ≠ 0 := by
  obtain ⟨i, j, hij, hc⟩ := hits c
  have hpos := sqDist_pos (hp.ne (ne_of_lt hij))
  rw [edge i j hij, hc] at hpos
  exact ne_of_gt hpos

/-- Rows and columns are independent triples of sites. -/
structure MinorIndex (ι : Type*) where
  base : ι
  rows : Fin 3 → ι
  cols : Fin 3 → ι

noncomputable def tableMinor {ι : Type*} (d : ι → ι → ℝ) (s : MinorIndex ι) : ℝ :=
  det3 (fun i j => d s.base (s.rows i) + d s.base (s.cols j) - d (s.rows i) (s.cols j))

theorem tableMinor_zero {ι : Type*} (p : ι → Plane) (d : ι → ι → ℝ)
    (h : ∀ i j, sqDist (p i) (p j) = d i j) (s : MinorIndex ι) : tableMinor d s = 0 := by
  simpa only [tableMinor, entry, h] using
    (minor_zero (p s.base) (fun i => p (s.rows i)) (fun j => p (s.cols j)))

/-- Coefficients can be any evaluated polynomials in the squared lengths. -/
noncomputable def minorSum {ι : Type*} (d : ι → ι → ℝ) : List (ℝ × MinorIndex ι) → ℝ
  | [] => 0
  | (w,s) :: ts => w * tableMinor d s + minorSum d ts

theorem minorSum_zero {ι : Type*} (p : ι → Plane) (d : ι → ι → ℝ)
    (h : ∀ i j, sqDist (p i) (p j) = d i j) (terms : List (ℝ × MinorIndex ι)) :
    minorSum d terms = 0 := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨w, s⟩ := t
    simp only [minorSum, tableMinor_zero p d h s, ih, mul_zero, add_zero]

/-- A polynomial identity whose left side is nonzero rules out the whole labelled pattern. -/
theorem excludes_pattern {n k : ℕ} (p : Fin n → Plane) (colour : Fin n → Fin n → Fin k)
    (x : Fin k → ℝ) (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colour i j))
    (terms : List (ℝ × MinorIndex (Fin n))) {lhs : ℝ} (nz : lhs ≠ 0)
    (identity : lhs = minorSum (distanceTable colour x) terms) : False :=
  nz (identity.trans (minorSum_zero p _ (realizes_table p colour x edge) terms))

end Erdos132.PatternSoundness

#print axioms Erdos132.PatternSoundness.realizes_table
#print axioms Erdos132.PatternSoundness.colour_ne_zero
#print axioms Erdos132.PatternSoundness.tableMinor_zero
#print axioms Erdos132.PatternSoundness.minorSum_zero
#print axioms Erdos132.PatternSoundness.excludes_pattern
