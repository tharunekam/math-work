/-! Scanline obstructions for a partial assignment of distinct registered oblongs.
Include the certificate bridge before this file. -/
namespace OblongCertificate
open OMA.S_mo_314229

def crossesRow {g : ℕ} (row : ℕ → Entry g) (k y : ℕ) : Prop :=
  (row k).y ≤ y ∧ y < (row k).y + ht k (row k).upright

def crossesColumn {g : ℕ} (row : ℕ → Entry g) (k x : ℕ) : Prop :=
  (row k).x ≤ x ∧ x < (row k).x + wd k (row k).upright

open scoped Classical in
/-- When a recorded oblong covers the intersection of a row and a column,
the other oblongs crossing these two scanlines form disjoint sets. -/
theorem perpendicular_scan_sets_disjoint {N g x y : ℕ} {A : Finset ℕ}
    (row : ℕ → Entry g) (sep : Separated N A row) (old : Fin (N+1))
    (hold : (old : ℕ) ∈ A) (coverX : crossesColumn row old x) (coverY : crossesRow row old y)
    (remaining : Finset (Fin (N+1))) (excluded : old ∉ remaining)
    (inside : ∀ k ∈ remaining, (k : ℕ) ∈ A)
    (sameBoard : ∀ k ∈ remaining, (row old).group = (row k).group) :
    Disjoint (remaining.filter (fun k : Fin (N+1) => crossesRow row (k : ℕ) y))
      (remaining.filter (fun k : Fin (N+1) => crossesColumn row (k : ℕ) x)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro k hr hc
  obtain ⟨hk, kRow⟩ := Finset.mem_filter.mp hr
  have kCol := (Finset.mem_filter.mp hc).2
  have ne : old ≠ k := by
    rintro rfl
    exact excluded hk
  have dis := sep old k hold (inside k hk) ne (sameBoard k hk)
  obtain ⟨ax, bx⟩ := coverX
  obtain ⟨ay, by'⟩ := coverY
  obtain ⟨kx, lx⟩ := kCol
  obtain ⟨ky, ly⟩ := kRow
  omega

/-- An oblong cannot meet two rows separated by its entire height or more. -/
theorem distant_rows {g k i j : ℕ} (row : ℕ → Entry g)
    (gap : i + ht k (row k).upright ≤ j) (h : crossesRow row k i) :
    ¬ crossesRow row k j := by
  rintro ⟨_, hj⟩
  obtain ⟨hi, _⟩ := h
  omega

#print axioms perpendicular_scan_sets_disjoint
#print axioms distant_rows
end OblongCertificate
