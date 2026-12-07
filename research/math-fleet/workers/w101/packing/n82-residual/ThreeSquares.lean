import OMAStatements.S_mo_314229

/-! Three explicit squares from disjoint subsets of the first 82 oblongs. The first inventory is from @yuka30240, and the two others are from the W101 square-dissection catalog. The packing proof uses @RGerhardt-Pressmind's area and disjointness argument. -/

namespace Oblongs314229
open OMA.S_mo_314229

/-- Finite footprint of an oblong in the integer lattice. -/
def cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (x k) (x k + wd k (r k)) ×ˢ Finset.Ico (y k) (y k + ht k (r k))

theorem mem_cells {x y : ℕ → ℕ} {r : ℕ → Bool} {i j k : ℕ} :
    (i,j) ∈ cells x y r k ↔ x k ≤ i ∧ i < x k + wd k (r k) ∧ y k ≤ j ∧ j < y k + ht k (r k) := by
  simp [cells, and_assoc]

theorem area_cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) :
    (cells x y r k).card = k * (k + 1) := by
  cases h : r k <;> simp [cells, Finset.card_product, wd, ht, h, Nat.mul_comm]

/-- At fixed total area, pairwise nonoverlap and containment imply exact coverage.
The cost of checking a placement then depends on the number of rectangles,
rather than the number of cells in the square. -/
theorem tiles_of_packing {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (area : ∑ k ∈ A, k * (k+1) = s * s) : Tiles A := by
  have disj : (A : Set ℕ).PairwiseDisjoint (cells x y r) := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h1 h2
    have := (mem_cells.mp h1)
    have := (mem_cells.mp h2)
    rcases sep k hk l hl hne with h | h | h | h <;> omega
  let board := Finset.range s ×ˢ Finset.range s
  have inside : A.biUnion (cells x y r) ⊆ board := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp h
    have := mem_cells.mp hmem
    have := bounds k hk
    simpa [board] using (show i<s ∧ j<s by omega)
  have covers : A.biUnion (cells x y r) = board := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [Finset.card_biUnion disj]
    simp [board, Finset.card_product, area_cells, area]
  refine ⟨s,hs,x,y,r,bounds,?_⟩
  intro i hi j hj
  have m : (i,j) ∈ A.biUnion (cells x y r) := by simpa [covers,board] using And.intro hi hj
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp m
  refine ⟨k,⟨hk,mem_cells.mp hcell⟩,?_⟩
  rintro l ⟨hl,hm⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hl hk hne) (mem_cells.mpr hm) hcell

end Oblongs314229

namespace OblongCertificate
open OMA.S_mo_314229

/-- The group, origin, and orientation of an oblong with a given index. -/
structure Entry (g : ℕ) where
  group : Fin (g+2)
  x : ℕ
  y : ℕ
  upright : Bool

def side {g : ℕ} (t : Fin (g+2) → ℕ) (e : Entry g) : ℕ :=
  2 * (t e.group + 1)

def Bounds {g : ℕ} (N : ℕ) (A : Finset ℕ) (t : Fin (g+2) → ℕ)
    (row : ℕ → Entry g) : Prop :=
  ∀ k : Fin (N+1), (k : ℕ) ∈ A →
    (row k).x + wd k (row k).upright ≤ side t (row k) ∧
    (row k).y + ht k (row k).upright ≤ side t (row k)

def Separated {g : ℕ} (N : ℕ) (A : Finset ℕ) (row : ℕ → Entry g) : Prop :=
  ∀ k l : Fin (N+1), (k : ℕ) ∈ A → (l : ℕ) ∈ A → k ≠ l →
    (row k).group = (row l).group →
    (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y

end OblongCertificate

namespace W101Prefix82
open OblongCertificate OMA.S_mo_314229

namespace Square140

def labels : Finset ℕ := {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 34, 30, true⟩
  | 6 => ⟨0, 67, 96, true⟩
  | 12 => ⟨0, 36, 30, false⟩
  | 14 => ⟨0, 34, 0, false⟩
  | 15 => ⟨0, 34, 14, true⟩
  | 21 => ⟨0, 73, 96, false⟩
  | 22 => ⟨0, 73, 117, true⟩
  | 25 => ⟨0, 67, 70, true⟩
  | 27 => ⟨0, 36, 42, true⟩
  | 28 => ⟨0, 63, 42, false⟩
  | 32 => ⟨0, 35, 70, true⟩
  | 33 => ⟨0, 0, 0, false⟩
  | 34 => ⟨0, 0, 70, false⟩
  | 35 => ⟨0, 0, 104, true⟩
  | 36 => ⟨0, 0, 33, true⟩
  | 37 => ⟨0, 35, 103, false⟩
  | 42 => ⟨0, 49, 0, false⟩
  | 44 => ⟨0, 95, 96, false⟩
  | 47 => ⟨0, 92, 0, false⟩
  | 48 => ⟨0, 92, 47, true⟩
  | _ => ⟨0, 0, 0, true⟩

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 83) (single : ∀ k : Fin 83, (row k).group = 0)
    (hb : Bounds 82 A (fun _ => 69) row)
    (hs : Separated 82 A row) (ha : (∑ k ∈ A, k * (k+1)) = 140 * 140) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 83 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 140) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Square140

namespace Square132

def labels : Finset ℕ := {5, 9, 11, 17, 19, 23, 29, 30, 41, 60, 61, 70}

private def row : ℕ → Entry 0
  | 5 => ⟨0, 42, 18, false⟩
  | 9 => ⟨0, 62, 52, false⟩
  | 11 => ⟨0, 31, 18, true⟩
  | 17 => ⟨0, 31, 0, true⟩
  | 19 => ⟨0, 42, 52, false⟩
  | 23 => ⟨0, 48, 0, false⟩
  | 29 => ⟨0, 42, 23, false⟩
  | 30 => ⟨0, 0, 0, false⟩
  | 41 => ⟨0, 0, 30, false⟩
  | 60 => ⟨0, 72, 0, true⟩
  | 61 => ⟨0, 0, 71, false⟩
  | 70 => ⟨0, 62, 61, true⟩
  | _ => ⟨0, 0, 0, true⟩

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 83) (single : ∀ k : Fin 83, (row k).group = 0)
    (hb : Bounds 82 A (fun _ => 65) row)
    (hs : Separated 82 A row) (ha : (∑ k ∈ A, k * (k+1)) = 132 * 132) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 83 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 132) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Square132

namespace Square150

def labels : Finset ℕ := {1, 3, 13, 16, 20, 24, 39, 40, 43, 66, 68, 82}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 39, 41, true⟩
  | 3 => ⟨0, 55, 64, false⟩
  | 13 => ⟨0, 55, 67, true⟩
  | 16 => ⟨0, 39, 64, true⟩
  | 20 => ⟨0, 39, 43, true⟩
  | 24 => ⟨0, 59, 43, false⟩
  | 39 => ⟨0, 0, 41, true⟩
  | 40 => ⟨0, 0, 0, true⟩
  | 43 => ⟨0, 40, 0, false⟩
  | 66 => ⟨0, 84, 0, true⟩
  | 68 => ⟨0, 0, 81, true⟩
  | 82 => ⟨0, 68, 67, true⟩
  | _ => ⟨0, 0, 0, true⟩

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 83) (single : ∀ k : Fin 83, (row k).group = 0)
    (hb : Bounds 82 A (fun _ => 74) row)
    (hs : Separated 82 A row) (ha : (∑ k ∈ A, k * (k+1)) = 150 * 150) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 83 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 150) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Square150

def remaining : Finset ℕ := {4, 7, 8, 10, 18, 26, 31, 38, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81}

def groups : Finset (Finset ℕ) := {Square140.labels, Square132.labels, Square150.labels, remaining}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem complete (fourth : Tiles remaining) : type_of% @OMA.S_mo_314229.main := by
  refine ⟨82, groups, by decide, ?_, ?_⟩
  · have sub : ∀ A ∈ groups, A ⊆ Finset.Icc 1 82 := by decide
    intro A ha
    refine ⟨sub A ha, ?_⟩
    simp only [groups, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Square140.tiles
    · exact Square132.tiles
    · exact Square150.tiles
    · exact fourth
  · have one : ∀ k ∈ Finset.Icc 1 82, (groups.filter (fun A => k ∈ A)).card = 1 := by decide
    intro k hk
    obtain ⟨A, single⟩ := Finset.card_eq_one.mp (one k hk)
    have rep (C : Finset ℕ) : (C ∈ groups ∧ k ∈ C) ↔ C = A := by
      calc
        (C ∈ groups ∧ k ∈ C) ↔ C ∈ groups.filter (fun D => k ∈ D) := Finset.mem_filter.symm
        _ ↔ C = A := by rw [single, Finset.mem_singleton]
    exact ⟨A, (rep A).2 rfl, fun C hc => (rep C).1 hc⟩

#print axioms Square140.tiles
#print axioms Square132.tiles
#print axioms Square150.tiles
#print axioms complete

end W101Prefix82
