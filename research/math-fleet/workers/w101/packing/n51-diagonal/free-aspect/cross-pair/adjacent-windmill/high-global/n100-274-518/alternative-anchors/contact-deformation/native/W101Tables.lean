module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Tiling squares with oblongs

Source: https://mathoverflow.net/questions/314229

Credit: @max-otc

Claim: there is N such that the first N oblongs (k x (k+1), k = 1..N) can be partitioned into at least 2 sets, each of which tiles a square.
Conventions: the oblong with index k has sides k and k+1. Rotations by 90 degrees are allowed, and the tiles are axis-parallel on the integer grid. A square of positive integer side s is tiled when every cell is covered by exactly one placed oblong and every oblong lies inside the square. Every oblong of the set must be used.
The question asks whether such an N exists, so the statement asserts existence.
-/

namespace OMA.S_mo_314229

/-- Width of oblong k in orientation b (true: k, false: k+1). -/
def wd (k : ℕ) (b : Bool) : ℕ := if b then k else k + 1

/-- Height of oblong k in orientation b. -/
def ht (k : ℕ) (b : Bool) : ℕ := if b then k + 1 else k

/-- The oblongs with indices in S tile a square of some positive integer side. -/
def Tiles (S : Finset ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ S, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s) ∧
    (∀ i < s, ∀ j < s, ∃! k, k ∈ S ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧
        y k ≤ j ∧ j < y k + ht k (r k))


end OMA.S_mo_314229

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
/-! A square of side 2h can be tiled using two disjoint side-h
tilings and the oblongs h-1 and h, provided both are available.
Compile after the registered mo-314229.R1.H1 packing theorem. -/

namespace W101Shelf
open OMA.S_mo_314229

structure Packing (A : Finset ℕ) (w h : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → Bool
  bounds : ∀ k ∈ A, x k + wd k (r k) ≤ w ∧ y k + ht k (r k) ≤ h
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
    y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k
  area : (∑ k ∈ A, k * (k+1)) = w * h


end W101Shelf
namespace W101Side28
open OblongCertificate W101Shelf OMA.S_mo_314229

def packRows (A : Finset ℕ) (n half : ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range (n+1)) (single : ∀ k : Fin (n+1), (row k).group = 0)
    (hb : Bounds n A (fun _ => half) row) (hs : Separated n A row)
    (ha : (∑ k ∈ A, k * (k+1)) = (2*(half+1))*(2*(half+1))) :
    Packing A (2*(half+1)) (2*(half+1)) := by
  have small {k : ℕ} (hk : k ∈ A) : k < n+1 := Finset.mem_range.mp (subset hk)
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_, ha⟩
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)


end W101Side28
#print axioms Oblongs314229.tiles_of_packing
