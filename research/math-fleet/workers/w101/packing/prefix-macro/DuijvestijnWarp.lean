import SquareDissectionWarp

namespace OblongPacking

open OMA.S_mo_314229
open scoped BigOperators

/-- Pairwise disjoint source squares with full area cover every board cell
exactly once. This allows a small finite certificate using only endpoints. -/
theorem square_cover_of_area (K : Finset ℕ) (S : ℕ) (x y : ℕ → ℕ)
    (bound : ∀ k ∈ K, x k+k ≤ S ∧ y k+k ≤ S)
    (sep : ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      x a+a ≤ x b ∨ x b+b ≤ x a ∨ y a+a ≤ y b ∨ y b+b ≤ y a)
    (area : (∑ k ∈ K, k*k) = S*S) :
    ∀ i < S, ∀ j < S, ∃! k, k ∈ K ∧ x k ≤ i ∧ i < x k+k ∧ y k ≤ j ∧ j < y k+k := by
  let tile (k : ℕ) := (Finset.Ico (x k) (x k+k)).product (Finset.Ico (y k) (y k+k))
  let board := (Finset.range S).product (Finset.range S)
  have mem (k i j : ℕ) :
      (i,j) ∈ tile k ↔ x k ≤ i ∧ i < x k+k ∧ y k ≤ j ∧ j < y k+k := by
    constructor
    · intro cell
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp cell
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hx
      exact ⟨lo,hi,Finset.mem_Ico.mp hy⟩
    · rintro ⟨lx,ux,ly,uy⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨lx,ux⟩,Finset.mem_Ico.mpr ⟨ly,uy⟩⟩
  have disj : (K : Set ℕ).PairwiseDisjoint tile := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h₁ h₂
    obtain ⟨a₁,a₂,a₃,a₄⟩ := (mem a i j).mp h₁
    obtain ⟨b₁,b₂,b₃,b₄⟩ := (mem b i j).mp h₂
    rcases sep a ha b hb ne with h | h | h | h <;> omega
  have incl : K.biUnion tile ⊆ board := by
    rintro ⟨i,j⟩ hi
    obtain ⟨k,hk,hm⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨_,hx,_,hy⟩ := (mem k i j).mp hm
    obtain ⟨bx,by'⟩ := bound k hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have count (k : ℕ) : (tile k).card = k*k := by simp [tile,Finset.card_product]
  have all : K.biUnion tile = board := by
    apply Finset.eq_of_subset_of_card_le incl
    have boardCard : board.card = S*S := by simp [board,Finset.card_product]
    rw [boardCard,Finset.card_biUnion disj]
    simp only [count,area,le_refl]
  intro i hi j hj
  have occupied : (i,j) ∈ K.biUnion tile := by
    rw [all]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩
  obtain ⟨k,hk,owner⟩ := Finset.mem_biUnion.mp occupied
  refine ⟨k,⟨hk,(mem k i j).mp owner⟩,?_⟩
  rintro a ⟨ha,owns⟩
  by_contra ne
  exact Finset.disjoint_left.mp (disj ha hk ne) ((mem a i j).mpr owns) owner

namespace Duijvestijn112

/-- The unique order-21 simple perfect squared square of side 112, from
A. J. W. Duijvestijn's dissection as recorded at
https://squaring.net/sq/ss/spss/o21/spsso21.txt .
The coordinate origin agrees with the archived Bouwkamp-code expansion. -/
def sizes : Finset ℕ := {2,4,6,7,8,9,11,15,16,17,18,19,24,25,27,29,33,35,37,42,50}

def corner : ℕ → ℕ × ℕ
  | 2 => (63,50)
  | 4 => (29,75)
  | 6 => (82,46)
  | 7 => (63,52)
  | 8 => (85,27)
  | 9 => (54,50)
  | 11 => (82,35)
  | 15 => (50,35)
  | 16 => (54,59)
  | 17 => (65,35)
  | 18 => (70,52)
  | 19 => (93,27)
  | 24 => (88,46)
  | 25 => (29,50)
  | 27 => (85,0)
  | 29 => (0,50)
  | 33 => (0,79)
  | 35 => (50,0)
  | 37 => (33,75)
  | 42 => (70,70)
  | 50 => (0,0)
  | _ => (0,0)

def left (k : ℕ) : ℕ := (corner k).1
def bottom (k : ℕ) : ℕ := (corner k).2

def xBit (n : ℕ) : ℕ := if n ∈ ({33,63,85,88} : Finset ℕ) then 1 else 0
def yBit (n : ℕ) : ℕ := if n ∈ ({46,50,52,59,70} : Finset ℕ) then 1 else 0

def labels (t : ℕ) : Finset ℕ := sizes.image (warpLabel t xBit yBit left bottom)

theorem sizes_positive (k : ℕ) (hk : k ∈ sizes) : 0 < k := by
  have all : ∀ a : ↥sizes, 0 < a.val := by decide
  exact all ⟨k,hk⟩

theorem bit_change (k : ℕ) (hk : k ∈ sizes) : OneWarpChange xBit yBit (left k) (bottom k) k := by
  have all : ∀ a : ↥sizes,
      (xBit (left a.val+a.val) = xBit (left a.val) ∧ yBit (bottom a.val+a.val) ≠ yBit (bottom a.val)) ∨
      (xBit (left a.val+a.val) ≠ xBit (left a.val) ∧ yBit (bottom a.val+a.val) = yBit (bottom a.val)) := by
    decide
  exact all ⟨k,hk⟩

theorem square_bounds (k : ℕ) (hk : k ∈ sizes) : left k+k ≤ 112 ∧ bottom k+k ≤ 112 := by
  have all : ∀ a : ↥sizes, left a.val+a.val ≤ 112 ∧ bottom a.val+a.val ≤ 112 := by decide
  exact all ⟨k,hk⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem square_separated (a : ℕ) (ha : a ∈ sizes) (b : ℕ) (hb : b ∈ sizes) (ne : a ≠ b) :
    left a+a ≤ left b ∨ left b+b ≤ left a ∨ bottom a+a ≤ bottom b ∨ bottom b+b ≤ bottom a := by
  have all : ∀ i j : ↥sizes, i.val ≠ j.val →
      left i.val+i.val ≤ left j.val ∨ left j.val+j.val ≤ left i.val ∨
      bottom i.val+i.val ≤ bottom j.val ∨ bottom j.val+j.val ≤ bottom i.val := by decide
  exact all ⟨a,ha⟩ ⟨b,hb⟩ ne

theorem binary_x (a : ℕ) : xBit a ≤ 1 := by unfold xBit; split <;> decide
theorem binary_y (a : ℕ) : yBit a ≤ 1 := by unfold yBit; split <;> decide

/-- For every integer scale at least two, exactly 21 pairwise distinct
positive oblongs tile an integer square. -/
theorem tiles_all_scales (t : ℕ) (scale : 2 ≤ t) :
    Tiles (labels t) ∧ (labels t).card = 21 ∧ ∀ k ∈ labels t, 0 < k := by
  have area : (∑ k ∈ sizes, k*k) = 112*112 := by decide
  have cover := square_cover_of_area sizes 112 left bottom square_bounds square_separated area
  have tiles := binary_perturbation_tiles sizes 112 t (by decide) scale left bottom xBit yBit
    binary_x binary_y (by decide) (by decide) (by decide) sizes_positive bit_change square_bounds cover
  have dims (k : ℕ) (hk : k ∈ sizes) := warp_dimensions t scale xBit yBit left bottom
    binary_x binary_y k (sizes_positive k hk) (bit_change k hk)
  have inj := disjoint_warp_labels sizes t scale (warpLabel t xBit yBit left bottom)
    (fun k hk => (dims k hk).2.2.2)
  refine ⟨tiles,?_,?_⟩
  · change (sizes.image (warpLabel t xBit yBit left bottom)).card = 21
    rw [Finset.card_image_of_injOn inj]
    decide
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    exact (dims k hk).2.2.1

/-- The largest tile is the perturbation of the 50-square in the lower-left
corner. Its horizontal endpoints are unshifted and its top endpoint is raised. -/
theorem largest_label (t : ℕ) (scale : 2 ≤ t) :
    t*50 ∈ labels t ∧ ∀ l ∈ labels t, l ≤ t*50 := by
  have fifty : warpLabel t xBit yBit left bottom 50 = t*50 := by
    change min (t*50 + xBit 50 - (t*0 + xBit 0))
      (t*50 + yBit 50 - (t*0 + yBit 0)) = t*50
    have x50 : xBit 50 = 0 := by decide
    have y50 : yBit 50 = 1 := by decide
    have x0 : xBit 0 = 0 := by decide
    have y0 : yBit 0 = 0 := by decide
    simp [x50,y50,x0,y0]
  constructor
  · exact Finset.mem_image.mpr ⟨50,by decide,fifty⟩
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    have bound : ∀ a : ↥sizes, a.val ≤ 50 := by decide
    have dims := warp_dimensions t scale xBit yBit left bottom binary_x binary_y k
      (sizes_positive k hk) (bit_change k hk)
    exact dims.2.2.2.1.trans (Nat.mul_le_mul_left t (bound ⟨k,hk⟩))

/-- The parameter gives infinitely many distinct label sets: their maxima
are the distinct positive multiples 50*(n+2). -/
theorem scale_labels_injective : Function.Injective (fun n : ℕ => labels (n+2)) := by
  intro n m same
  obtain ⟨nx,nmax⟩ := largest_label (n+2) (by omega)
  obtain ⟨mx,mmax⟩ := largest_label (m+2) (by omega)
  change labels (n+2) = labels (m+2) at same
  have hn := mmax _ (same ▸ nx)
  have hm := nmax _ (same.symm ▸ mx)
  omega

end Duijvestijn112
end OblongPacking
