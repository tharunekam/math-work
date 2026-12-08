import SectorGeometry

namespace PentominoRectangularSector
open OMA.S_oeis_a214294
open PentominoSector18.Geometry (OnV mem_official)

def cell (n : Nat) (s : Bool) (x : Nat) := if s then n-1-x else x
def anchor (n : Nat) (s : Bool) (i : Nat) := if s then n-3-i else i
def arm (s : Bool) (a : Nat) := if s then 1-a else a
def owner (cut i : Nat) : Bool := decide (cut ≤ i)
def span (left right : Nat) (s : Bool) := if s then right else left

theorem anchor_bound {n left right i : Nat} (size : n=left+right+2) (hi : i+2<n) :
    anchor n (owner left i) i < span left right (owner left i) := by
  by_cases h : left≤i <;> simp [anchor,owner,span,h] <;> omega

theorem hole_owner {n left right x : Nat} (size : n=left+right+2) (hx : x<n) :
    cell n (owner (left+1) x) x ≤ span left right (owner (left+1) x) := by
  by_cases h : left+1≤x <;> simp [cell,owner,span,h] <;> omega

theorem reflected {n i j a b x y : Nat}
    (hi : i+2<n) (hj : j+2<n) (ha : a≤1) (hb : b≤1)
    (hx : x<n) (hy : y<n) (s t : Bool) :
    (x,y) ∈ vCells i j a b ↔
      (cell n s x,cell n t y) ∈
        vCells (anchor n s i) (anchor n t j) (arm s a) (arm t b) := by
  simp only [mem_official]
  cases s <;> cases t <;> simp [cell,anchor,arm,OnV] <;> omega

/-- Every registered physical placement belongs to one rectangular anchor
sector. Odd side lengths give different near and far widths. The two extra
rows and columns are exactly the shared two-cell seam. -/
theorem placement_sector {n lx rx ly ry : Nat}
    (width : n=lx+rx+2) (height : n=ly+ry+2)
    {T : Finset (Nat × Nat)} (hT : T ∈ placements n) :
    ∃ s t : Bool, ∃ i j a b : Nat,
      i < span lx rx s ∧ j < span ly ry t ∧ a≤1 ∧ b≤1 ∧
      (∀ x y, (x,y) ∈ T →
        cell n s x < span lx rx s+2 ∧ cell n t y < span ly ry t+2) ∧
      ∀ x y, x<n → y<n →
        ((x,y) ∈ T ↔ (cell n s x,cell n t y) ∈ vCells i j a b) := by
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hT
  refine ⟨owner lx i,owner ly j,anchor n (owner lx i) i,anchor n (owner ly j) j,
    arm (owner lx i) a,arm (owner ly j) b,
    anchor_bound width (by omega),anchor_bound height (by omega),?_,?_,?_,?_⟩
  · cases owner lx i <;> simp [arm] <;> omega
  · cases owner ly j <;> simp [arm] <;> omega
  · intro x y pt
    have h := mem_official.mp pt
    unfold OnV at h
    by_cases c : lx≤i <;> by_cases d : ly≤j <;>
      simp [cell,owner,span,c,d] <;> omega
  · intro x y hx hy
    exact reflected (by omega) (by omega) ha hb hx hy (owner lx i) (owner ly j)

end PentominoRectangularSector

#print axioms PentominoRectangularSector.anchor_bound
#print axioms PentominoRectangularSector.hole_owner
#print axioms PentominoRectangularSector.placement_sector
