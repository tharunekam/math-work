import Init

namespace Erdos132.ThirteenWordOrbit

/-- Packed forward and inverse index lists, with hexadecimal site digits and octal palette digits. -/
structure Certificate where
  sites : Nat
  backSites : Nat
  palette : Nat
  backPalette : Nat
  deriving Repr

def vertex (c : Certificate) (i : Nat) : Nat := (c.sites >>> (4*i)) % 16
def backVertex (c : Certificate) (i : Nat) : Nat := (c.backSites >>> (4*i)) % 16
def label (c : Certificate) (i : Nat) : Nat := (c.palette >>> (3*i)) % 8
def backLabel (c : Certificate) (i : Nat) : Nat := (c.backPalette >>> (3*i)) % 8

/-- Read the undirected edge after putting its endpoints in increasing order. -/
def colour (word i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  (word >>> (3 * (a*(25-a)/2 + (b-a-1)))) % 8

def siteOK (c : Certificate) (i : Nat) : Bool :=
  decide (vertex c i < 13 ∧ backVertex c (vertex c i) = i)

def paletteOK (c : Certificate) (i : Nat) : Bool :=
  decide (backLabel c (label c i) = i)

def edgeOK (word representative : Nat) (c : Certificate) (i j : Nat) : Bool :=
  if i < j then decide (colour word (vertex c i) (vertex c j) =
    label c (colour representative i j)) else true

/-- These checks concern all thirteen sites, all eight colours and all 78 unordered edges. -/
def Checked (word representative : Nat) (c : Certificate) : Prop :=
  (List.range 13).all (siteOK c) = true ∧
  (List.range 8).all (paletteOK c) = true ∧
  (List.range 13).all (fun i => (List.range 13).all (edgeOK word representative c i)) = true

instance (w r : Nat) (c : Certificate) : Decidable (Checked w r c) := by
  unfold Checked
  infer_instance

theorem site_law {w r : Nat} {c : Certificate} (h : Checked w r c)
    {i : Nat} (hi : i < 13) : vertex c i < 13 ∧ backVertex c (vertex c i) = i :=
  of_decide_eq_true (List.all_eq_true.mp h.1 i (List.mem_range.mpr hi))

theorem palette_law {w r : Nat} {c : Certificate} (h : Checked w r c)
    {i : Nat} (hi : i < 8) : backLabel c (label c i) = i :=
  of_decide_eq_true (List.all_eq_true.mp h.2.1 i (List.mem_range.mpr hi))

theorem edge_law {w r : Nat} {c : Certificate} (h : Checked w r c)
    {i j : Nat} (hi : i < 13) (hj : j < 13) (ij : i < j) :
    colour w (vertex c i) (vertex c j) = label c (colour r i j) := by
  have row := List.all_eq_true.mp h.2.2 i (List.mem_range.mpr hi)
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  simpa [edgeOK,ij] using cell

end Erdos132.ThirteenWordOrbit
#print axioms Erdos132.ThirteenWordOrbit.site_law
#print axioms Erdos132.ThirteenWordOrbit.palette_law
#print axioms Erdos132.ThirteenWordOrbit.edge_law
