module
prelude
public import PaletteDifferenceEnergy
public import PaletteTableIndex

@[expose] public section
namespace Erdos41.HereditaryPaletteEnergy
open PaletteProductTest PalettePairFaces PaletteGridNorm PaletteTableIndex PaletteCollisionBins

variable {α : Type}

structure Residues (α : Type) extends Palette α where
  residue : α → Fin (a+b+1)
  faithful : ∀x y, residue x=residue y ↔ tag x=tag y

def Residues.digit (r : Residues α) (pair : α×α) : Nat :=
  let x := (r.residue pair.1).val
  let y := (r.residue pair.2).val
  if y≤x then x-y else r.a+r.b+1-(y-x)

theorem digit_lt (r : Residues α) (pair : α×α) : r.digit pair < r.a+r.b+1 := by
  have hx := (r.residue pair.1).isLt
  have hy := (r.residue pair.2).isLt
  dsimp only [Residues.digit]
  split <;> omega

theorem digit_zero (r : Residues α) (pair : α×α) :
    r.digit pair=0 ↔ r.tag pair.1=r.tag pair.2 := by
  rw [←r.faithful]
  have hx := (r.residue pair.1).isLt
  have hy := (r.residue pair.2).isLt
  have same : r.residue pair.1=r.residue pair.2 ↔
      (r.residue pair.1).val=(r.residue pair.2).val := ⟨congrArg Fin.val,Fin.ext⟩
  rw [same]
  dsimp only [Residues.digit]
  split <;> omega

def ps (rs : List (Residues α)) : List (Palette α) := rs.map Residues.toPalette
def axes (rs : List (Residues α)) := (ps rs).map Palette.axis

def bin : List (Residues α) → α×α → Nat
  | [],_ => 0
  | r::rs,p => r.digit p*size (axes rs)+bin rs p

theorem bin_lt (rs : List (Residues α)) (pair : α×α) : bin rs pair<size (axes rs) := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rs ih =>
    have bound := Nat.mul_le_mul_right (size (axes rs)) (Nat.succ_le_of_lt (digit_lt r pair))
    rw [Nat.succ_mul] at bound
    change r.digit pair*size (axes rs)+bin rs pair<(r.a+r.b+1)*size (axes rs)
    omega

theorem correct_table (rs : List (Residues α)) (pair : α×α) :
    (table (axes rs))[bin rs pair]? = some (weight (axes rs) pair) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    let c := r.toPalette.axis
    let cs := axes rs
    have first := axis_pick c (r.digit pair) (digit_lt r pair)
    have hit : (if r.digit pair=0 then c.a+c.b else c.a) =
             c.a+(if c.hit pair then c.b else 0) := by
      rcases Decidable.em (r.tag pair.1=r.tag pair.2) with eq|ne
      · simp [digit_zero,c,Palette.axis,eq]
      · simp [digit_zero,c,Palette.axis,ne]
    rw [hit] at first
    have check := tensor_pick (weights c) (table cs) first ih
    rw [table_length] at check
    exact check

/-- The hereditary tensor sieve on actual differences of cyclic residues.
The input palettes use arbitrary relabellings of their occupied classes.
The mixed-radix energy counts all ordered pair differences in their bins. -/
theorem lower_energy (rs : List (Residues α)) (sites : List α) :
    sites.length^4*factors (axes rs) ≤
      (supports (axes rs))^2*nonzeroBins (axes rs)*
        ((List.range (size (axes rs))).map
          (fun j => (occupancy (bin rs) (allPairs sites) j)^2)).sum := by
  let cs := axes rs
  let g := read (table cs)
  apply PaletteDifferenceEnergy.energy (ps rs) sites (size cs) (bin rs) g
  · intro p _
    exact bin_lt rs p
  · intro p _
    change weight (axes rs) p = ((table (axes rs))[bin rs p]?).getD 0
    rw [correct_table]
    rfl
  · have same := enumerate (table cs)
    rw [table_length] at same
    rw [show (List.range (size cs)).map g=table cs from same]
    exact List.Perm.refl _

end Erdos41.HereditaryPaletteEnergy
#print axioms Erdos41.HereditaryPaletteEnergy.digit_zero
#print axioms Erdos41.HereditaryPaletteEnergy.correct_table
#print axioms Erdos41.HereditaryPaletteEnergy.lower_energy
