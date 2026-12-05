module
public import CoverageCatalogue
public section

namespace Erdos132.Coverage.NineLookup

open Erdos132.Coverage.Catalogue

@[expose] def modelCode (m : Fin 4) : Nat :=
  if m = 0 then 3147022743509375416464
  else if m = 1 then 696431585994286357392
  else if m = 2 then 2268414264231282321924
  else 4718767191127854824292

@[expose] def which (i : Id) : Fin 4 := ⟨(i.val - 5521) % 4, Nat.mod_lt _ (by decide)⟩

@[expose] def page (k : Nat) : Bool :=
  (List.range 64).all fun j =>
    let n := k*64+j
    if h : n < 5525 then
      let i : Id := ⟨n,h⟩
      decide (sites i = 9 → codes i = modelCode (which i))
    else true

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem checked : (List.range 87).all page = true := by decide

/-- All entries of size nine encode one of the four named models. -/
theorem code_of (i : Id) (size : sites i = 9) : codes i = modelCode (which i) := by
  have hr : i.val/64 < 87 := by have := i.isLt; omega
  have hc : i.val%64 < 64 := Nat.mod_lt _ (by decide)
  have row := List.all_eq_true.mp checked (i.val/64) (List.mem_range.mpr hr)
  have cell := List.all_eq_true.mp row (i.val%64) (List.mem_range.mpr hc)
  have hi : i.val/64*64+i.val%64 = i.val := by omega
  have good : decide (sites i = 9 → codes i = modelCode (which i)) = true := by
    simpa only [hi, dif_pos i.isLt] using cell
  exact of_decide_eq_true good size

end Erdos132.Coverage.NineLookup

#print axioms Erdos132.Coverage.NineLookup.code_of
