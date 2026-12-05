module
public import JoinCatalogueCore
public section
namespace Erdos132.Coverage.JoinCatalogue
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.ProfileMask

@[expose] def qualifies (i : Id) : Bool := (sites i == 6) && !(excluded i)

@[expose] def rootMask (ds : List Data) : Nat :=
  unionMask (fun d : Data => 2^d.root.val) ds

theorem entry_of_bit (ds : List Data) (i : Id) (h : (rootMask ds).testBit i.val = true) :
    ∃ d ∈ ds, d.root = i := by
  obtain ⟨d,hm,hb⟩ := hit_of_union (fun d : Data => 2^d.root.val) ds i.val h
  refine ⟨d,hm,Fin.ext ?_⟩
  exact of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hb)

@[expose] def rootBlock (bits k : Nat) : Bool :=
  (List.range 64).all fun j =>
    let p := k*64+j
    if h : p<5525 then qualifies ⟨p,h⟩ == bits.testBit p else true

theorem root_bits_sound (bits : Nat) (h : (List.range 87).all (rootBlock bits) = true)
    (i : Id) : qualifies i = bits.testBit i.val := by
  have hr : i.val/64 < 87 := by have := i.isLt; omega
  have hc : i.val%64 < 64 := Nat.mod_lt _ (by decide)
  have hb := List.all_eq_true.mp h (i.val/64) (List.mem_range.mpr hr)
  have he := List.all_eq_true.mp hb (i.val%64) (List.mem_range.mpr hc)
  have hi : i.val/64*64+i.val%64 = i.val := by omega
  simpa [hi,i.isLt] using he

theorem entry_of_qualifies (ds : List Data) (bits : Nat) (hm : rootMask ds = bits)
    (valid : (List.range 87).all (rootBlock bits) = true) (i : Id) (h : qualifies i = true) :
    ∃ d ∈ ds, d.root = i := by
  apply entry_of_bit
  rw [hm,←root_bits_sound bits valid i]
  exact h

end Erdos132.Coverage.JoinCatalogue
#print axioms Erdos132.Coverage.JoinCatalogue.entry_of_qualifies
