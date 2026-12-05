module
public import ProjectionUniversal
public import JoinRootSupport
public section
namespace Erdos132.Coverage.ProjectionDirectRange

open Erdos132.Coverage.Catalogue Erdos132.Coverage.JoinCatalogue
open Erdos132.Coverage.ProjectionFinish Erdos132.Coverage.TriangleJoin

abbrev Direct (i : Id) := ∀ t : Triple, Classified (ambient (codes i) t)

abbrev InMask (bits : Nat) := ∀ i : Id, bits.testBit i.val = true → Direct i

theorem singleton (i : Id) (h : Direct i) : InMask (2 ^ i.val) := by
  intro j bit
  have eq : i = j := Fin.ext (of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using bit))
  exact eq ▸ h

theorem union {left right : Nat} (hl : InMask left) (hr : InMask right) :
    InMask (left ||| right) := by
  intro i bit
  rw [Nat.testBit_or, Bool.or_eq_true] at bit
  exact bit.elim (hl i) (hr i)

@[expose] def window (bits low width : Nat) : Bool :=
  (List.range width).all fun k =>
    let n := low + k
    if h : n < 5525 then qualifies ⟨n, h⟩ == bits.testBit n else true

theorem of_window (bits low width : Nat) (done : InMask bits)
    (checked : window bits low width = true) (i : Id) (lower : low ≤ i.val)
    (upper : i.val < low + width) (six : sites i = 6) (live : ReducedExcluded.excluded i = false) :
    Direct i := by
  have hk : i.val - low < width := by omega
  have e := List.all_eq_true.mp checked (i.val - low) (List.mem_range.mpr hk)
  have hi : low + (i.val - low) = i.val := by omega
  have eq : qualifies i = bits.testBit i.val := by simpa [hi, i.isLt] using e
  apply done i
  rw [← eq]
  simp [qualifies, six, live]

end Erdos132.Coverage.ProjectionDirectRange
#print axioms Erdos132.Coverage.ProjectionDirectRange.singleton
#print axioms Erdos132.Coverage.ProjectionDirectRange.union
#print axioms Erdos132.Coverage.ProjectionDirectRange.of_window
