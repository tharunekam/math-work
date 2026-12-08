module
prelude
public import CappedAxisWords

@[expose] public section
namespace Erdos132.CappedAxisWords
open Erdos132.CappedSparseRows (Shape)

/-- Sixty-four eleven-bit hints per natural number. Extracting one hint uses one
right shift and a mask. Every resulting integer is interpreted by checkHint. -/
def packedHint (data : Array Nat) (i : Nat) : Nat :=
  (((data[i / 64]?).getD 0) >>> (11 * (i % 64))) % 2048

def page (c : Shape) (start count : Nat) (data : Array Nat) : Bool :=
  (List.range count).all fun i => checkHint c (start+i) (packedHint data i)

theorem page_word {c : Shape} {start count w : Nat} (data : Array Nat)
    (checked : page c start count data = true) (lo : start ≤ w) (hi : w < start + count) :
    ∃ h, checkHint c w h = true := by
  refine ⟨packedHint data (w-start),?_⟩
  have step := List.all_eq_true.mp checked (w-start) (List.mem_range.mpr (by omega))
  simpa only [show start+(w-start)=w by omega] using step

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.page_word
