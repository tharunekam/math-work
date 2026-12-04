import CornerIncidenceReview
import CatalogRup35Review

/-!
A checked local witness turns an actual saved DIMACS clause into a physical
packing consequence. The witness is untrusted data: its decoded primitive
must be valid and all its literals must occur in the saved clause.
This module proves no finite saved-row scan.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerPrefixRowReview

/-- Two tag bits, eleven bits for each rank. Higher witness-cell bits are
    provenance only and play no role in acceptance. -/
def decodeWitness (w : Nat) : Option CornerIncidenceReview.Primitive :=
  let tag := w % 4
  let a := w / 4 % 2048
  let b := w / 8192 % 2048
  if tag = 0 then
    if h : a < 289 then some (.cover ⟨a,h⟩) else none
  else if tag = 1 then
    if h : a < 1152 ∧ b < 1152 then
      some (.conflict ⟨a,by simpa only [CornerIncidenceReview.catalog_length] using h.1⟩
        ⟨b,by simpa only [CornerIncidenceReview.catalog_length] using h.2⟩)
    else none
  else if tag = 2 then
    if h : a < 1152 ∧ b < 289 then
      some (.tileHole ⟨a,by simpa only [CornerIncidenceReview.catalog_length] using h.1⟩ ⟨b,h.2⟩)
    else none
  else none

def check (w : Nat) (saved : CNF.Clause Nat) : Bool :=
  match decodeWitness w with
  | none => false
  | some q => decide q.valid && q.clause.all (fun lit => saved.contains lit)

/-- The hypotheses describe a legal packing and preservation of its physical
    tile/hole values. They do not assume satisfaction of any saved clause. -/
theorem check_sound {F : Family} (packing : IsPacking 35 F)
    (w : Nat) (saved : CNF.Clause Nat) (good : check w saved = true)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v) :
    saved.eval b = true := by
  cases decoded : decodeWitness w with
  | none =>
    simp [check,decoded] at good
  | some q =>
    have accepted : (decide q.valid &&
        q.clause.all (fun lit => saved.contains lit)) = true := by
      simpa only [check,decoded] using good
    obtain ⟨valid,included⟩ := Bool.and_eq_true_iff.mp accepted
    have physical := q.physical_extension packing (of_decide_eq_true valid) b same
    obtain ⟨lit,member,value⟩ := List.any_eq_true.mp physical
    have contained := List.all_eq_true.mp included lit member
    have savedMember : lit ∈ saved := List.contains_iff_mem.mp contained
    exact List.any_eq_true.mpr ⟨lit,savedMember,value⟩

#print axioms check_sound
end Packing35.CornerPrefixRowReview
