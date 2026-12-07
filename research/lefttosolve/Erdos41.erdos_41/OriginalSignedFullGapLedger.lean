module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge
public import SignedFullGapLedger

@[expose] public section
namespace Erdos41.OriginalSignedFullGapLedger
open SignedFullGapSlices SignedFullGapLedger

theorem native_slice (A : Set Nat) (B : NtupleCondition A 3) (anchors : List Nat)
    (old : ∀ a∈anchors,a∈A) (u : Nat) (site : u∈A) :
    hits (fun x => x∈A) anchors (-(u:Int))=anchors.filter (fun a => decide (u<a)) :=
  SignedFullGapSlices.native_slice (UnfoldedMixedShellCharge.unique A B) anchors old u site

theorem nonnative (A : Set Nat) (B : NtupleCondition A 3) (anchors : List Nat)
    (distinct : anchors.Nodup) (old : ∀ a∈anchors,a∈A) (t : Int)
    (apart : ∀ u,u∈A → t≠-(u:Int)) : (hits (fun x => x∈A) anchors t).length≤2 :=
  SignedFullGapSlices.nonnative (UnfoldedMixedShellCharge.unique A B) anchors distinct old t apart

theorem ledger (A : Set Nat) (B : NtupleCondition A 3) (anchors : List Nat)
    (distinct : anchors.Nodup) (old : ∀ a∈anchors,a∈A) (palette : List Int) :
    (palette.map (forced (fun x => x∈A) anchors)).sum≤
      (palette.map (fun t => (hits (fun x => x∈A) anchors t).length)).sum ∧
      (palette.map (fun t => (hits (fun x => x∈A) anchors t).length)).sum≤
        (palette.map (forced (fun x => x∈A) anchors)).sum+2*(free (fun x => x∈A) palette).length :=
  SignedFullGapLedger.ledger (UnfoldedMixedShellCharge.unique A B) anchors distinct old palette

end Erdos41.OriginalSignedFullGapLedger
#print axioms Erdos41.OriginalSignedFullGapLedger.native_slice
#print axioms Erdos41.OriginalSignedFullGapLedger.nonnative
#print axioms Erdos41.OriginalSignedFullGapLedger.ledger
