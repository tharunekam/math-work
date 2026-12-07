module
prelude
public import UnfoldedMixedShellCharge
public import SignedForwardGapFibres

@[expose] public section
namespace Erdos41.UnfoldedSignedForwardGapFibres
open SignedForwardGapFibres ForwardGapIncidences

theorem native (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (r : Incidence) (sites : Sites (fun x => x∈A) r) (u : Nat) (old : u∈A) :
    value r=-(u:Int) ↔ r.anchor=r.high ∧ r.low=u :=
  SignedForwardGapFibres.native (UnfoldedMixedShellCharge.unique A B) r sites u old

theorem corrected (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (events : List Incidence) (palette : List Int) (distinct : events.Nodup)
    (sites : ∀ r∈events,Sites (fun x => x∈A) r) (land : ∀ r∈events,value r∈palette)
    (isOld : Int → Bool) (recognize : ∀ t∈palette,isOld t=true ↔ ∃ u : Nat,u∈A ∧ t=-(u:Int)) :
    events.length ≤ (events.filter (fun r => decide (r.anchor=r.high))).length+
      2*(palette.filter (fun t => !(isOld t))).length :=
  SignedForwardGapFibres.corrected (UnfoldedMixedShellCharge.unique A B) events palette
    distinct sites land isOld recognize

end Erdos41.UnfoldedSignedForwardGapFibres
#print axioms Erdos41.UnfoldedSignedForwardGapFibres.native
#print axioms Erdos41.UnfoldedSignedForwardGapFibres.corrected
