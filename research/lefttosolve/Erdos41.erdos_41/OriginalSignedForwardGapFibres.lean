module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedSignedForwardGapFibres

@[expose] public section
namespace Erdos41.OriginalSignedForwardGapFibres
open SignedForwardGapFibres ForwardGapIncidences

theorem native (A : Set Nat) (B : NtupleCondition A 3)
    (r : Incidence) (sites : Sites (fun x => x∈A) r) (u : Nat) (old : u∈A) :
    value r=-(u:Int) ↔ r.anchor=r.high ∧ r.low=u :=
  Erdos41.UnfoldedSignedForwardGapFibres.native A B r sites u old

theorem corrected (A : Set Nat) (B : NtupleCondition A 3)
    (events : List Incidence) (palette : List Int) (distinct : events.Nodup)
    (sites : ∀ r∈events,Sites (fun x => x∈A) r) (land : ∀ r∈events,value r∈palette)
    (isOld : Int → Bool) (recognize : ∀ t∈palette,isOld t=true ↔ ∃ u : Nat,u∈A ∧ t=-(u:Int)) :
    events.length ≤ (events.filter (fun r => decide (r.anchor=r.high))).length+
      2*(palette.filter (fun t => !(isOld t))).length :=
  Erdos41.UnfoldedSignedForwardGapFibres.corrected A B events palette distinct sites land isOld recognize

end Erdos41.OriginalSignedForwardGapFibres
#print axioms Erdos41.OriginalSignedForwardGapFibres.native
#print axioms Erdos41.OriginalSignedForwardGapFibres.corrected
