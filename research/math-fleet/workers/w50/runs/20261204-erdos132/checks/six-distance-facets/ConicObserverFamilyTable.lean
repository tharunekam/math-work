import ConicObserverDecisionTree

namespace Erdos132.ConicForest
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram)

abbrev ChartLookup := Nat → ChartClaim

def address (i j k : Nat) := 36*i+6*j+k

def totalBank (f : ChartLookup) : List Leaf := (List.range 215).flatMap (fun n=>(f n).bank)

def orderSites (F : Family) (T : ChartClaim) : List Nat :=
  [originalSite F 0,originalSite F 1,originalSite F 2]++T.other

def registration (F : Family) (fs : ChartLookup) : Prop :=
  ∀ n : Fin 215,
    let T:=fs n
    T.i=n.val/36 ∧ T.j=n.val/6%6 ∧ T.k=n.val%6 ∧ (orderSites F T).Perm (List.range 7)

instance (F : Family) (fs : ChartLookup) : Decidable (registration F fs) := by
  unfold registration
  infer_instance

def wordKey (labels : Nat → Nat) : Nat := finalKey 0 labels (List.range 7)

end Erdos132.ConicForest
