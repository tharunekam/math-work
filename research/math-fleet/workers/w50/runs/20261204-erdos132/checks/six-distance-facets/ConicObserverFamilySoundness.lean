import ConicObserverFamilyTable
import ConicObserverDecisionSoundness
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Erdos132.ConicForest
open Erdos132.ConicGram (Family originalSite)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (GoodPalette obeys)
open Erdos132.RealRootCover (val)

private theorem final_sum (k : Nat) (labels : Nat → Nat) (s : List Nat) :
    finalKey k labels s=k+(s.map (fun n=>labels n*6^n)).sum := by
  induction s generalizing k with
  | nil => simp [finalKey]
  | cons n ns ih =>
    simp only [finalKey,ih,List.map_cons,List.sum_cons,extend,Nat.add_assoc]

private theorem bound_other (F : Family) (T : ChartClaim)
    (perm : (orderSites F T).Perm (List.range 7)) (n : Nat) (hn : n∈T.other) : n<7 := by
  have h : n∈orderSites F T:=List.mem_append_right _ hn
  exact List.mem_range.mp (perm.mem_iff.mp h)

def CoversBank (F : Family) (C : Diagram) (bank : List Leaf) : Prop :=
  ∀ (t z x y : ℝ) (labels : Nat → Nat), GoodPalette C t →
    (∀ n,n<7 → labels n<6) → obeys F C t z x y labels →
    ∃ b∈bank,b.1=wordKey labels ∧ val t b.2=0

theorem whole_bank (F : Family) (C : Diagram) (G : ChartLookup)
    (cert : ∀ n : Fin 215, chartGrade F C (G n)=true)
    (registered : registration F G) (anchors : ∀ h : Fin 3,originalSite F h<7) :
    CoversBank F C (totalBank G) := by
  intro t z x y labels physical bounded actual
  let i:=labels (originalSite F 0)
  let j:=labels (originalSite F 1)
  let k:=labels (originalSite F 2)
  have i6 : i<6:=bounded _ (anchors 0)
  have j6 : j<6:=bounded _ (anchors 1)
  have k6 : k<6:=bounded _ (anchors 2)
  have excluded : ¬(i=5 ∧ j=5 ∧ k=5):=actual.1
  let n:Fin 215:=⟨address i j k,by unfold address; omega⟩
  let T:=G n
  obtain ⟨ei,ej,ek,perm⟩:=registered n
  have ai : i=T.i := by
    change i=(G n).i
    rw [ei]
    dsimp [n,address]
    omega
  have aj : j=T.j := by
    change j=(G n).j
    rw [ej]
    dsimp [n,address]
    omega
  have ak : k=T.k := by
    change k=(G n).k
    rw [ek]
    dsimp [n,address]
    omega
  obtain ⟨b,member,atKey,root⟩:=chart_sound F C T (cert n) t z x y physical labels bounded actual
    (bound_other F T perm) ai aj ak
  refine ⟨b,List.mem_flatMap.mpr ⟨n.val,List.mem_range.mpr n.isLt,member⟩,?_,root⟩
  rw [atKey,←ai,←aj,←ak]
  have same : finalKey 0 labels (orderSites F T)=wordKey labels := by
    rw [wordKey,final_sum,final_sum]
    exact congrArg (0+·) ((perm.map (fun v=>labels v*6^v)).sum_eq)
  exact same

end Erdos132.ConicForest
#print axioms Erdos132.ConicForest.whole_bank
