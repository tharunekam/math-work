import LowerEndpointUnion
import LowerBandBellman

set_option maxHeartbeats 1000000

namespace CapDP.LowerEndpoint
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.LowerTransfer

/-- Both endpoint digit encodings are the actual pair of physical memberships. -/
theorem words_agree (s : Seam) (n r : Nat) :
    (word s n r).map Fin.val = LowerBandChart.word s n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [word,LowerBandChart.word,List.map_cons,ih]
    rfl

theorem reads_agree (t : LowerBand.Table) (ds : List D) (n : Nat) :
    read (fromTable t) ds n = LowerBandChart.readDigits t (ds.map Fin.val) n := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    simp only [read,LowerBandChart.readDigits,List.map_cons,edge_fromTable,ih]

theorem values_agree (t : LowerBand.Table) (s : Seam) (n r root : Nat) :
    value (fromTable t) (word s n r) root =
      LowerBandChart.value t (LowerBandChart.word s n r) root := by
  simp only [value,LowerBandChart.value,reads_agree,words_agree]

theorem coreCost_append (F : Family) (rev : Bool) (a b j : Nat) :
    LowerPhysical.coreCost F rev (a+b) j =
      LowerPhysical.coreCost F rev a j + LowerPhysical.coreCost F rev b (j+a) := by
  induction a generalizing j with
  | zero => simp [LowerPhysical.coreCost]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    change (LowerPhysical.holeRows F rev j).card + LowerPhysical.coreCost F rev (a+b) (j+1) =
      ((LowerPhysical.holeRows F rev j).card+LowerPhysical.coreCost F rev a (j+1))+
        LowerPhysical.coreCost F rev b (j+(a+1))
    rw [ih,show j+1+a=j+(a+1) by omega,Nat.add_assoc]

/-- The exact initial two columns carry only inherited cells. This seed
is certified by the same compact accessor as the subsequent band checks. -/
theorem registered_seed {F : Family} (h : IsPacking 33 F) (rev : Bool)
    (t : Access) (root cap : Nat)
    (pass : value t (word ⟨LowerPhysical.pre F rev 0,LowerPhysical.pre F rev 1⟩ 17 0) root=(1,0)) :
    Chart t root cap (word (LowerPhysical.state h rev 0) 17 0) (LowerPhysical.coreCost F rev 0 0) := by
  have init : LowerPhysical.state h rev 0=⟨LowerPhysical.pre F rev 0,LowerPhysical.pre F rev 1⟩ := by
    simp [LowerPhysical.state,LowerPhysical.lag,CapDP.PhysicalProjection.aged,CapDP.GeometryTransfer.emptyGroup]
  rw [init]
  exact chart_seed t root cap _ pass

/-- Stages may be supplied by a closed physical-mask accessor. No packing
object needs to be unfolded by the finite checker. -/
def stagesFrom (w : Nat) (pad : Nat → Nat) : Nat → Nat → List LowerBand.Stage
  | 0,_ => []
  | n+1,r => ⟨if r<15 then CapDP.GeometryTransfer.tilesAt w else [],pad r⟩ ::
      stagesFrom w pad n (r+1)

theorem stageList_from (F : Family) (rev : Bool) (j w n r : Nat) (pad : Nat → Nat)
    (same : ∀ i, pad i=CapDP.BitTransfer.encode (LowerBandChart.padCells F rev j w i)) :
    LowerBandChart.stageList F rev j w n r=stagesFrom w pad n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [LowerBandChart.stageList,LowerBandChart.stageAt,stagesFrom,same,ih]

/-- Lift the checked real-row Bellman inequality to the accumulated chart
invariant. The previous source charge is a lower bound, not an equality.
This lemma applies to every genuine packing and every width-legal band. -/
theorem extend_chart {F : Family} (h : IsPacking 33 F) (rev : Bool) (j w : Nat)
    (within : j+w≤LowerPhysical.width rev) (t : LowerBand.Table) (cap src dst : Nat)
    (prev : Chart (fromTable t) src cap (word (LowerPhysical.state h rev j) 17 0)
      (LowerPhysical.coreCost F rev j 0))
    (pass : LowerBand.Shared.check t w cap (LowerBandChart.stageList F rev j w 17 0)
      [LowerBand.initial src dst]=true) :
    Chart (fromTable t) dst cap (word (LowerPhysical.state h rev (j+w)) 17 0)
      (LowerPhysical.coreCost F rev (j+w) 0) := by
  intro cheap
  have costs := coreCost_append F rev j w 0
  simp only [Nat.zero_add] at costs
  have oldCheap : LowerPhysical.coreCost F rev j 0≤cap := by omega
  obtain ⟨alive,low⟩ := prev oldCheap
  rw [values_agree] at alive low
  have room : (LowerBandChart.value t (LowerBandChart.word (LowerPhysical.state h rev j) 17 0) src).2 +
      LowerPhysical.coreCost F rev w j≤cap := by omega
  obtain ⟨accept,paid⟩ := LowerBandChart.registered_bellman h rev j w within t cap src dst pass alive room
  rw [values_agree]
  exact ⟨accept,by omega⟩

/-- Connect the generic exclusion directly to the unchanged physical packing
and its lower hole ledger. Chart coverage and the finite checker are explicit
hypotheses; this is not an unconditional registered root result. -/
theorem registered_class_exclusion {F : Family} (h : IsPacking 33 F)
    (t : Access) (q : ClassRoots) (cap : Nat)
    (bound : (LowerPhysical.lowerHoles F).card≤cap)
    (firstL : Chart t q.firstL (cap/2) (word (LowerPhysical.endpoint h false) 17 0)
      (LowerPhysical.coreCost F false 16 0))
    (firstR : Chart t q.firstR (cap/2) (word (LowerPhysical.endpoint h true) 17 0)
      (LowerPhysical.coreCost F true 15 0))
    (refL : floor q.firstL (cap/2)+floor q.firstR (cap/2)≤cap →
      Chart t q.refL (leftBudget q cap) (word (LowerPhysical.endpoint h false) 17 0)
        (LowerPhysical.coreCost F false 16 0))
    (refR : floor q.refL (leftBudget q cap)+floor q.firstR (cap/2)≤cap →
      Chart t q.refR (rightBudget q cap) (word (LowerPhysical.endpoint h true) 17 0)
        (LowerPhysical.coreCost F true 15 0))
    (pass : classCheck t q (word (LowerPhysical.base F) 17 0) cap=true) : False := by
  have ledger : joinedCost (Finset.range 17) (LowerPhysical.endpoint h false) (LowerPhysical.endpoint h true)
      (LowerPhysical.coreCost F false 16 0) (LowerPhysical.coreCost F true 15 0)≤cap := by
    rw [joinedCost,LowerPhysical.seam_missing_card h,LowerPhysical.full_lower_ledger]
    exact bound
  exact class_exclusion t q 17 cap (LowerPhysical.base F) (LowerPhysical.endpoint h false)
    (LowerPhysical.endpoint h true) _ _ (LowerPhysical.seam_join h) ledger firstL firstR refL refR pass

end CapDP.LowerEndpoint
