import FleetHelpers.ElevenOrbitCore
import FleetHelpers.TenOrbit
import FleetHelpers.SixRegistered

namespace FleetHelpers.ElevenPrior

open FleetHelpers.ElevenDeletion FleetHelpers.ElevenOrbitCore

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem at_eight (id : LinkCases.CaseID) :
    (LinkCases.stage id).vertices = 8 →
    ∃ j ∈ IDs, (ElevenBroadCases.stage j).vertices = 8 ∧ (ElevenBroadCases.stage j).need = 17 ∧
      (ElevenBroadCases.stage j).base = (LinkCases.stage id).base := by
  cases id <;> decide +kernel

private theorem at_nine (id : LinkCases.CaseID) :
    (LinkCases.stage id).vertices = 9 →
    ∃ j ∈ IDs, (ElevenBroadCases.stage j).vertices = 9 ∧ (ElevenBroadCases.stage j).need = 21 ∧
      (ElevenBroadCases.stage j).base = (LinkCases.stage id).base := by
  cases id <;> decide +kernel

private theorem convert {n size need : Nat}
    (find : ∀ id : LinkCases.CaseID, (LinkCases.stage id).vertices = n →
      ∃ j ∈ IDs, (ElevenBroadCases.stage j).vertices = n ∧
        (ElevenBroadCases.stage j).need = need ∧
        (ElevenBroadCases.stage j).base = (LinkCases.stage id).base)
    (cover : Covers (TenOrbit.represented n) size) : Covers (Source n need) size := by
  intro H hu hf hc
  obtain ⟨id,hn,π,hπ⟩ := cover H hu hf hc
  obtain ⟨j,_,hj,hneed,hbase⟩ := find id hn
  refine ⟨j,hj,hneed,π,?_⟩
  rw [hbase]
  exact hπ

private theorem old_step {n links : Nat} (h : links = TenDeletion.requiredLinkSize n) :
    Extends (TenOrbit.represented n) links (TenOrbit.represented (n+1)) := by
  intro H v hu hf prev cnt
  exact TenOrbit.represented_step H v hu hf prev (cnt.trans h)

/-- The pre-existing six-vertex seed and its verified small-order extensions
give exactly the initial classes used in the broader 53/54 deletion chain. -/
theorem initial : Covers (Source 8 17) 36 ∧ Covers (Source 9 21) 54 := by
  have six : Covers (TenOrbit.represented 6) 14 := by
    intro H hu hf hc
    obtain ⟨π,hπ⟩ := SixRegistered.classify_six H hu hf hc
    exact ⟨LinkCases.CaseID.c0,rfl,π,hπ⟩
  have seven : Covers (TenOrbit.represented 7) 23 :=
    transfer six (old_step (links := 9) rfl) SmallOrders.extremal_six.le (by decide) (by decide)
  have eight : Covers (TenOrbit.represented 8) 36 :=
    transfer seven (old_step (links := 13) rfl) SevenHypergraph.extremal_seven_le (by decide) (by decide)
  have nine : Covers (TenOrbit.represented 9) 54 :=
    transfer eight (old_step (links := 18) rfl) SmallOrders.extremal_eight.le (by decide) (by decide)
  exact ⟨convert at_eight eight,convert at_nine nine⟩

end FleetHelpers.ElevenPrior
