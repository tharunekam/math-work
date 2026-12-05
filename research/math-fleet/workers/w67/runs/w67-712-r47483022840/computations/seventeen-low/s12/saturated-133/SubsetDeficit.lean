import FleetHelpers.StarDual

namespace FleetHelpers.SubsetDeficit

open FleetHelpers.StarDual

theorem local_budget (pairs coreCodegree deficit observed oneLinkCapacity : Nat)
    (counts : 9 * pairs ≤ coreCodegree + deficit + observed)
    (links : observed ≤ 5 * oneLinkCapacity) :
    9 * pairs - (coreCodegree + 5 * oneLinkCapacity) ≤ deficit := by omega

theorem mandatory (coreCodegree deficit observed : Nat)
    (counts : 9 ≤ coreCodegree + deficit + observed) (links : observed ≤ 5) :
    4 - coreCodegree ≤ deficit := by omega

/-- Pair-disjoint blocks may all charge the mandatory deficit floor plus
    their individual additional requirements. -/
theorem pack {σ β : Type} (blocks : List σ) (pairs : List β)
    (actual floor : β → Nat) (copies : σ → β → Nat) (demand : σ → Nat)
    (compulsory : ∀ e ∈ pairs, floor e ≤ actual e)
    (disjoint : ∀ e ∈ pairs, total (fun S => copies S e) blocks ≤ 1)
    (localBound : ∀ S ∈ blocks, demand S ≤
      total (fun e => (actual e - floor e) * copies S e) pairs) :
    total floor pairs + total demand blocks ≤ total actual pairs := by
  have hp : total demand blocks ≤ total (fun e => actual e - floor e) pairs := by
    simpa using (bound blocks pairs 1 demand copies (fun e => actual e - floor e)
      (fun _ => 1) (by simpa using localBound) disjoint)
  have hs : total floor pairs + total (fun e => actual e - floor e) pairs ≤ total actual pairs := by
    rw [← total_add]
    apply total_mono
    intro e he
    have h := compulsory e he
    omega
  exact Nat.le_trans (Nat.add_le_add_left hp _) hs

end FleetHelpers.SubsetDeficit
#print axioms FleetHelpers.SubsetDeficit.local_budget
#print axioms FleetHelpers.SubsetDeficit.mandatory
#print axioms FleetHelpers.SubsetDeficit.pack
