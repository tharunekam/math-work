import TenFactorSampleValues
import TenFactorData

namespace A154258.TenFactorSmallPrimePilot

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

def choiceForThree (residue : Fin 3) : Nat :=
  if residue.val = 0 then 0 else if residue.val = 1 then 2 else 1

/-- Every residue class modulo three agrees with its original positive profile. -/
theorem three_classes :
    ∀ residue : Fin 3,
      choiceForThree residue ∈ Finset.range 5148 ∧
      labels (choiceForThree residue) = (3 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 3 = residue.val) =
        masks (choiceForThree residue) := by
  decide +kernel

theorem three_class_captured (anchor : Nat) :
    ∃ choice ∈ Finset.range 5148, labels choice = (3 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 3 = values anchor % 3) =
        masks choice := by
  let residue : Fin 3 := ⟨values anchor % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨allowed, label, exact_mask⟩ := three_classes residue
  exact ⟨choiceForThree residue, allowed, label, exact_mask⟩

#print axioms three_classes
#print axioms three_class_captured
end A154258.TenFactorSmallPrimePilot
