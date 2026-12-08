prelude
import WitegTerminalWitness
import WitegDonorFilter

namespace WitegCatalogFilter

/-- The reference search already tests these five Fermat identities. -/
theorem passes_of_permitted {w p : Nat} (h : WitegDonorFilter.permitted w p = true) :
    ∀ a ∈ WitegTerminalWitness.bases, WitegDonorFilter.powMod a (p-1) p = 1 := by
  change (_ && _ && [2,3,5,7,11].all (fun a => WitegDonorFilter.powMod a (p-1) p == 1)) = true at h
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  exact fun a ha => beq_iff_eq.mp (all a ha)

#print axioms passes_of_permitted
end WitegCatalogFilter
