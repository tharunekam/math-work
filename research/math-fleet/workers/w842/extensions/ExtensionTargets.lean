import MonoThreeFourFinite
import AffineThreeFiveSixFinite

namespace EricksonFamily

/-- Targets beyond the four- and six-vertex XOR family, from monochromatic
blocks or direction colorings in the affine plane of order three. -/
def extensionTargets : List Nat := [8,14,22,23,35,38,46,51,59,84,103,106,113,146,188,189,224,251,252,299,434]

theorem avoid_extension_targets {c m : Nat} (member : m ∈ extensionTargets) (larger : m < c) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have covered : extensionTargets.all (fun t =>
      decide (t ∈ MonoThreeFour.targets ∨ t ∈ AffineThreeFiveSix.targets)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp covered m member) with first | second
  · exact EricksonMonoFinite.all_greater first larger
  · exact EricksonAffineFinite.all_greater second larger

#print axioms avoid_extension_targets
end EricksonFamily
