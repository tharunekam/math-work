import Owner36AdaptiveSeed25
import Owner36AdaptiveSeed26
import Owner36AdaptiveSeed27
import Owner36AdaptiveSeed28
import Owner36AdaptiveSeed29
import Owner36AdaptiveSeed30
import Owner36AdaptiveSeed31
import Owner36AdaptiveSeed32
import Owner36AdaptiveSeed33
import Owner36AdaptiveSeed34

/-!
# Width-36 owner seeds 25 through 34

This assembly consumes the original w9061626 adaptive seed certificates,
reconstructed by d20f94. Each imported seed theorem must be independently
compiled and kernel-checked before this assembly is accepted. The target is
the unchanged registered second range; no search premise is assumed.

Assembly session: sess-20261211-2248-l8f5.
-/

namespace A325480Modular.AnchorCertificate

/-- The ten separately certified seeds discharge the exact registered range. -/
theorem ownerSeeds25Through34 : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by
  intro i hi hlo
  have hcases : i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
      i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedAdaptiveSeed25
  · exact checkedAdaptiveSeed26
  · exact checkedAdaptiveSeed27
  · exact checkedAdaptiveSeed28
  · exact checkedAdaptiveSeed29
  · exact checkedAdaptiveSeed30
  · exact checkedAdaptiveSeed31
  · exact checkedAdaptiveSeed32
  · exact checkedAdaptiveSeed33
  · exact checkedAdaptiveSeed34

#check ownerSeeds25Through34
#print axioms ownerSeeds25Through34

end A325480Modular.AnchorCertificate
