/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrefixGraft
namespace W19MaskGeometryBridge
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder W19GapSchedule
  W19OwnerTraversal W19AlignedPhysicalTrees W19TreeScheduleCertificate W19PhysicalRounds W19ExactChoices W19ExactWord
/-- A geometry certificate directly rules out an actual fixed-record root win. -/
theorem triangle (g : Family) {X Y : List ℕ} (cert : W19PrefixGraft.Certified X Y)
    (hl : g.leftRecord=architectRecord (true,X))
    (hr : g.rightRecord=architectRecord (true,Y))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,aa,ab,ba,bb,ca,cb,o⟩ := cert
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19MaskGeometryBridge
