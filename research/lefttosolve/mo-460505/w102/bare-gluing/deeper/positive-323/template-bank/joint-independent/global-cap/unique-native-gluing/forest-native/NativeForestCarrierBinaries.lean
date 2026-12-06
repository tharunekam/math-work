import NativeForest733
import NativeForestCarrierGeometry

namespace W102.NativeForest733
open PlaneTranslateCertificate

/-- Assuming the exhaustive original-coordinate carrier rosters at the four specified
signed values, the first sign excludes each of the last three in bare specimen 323. -/
theorem three_incompatible_signed_values {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (O : OriginalLabels D) (short1 : D 1 = 0) (capShort : ShortCap D)
    (B : CarrierCompleteness D) (h112 : D 112 = 1129) :
    D 255 ≠ 1727 ∧ D 349 ≠ 1854 ∧ D 778 ≠ 263 := by
  apply carrier_disjunction_exclusions D short1 capShort B h112
  intro h1052
  exact signed112_1129_and_1052_89_exclude_short733 I D C E cover cap
    O.at3 O.at5 O.at11 O.at15 O.at27 O.at83 O.at120 O.at244 O.at245 O.at251 O.at263 O.at360 O.at361 O.at362 O.at735 O.at736 O.at783 O.at785 O.at807 O.at1217
    h112 h1052

end W102.NativeForest733

#print axioms W102.NativeForest733.three_incompatible_signed_values
