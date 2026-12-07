import Primary1660SignedObstruction

namespace PlaneTranslateCertificate

/-- A first signed join gives 733 in fragment 1. Its short direction then forces the exterior point 1466. -/
theorem specimen323_fragment1_short733 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (h0 : I.member P 0) (h123 : I.member P 123) (h1698 : I.member P 1698)
    (outside : ¬ I.member P 1466) (short : D 733 = 0) : D 963 ≠ 7 := by
  intro signed
  have member733 := member_of_signed_pair I D C P 123 1698 733 963 7
    (by decide) h123 h1698 (by decide) signed (by decide)
  exact outside (member_of_signed_pair I D C P 0 733 1466 733 0
    (by decide) h0 member733 (by decide) short (by decide))

/-- The two short joins through fragment 7 would place 165 in that plane. -/
theorem specimen323_fragment7_short755 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (h4 : I.member P 4) (h747 : I.member P 747) (h829 : I.member P 829)
    (outside : ¬ I.member P 165) (short : D 755 = 0) : D 916 ≠ 0 := by
  intro other
  have member1475 := member_of_signed_pair I D C P 4 747 1475 755 0
    (by decide) h4 h747 (by decide) short (by decide)
  exact outside (member_of_signed_pair I D C P 829 1475 165 916 0
    (by decide) h829 member1475 (by decide) other (by decide))

/-- The same short direction forces a different incompatibility in fragment 79. -/
theorem specimen323_fragment79_short755 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (h147 : I.member P 147) (h515 : I.member P 515) (h1618 : I.member P 1618)
    (outside : ¬ I.member P 1865) (short : D 755 = 0) : D 1080 ≠ 0 := by
  intro other
  have member866 := member_of_signed_pair I D C P 147 1618 866 755 0
    (by decide) h147 h1618 (by decide) short (by decide)
  exact outside (member_of_signed_pair I D C P 515 866 1865 1080 0
    (by decide) h515 member866 (by decide) other (by decide))

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.specimen323_fragment1_short733
#print axioms PlaneTranslateCertificate.specimen323_fragment7_short755
#print axioms PlaneTranslateCertificate.specimen323_fragment79_short755
