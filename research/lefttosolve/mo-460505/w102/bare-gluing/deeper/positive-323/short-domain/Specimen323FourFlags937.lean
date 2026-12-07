import Primary1660SignedObstruction

namespace PlaneTranslateCertificate

/-- The four incidences of fragment 937 turn two signed families into a contradiction.
    The sum on direction 1456 is one of the original values of specimen 323. -/
theorem specimen323_four_flags_937 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (h0 : I.member P 0) (h112 : I.member P 112) (h275 : I.member P 275)
    (h267 : ¬ I.member P 267) (original : D 1456 = 650)
    (sum112 : D 112 = 778) : D 482 ≠ 2032 := by
  intro sum482
  have inside909 := member_of_signed_pair I D C P 0 112 909 112 778
    (by decide) h0 h112 (by decide) sum112 (by decide)
  have inside1770 := member_of_signed_pair I D C P 275 909 1770 1456 650
    (by decide) h275 inside909 (by decide) original (by decide)
  obtain ⟨z, col, hz⟩ := C.through (112 : Fin 2187) 267 (by decide)
  change z.val = thirdLabel (D (pairAxis 112 267)) 112 267 at hz
  have ax : pairAxis 112 267 = 482 := by decide
  rw [ax, sum482] at hz
  have label : thirdLabel 2032 112 267 = (1770 : Fin 2187).val := by decide
  have eq : z = (1770 : Fin 2187) := Fin.ext (hz.trans label)
  subst z
  have arm := (E.sums 112 267 1770 col).2.2
  change D (pairAxis 1770 112) = tripleSum 112 267 1770 at arm
  have axis1375 : pairAxis 1770 112 = 1375 := by decide
  have total : tripleSum 112 267 1770 = 2032 := by decide
  rw [axis1375, total] at arm
  exact h267 (member_of_signed_pair I D C P 112 1770 267 1375 2032
    (by decide) h112 inside1770 (by decide) arm (by decide))

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.specimen323_four_flags_937
