import SignedThirdExclusion

namespace PlaneTranslateCertificate

private theorem collinear_from_sum {Plane : Type} {I : Incidence (Fin 2187) Plane}
    {D : Nat → Nat} (C : SignedPairCompletion I D)
    (x y z : Fin 2187) (d t : Nat) (hne : x ≠ y)
    (axis : pairAxis x.val y.val = d)
    (label : thirdLabel t x.val y.val = z.val) (signed : D d = t) :
    I.collinear x y z := by
  obtain ⟨w, col, encoded⟩ := C.through x y hne
  rw [axis, signed] at encoded
  have eq : w = z := Fin.ext (encoded.trans label)
  exact eq ▸ col

/-- Two original signed lines and incidences in fragments 926 and 1341
force the positive implication. All four closure operations use their
original ternary coordinates. -/
theorem bare765_forces247 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (C : SignedPairCompletion I D)
    (A B : Plane) [Decidable (I.collinear 244 491 35)]
    (a0 : I.member A 0) (a4 : I.member A 4) (a88 : I.member A 88)
    (a251 : I.member A 251) (a730 : I.member A 730)
    (b0 : I.member B 0) (b35 : I.member B 35) (b89 : I.member B 89)
    (b244 : I.member B 244) (b731 : I.member B 731) (b249 : ¬ I.member B 249)
    (native932 : D 932 = 2049) (native931 : D 931 = 2098)
    (hyp : D 765 = 237) : D 247 = 29 := by
  have orbit := collinear_from_sum C 1618 88 730 765 237 (by decide)
    (by decide) (by decide) hyp
  have at894 := (E.sums 1618 88 730 orbit).2.1
  have eq894 : pairAxis 88 730 = 894 := by decide
  have eq237 : tripleSum 1618 88 730 = 237 := by decide
  change D (pairAxis 88 730) = tripleSum 1618 88 730 at at894
  rw [eq894, eq237] at at894
  have a1618 := I.lineClosed A 88 730 1618 (by decide) a88 a730
    (collinear_from_sum C 88 730 1618 894 237 (by decide) (by decide) (by decide) at894)
  have a515 := I.lineClosed A 0 1618 515 (by decide) a0 a1618
    (collinear_from_sum C 0 1618 515 932 2049 (by decide) (by decide) (by decide) native932)
  have b1619 := I.lineClosed B 89 731 1619 (by decide) b89 b731
    (collinear_from_sum C 89 731 1619 894 237 (by decide) (by decide) (by decide) at894)
  have b491 := I.lineClosed B 0 1619 491 (by decide) b0 b1619
    (collinear_from_sum C 0 1619 491 931 2098 (by decide) (by decide) (by decide) native931)
  have move (x y : Fin 2187) (label : addDigits 7 249 x.val = y.val) :
      I.translatePoint 249 x = y := Fin.ext ((E.pointAction 249 x).trans label)
  have apart : ¬ I.member B (I.translatePoint 249 0) := by
    rw [move 0 249 (by decide)]
    exact b249
  have line := line_of_separated_planes I A B 249 4 251 515 0 244 491 35
    a4 a251 a515 a0 (move 4 244 (by decide)) (move 251 491 (by decide))
    (move 515 35 (by decide)) b244 b491 b35 apart
  have out := (E.sums 244 491 35 line).1
  have outAxis : pairAxis 244 491 = 247 := by decide
  have outTotal : tripleSum 244 491 35 = 29 := by decide
  change D (pairAxis 244 491) = tripleSum 244 491 35 at out
  rw [outAxis, outTotal] at out
  exact out

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.bare765_forces247
