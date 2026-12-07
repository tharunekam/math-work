import Bare765Geometry

namespace PlaneTranslateCertificate

/-- The original signed line with total 392 and four incidences in
fragment 19 rule out D(247)=29. -/
theorem bare247_ne29 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (C : SignedPairCompletion I D)
    (P : Plane) (h0 : I.member P 0) (h29 : I.member P 29)
    (h302 : I.member P 302) (h145 : ¬ I.member P 145)
    (native29 : D 29 = 392) : D 247 ≠ 29 := by
  intro hyp
  have line (x y z : Fin 2187) (d t : Nat) (ne : x ≠ y)
      (axis : pairAxis x.val y.val = d) (label : thirdLabel t x.val y.val = z.val)
      (signed : D d = t) : I.collinear x y z := by
    obtain ⟨w, col, encoded⟩ := C.through x y ne
    rw [axis, signed] at encoded
    have eq : w = z := Fin.ext (encoded.trans label)
    exact eq ▸ col
  have orbit := line 0 247 520 247 29 (by decide) (by decide) (by decide) hyp
  have sides := (E.sums 0 247 520 orbit).2
  have d273 := sides.1
  have d302 := sides.2
  have eq273 : pairAxis 247 520 = 273 := by decide
  have eq302 : pairAxis 520 0 = 302 := by decide
  have eq29 : tripleSum 0 247 520 = 29 := by decide
  change D (pairAxis 247 520) = tripleSum 0 247 520 at d273
  change D (pairAxis 520 0) = tripleSum 0 247 520 at d302
  rw [eq273, eq29] at d273
  rw [eq302, eq29] at d302
  have h546 := I.lineClosed P 302 0 546 (by decide) h302 h0
    (line 302 0 546 302 29 (by decide) (by decide) (by decide) d302)
  have h520 := I.lineClosed P 302 29 520 (by decide) h302 h29
    (line 302 29 520 273 29 (by decide) (by decide) (by decide) d273)
  exact h145 (I.lineClosed P 520 546 145 (by decide) h520 h546
    (line 520 546 145 29 392 (by decide) (by decide) (by decide) native29))

/-- The full physical implication chain, without an inherited negative
signed-cell hypothesis or any assumed equality of incidence classes. -/
theorem bare765_ne237 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (C : SignedPairCompletion I D)
    (A B P : Plane) [Decidable (I.collinear 244 491 35)]
    (a0 : I.member A 0) (a4 : I.member A 4) (a88 : I.member A 88)
    (a251 : I.member A 251) (a730 : I.member A 730)
    (b0 : I.member B 0) (b35 : I.member B 35) (b89 : I.member B 89)
    (b244 : I.member B 244) (b731 : I.member B 731) (b249 : ¬ I.member B 249)
    (p0 : I.member P 0) (p29 : I.member P 29) (p302 : I.member P 302)
    (p145 : ¬ I.member P 145)
    (native932 : D 932 = 2049) (native931 : D 931 = 2098)
    (native29 : D 29 = 392) : D 765 ≠ 237 := by
  intro hyp
  exact bare247_ne29 I D E C P p0 p29 p302 p145 native29
    (bare765_forces247 I D E C A B a0 a4 a88 a251 a730
      b0 b35 b89 b244 b731 b249 native932 native931 hyp)

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.bare247_ne29
#print axioms PlaneTranslateCertificate.bare765_ne237
