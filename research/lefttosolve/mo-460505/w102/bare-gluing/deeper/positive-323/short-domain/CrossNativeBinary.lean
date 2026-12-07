import SignedThirdExclusion

namespace PlaneTranslateCertificate.NativeBinary

private theorem signedThird {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (ax : pairAxis x.val y.val = d) (s : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y ne
  rw [ax, s] at hw
  have same : w = z := Fin.ext (hw.trans third)
  exact same ▸ col

theorem line_membership_iff {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (sign : D d = t)
    (h : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val ∧
      tripleSum x.val y.val z.val = t ∧ z ≠ x ∧ thirdLabel t z.val x.val = y.val) :
    I.member P y ↔ I.member P z := by
  obtain ⟨ne,ax,third,total,ne',third'⟩ := h
  have col := signedThird I D C x y z d t ne ax sign third
  have rev := ((E.sums x y z col).2.2).trans total
  constructor
  · intro hy
    exact I.lineClosed P x y z ne hx hy col
  · intro hz
    exact I.lineClosed P z x y ne' hz hx (signedThird I D C z x y _ t ne' rfl rev third')

/-- The two signed choices, whether selected by native hosts or otherwise,
give opposite membership values to a shared marked incidence. -/
theorem excludes_14_128_and_246_121 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Plane)
    (h0 : I.member P 0) (h123 : I.member P 123)
    (identified : I.member P 14 ↔ I.member P 246) (h604 : ¬ I.member P 604) :
    ¬ (D 14 = 128 ∧ D 246 = 121) := by
  intro choices
  obtain ⟨chosen14, chosen246⟩ := choices
  have h14 : I.member P 14 :=
    (line_membership_iff I D C E P 0 14 123 14 128 h0 chosen14 (by decide)).mpr h123
  have h246 := identified.mp h14
  exact h604 ((line_membership_iff I D C E P 0 246 604 246 121 h0 chosen246 (by decide)).mp h246)

end PlaneTranslateCertificate.NativeBinary

#print axioms PlaneTranslateCertificate.NativeBinary.line_membership_iff
#print axioms PlaneTranslateCertificate.NativeBinary.excludes_14_128_and_246_121
