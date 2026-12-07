import ConditionalIntersectionLines

namespace PlaneTranslateCertificate

/-- Once the five membership facts have been obtained in the native support 7
row 2971, translation of its marked plane 99 forces its axis 1187 to be short. -/
theorem native2971_plane99_forces_short1187 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat) (E : SignedEncoding I D)
    (P : Plane) [Decidable (I.collinear 1187 0 2092)]
    (h0 : I.member P 0) (h283 : I.member P 283)
    (h1187 : I.member P 1187) (h2092 : I.member P 2092)
    (h1565 : ¬ I.member P 1565) : D 1187 = 0 := by
  have move (x y : Fin 2187) (h : addDigits 7 2092 x.val = y.val) :
      I.translatePoint 2092 x = y := Fin.ext ((E.pointAction 2092 x).trans h)
  have outside : ¬ I.member P (I.translatePoint 2092 283) := by
    rw [move 283 1565 (by decide)]
    exact h1565
  have line := line_of_separated_planes I P P 2092 2092 1187 0 283 1187 0 2092
    h2092 h1187 h0 h283
    (move 2092 1187 (by decide)) (move 1187 0 (by decide))
    (move 0 2092 (by decide)) h1187 h0 h2092 outside
  have total := (E.sums 1187 0 2092 line).1
  have axis : pairAxis (1187 : Fin 2187).val (0 : Fin 2187).val = 1187 := by decide
  have zero : tripleSum (1187 : Fin 2187).val (0 : Fin 2187).val (2092 : Fin 2187).val = 0 := by decide
  rw [axis, zero] at total
  exact total

/-- The finite native donor census contributes the three-way cover. The
separate verified exclusion of signed 33 removes its option. The plane-99
incidences on the signed-336 option retain its necessary short axis. -/
theorem signed393_two_residual_options {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat) (E : SignedEncoding I D)
    (P : Plane) [Decidable (I.collinear 1187 0 2092)]
    (cover : D 393 = 1865 → D 1297 = 33 ∨ D 1297 = 57 ∨ D 1297 = 336)
    (no33 : D 1297 ≠ 33)
    (plane99 : D 393 = 1865 → D 1297 = 336 →
      I.member P 0 ∧ I.member P 283 ∧ I.member P 1187 ∧
        I.member P 2092 ∧ ¬ I.member P 1565)
    (signed393 : D 393 = 1865) :
    D 1297 = 57 ∨ (D 1297 = 336 ∧ D 1187 = 0) := by
  cases cover signed393 with
  | inl impossible => exact False.elim (no33 impossible)
  | inr choices =>
    cases choices with
    | inl signed57 => exact Or.inl signed57
    | inr signed336 =>
      obtain ⟨h0, h283, h1187, h2092, h1565⟩ := plane99 signed393 signed336
      exact Or.inr ⟨signed336,
        native2971_plane99_forces_short1187 I D E P h0 h283 h1187 h2092 h1565⟩

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.native2971_plane99_forces_short1187
#print axioms PlaneTranslateCertificate.signed393_two_residual_options
