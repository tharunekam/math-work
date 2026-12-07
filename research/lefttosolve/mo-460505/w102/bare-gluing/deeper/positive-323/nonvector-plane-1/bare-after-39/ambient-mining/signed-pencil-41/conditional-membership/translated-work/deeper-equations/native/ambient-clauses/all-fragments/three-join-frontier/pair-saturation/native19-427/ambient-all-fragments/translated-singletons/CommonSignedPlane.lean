import ConditionalIntersectionLines

namespace PlaneTranslateCertificate

/-- Any four common members giving different signed sums with a fixed pair force equal planes. -/
theorem equal_planes_of_two_distinct_sums {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (P Q : Plane)
    (x y a b : Fin 2187)
    (px : I.member P x) (py : I.member P y) (pa : I.member P a) (pb : I.member P b)
    (qx : I.member Q x) (qy : I.member Q y) (qa : I.member Q a) (qb : I.member Q b)
    (different : tripleSum x.val y.val a.val ≠ tripleSum x.val y.val b.val) : P = Q := by
  by_cases first : D (pairAxis x.val y.val) = tripleSum x.val y.val a.val
  · have independent : ¬ I.collinear x y b := by
      intro line
      exact different (first.symm.trans (E.sums x y b line).1)
    exact I.uniquePlane P Q x y b px py pb qx qy qb independent
  · have independent : ¬ I.collinear x y a := fun line => first (E.sums x y a line).1
    exact I.uniquePlane P Q x y a px py pa qx qy qa independent

/-- A known signed value incompatible with a shared triple forces equality of the two planes. -/
theorem equal_planes_of_inconsistent_line_sum {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (P Q : Plane)
    (x y z : Fin 2187) (d s : Nat)
    (px : I.member P x) (py : I.member P y) (pz : I.member P z)
    (qx : I.member Q x) (qy : I.member Q y) (qz : I.member Q z)
    (axis : pairAxis x.val y.val = d) (prescribed : D d = s)
    (different : s ≠ tripleSum x.val y.val z.val) : P = Q := by
  apply I.uniquePlane P Q x y z px py pz qx qy qz
  intro line
  have required := (E.sums x y z line).1
  rw [axis, prescribed] at required
  exact different required

/-- Move a marked membership by the translation encoded in the original coordinates. -/
theorem move_member_to_label {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (P : Plane) (t x y : Fin 2187)
    (member : I.member P x) (sum : addDigits 7 t.val x.val = y.val) :
    I.member (I.translatePlane t P) y := by
  have point : I.translatePoint t x = y := Fin.ext ((E.pointAction t x).trans sum)
  exact point ▸ I.moveMember t P x member

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.equal_planes_of_two_distinct_sums
#print axioms PlaneTranslateCertificate.equal_planes_of_inconsistent_line_sum
#print axioms PlaneTranslateCertificate.move_member_to_label
