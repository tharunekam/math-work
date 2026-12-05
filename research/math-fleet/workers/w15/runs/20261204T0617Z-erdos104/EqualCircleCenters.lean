import Init

open Lean.Grind

namespace EqualCircleCenters

private theorem radialIdentity {R : Type} [CommRing R] (p pb w wb radiusSq : R)
    (contact : p * pb = radiusSq) (other : (w - p) * (wb - pb) = radiusSq) :
    p * w * wb = radiusSq * w + p ^ 2 * wb := by
  calc
    _ = p * ((w-p) * (wb-pb) - p*pb) + (p*pb)*w + p^2*wb := by grind
    _ = _ := by rw [other, contact]; grind

/-- The second center lies at zero or at the sum of the contacts, in centered coordinates. -/
theorem centeredAlternative {R : Type} [Field R] (p pb q qb w wb radiusSq : R)
    (distinct : p ≠ q) (zeroReflected : wb = 0 → w = 0)
    (hp : p * pb = radiusSq) (hq : q * qb = radiusSq)
    (hp' : (w-p) * (wb-pb) = radiusSq) (hq' : (w-q) * (wb-qb) = radiusSq) :
    w = 0 ∨ w = p + q := by
  have ep := radialIdentity p pb w wb radiusSq hp hp'
  have eq := radialIdentity q qb w wb radiusSq hq hq'
  have factored : ((p-q) * (w-p-q)) * wb = 0 := by
    calc
      _ = (p*w*wb-(radiusSq*w+p^2*wb)) - (q*w*wb-(radiusSq*w+q^2*wb)) := by grind
      _ = 0 := by rw [ep, eq]; grind
  rcases Field.of_mul_eq_zero factored with left | right
  · rcases Field.of_mul_eq_zero left with bad | good
    · exact False.elim (distinct (AddCommGroup.sub_eq_zero_iff.mp bad))
    · right; grind
  · exact Or.inl (zeroReflected right)

/-- Four equal-radius incidences through two distinct points and two distinct centers imply
that the sum of the centers is the sum of the contacts. The injective map is complex
conjugation in the plane instance. -/
theorem centerSum {R : Type} [Field R] (conj : R → R)
    (injective : ∀ {a b : R}, conj a = conj b → a = b)
    (p q c d radiusSq : R) (hpq : p ≠ q) (hcd : c ≠ d)
    (pc : (p-c) * (conj p-conj c) = radiusSq)
    (qc : (q-c) * (conj q-conj c) = radiusSq)
    (pd : (p-d) * (conj p-conj d) = radiusSq)
    (qd : (q-d) * (conj q-conj d) = radiusSq) :
    c + d = p + q := by
  have h := centeredAlternative (p-c) (conj p-conj c) (q-c) (conj q-conj c)
    (d-c) (conj d-conj c) radiusSq (by intro h; apply hpq; grind)
    (by intro h; have hd := injective (AddCommGroup.sub_eq_zero_iff.mp h); rw [hd]; grind)
    pc qc (by calc _ = (p-d) * (conj p-conj d) := by grind
                   _ = _ := pd)
    (by calc _ = (q-d) * (conj q-conj d) := by grind
             _ = _ := qd)
  rcases h with hz | hs
  · exact False.elim (hcd (AddCommGroup.sub_eq_zero_iff.mp hz).symm)
  · grind
end EqualCircleCenters

#print axioms EqualCircleCenters.centeredAlternative
#print axioms EqualCircleCenters.centerSum
