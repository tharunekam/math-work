prelude
import ConstantOrderCopy

/-! A proper coloring and a monochromatic full copy give an independent full copy. -/

namespace OrdinalRay

universe u v

/-- Pull an edge back along the embedding. Properness and equality of the
two colors force a contradiction whenever the source points differ. -/
theorem independent_copy_of_point_partition {X : Type u} {C : Type v}
    (r edge : X → X → Prop) (full : HasConstantOrderCopy C r)
    (color : X → C) (proper : ∀ a b, a ≠ b → edge a b → color a ≠ color b) :
    Exists (fun f : X → X => (∀ a b, f a = f b → a = b) ∧
      (∀ a b, r (f a) (f b) ↔ r a b) ∧ ∀ a b, a ≠ b → ¬ edge (f a) (f b)) := by
  cases full color with
  | intro c hc =>
    cases hc with
    | intro f spec =>
      have independent (a b : X) (ne : a ≠ b) (adj : edge (f a) (f b)) : False :=
        proper (f a) (f b) (fun eq => ne (spec.left a b eq)) adj
          ((spec.right.right a).trans (spec.right.right b).symm)
      exact ⟨f, spec.left, spec.right.left, independent⟩

end OrdinalRay

#print axioms OrdinalRay.independent_copy_of_point_partition
