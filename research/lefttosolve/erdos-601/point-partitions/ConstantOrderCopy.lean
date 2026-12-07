prelude
import FiberwiseLex

/-! The point partition relation for lexicographic products. -/

namespace OrdinalRay

universe u v w

/-- Each coloring into C has a monochromatic image of an injective map that
preserves and reflects the indicated relation. -/
def HasConstantOrderCopy (C : Type w) {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ col : X → C, Exists (fun c : C => Exists (fun f : X → X => (∀ a b, f a = f b → a = b) ∧
    (∀ a b, r (f a) (f b) ↔ r a b) ∧ ∀ a, col (f a) = c))

/-- If point colorings of each factor have full monochromatic copies, the same
is true of their lexicographic product with the same fixed palette. -/
theorem constant_order_copy_prod {I : Type u} {Y : Type v} {C : Type w}
    (r : I → I → Prop) (s : Y → Y → Prop)
    (outer : HasConstantOrderCopy C r) (inner : HasConstantOrderCopy C s) :
    HasConstantOrderCopy C (fun a b : I × Y => r a.1 b.1 ∨ a.1 = b.1 ∧ s a.2 b.2) := by
  intro col
  let W := C × (Y → Y)
  let good (i : I) (v : W) :=
    (∀ a b, v.2 a = v.2 b → a = b) ∧
    (∀ a b, s (v.2 a) (v.2 b) ↔ s a b) ∧ ∀ y, col (i,v.2 y) = v.1
  have existsRow (i : I) : Nonempty {v : W // good i v} := by
    cases inner (fun y => col (i,y)) with
    | intro tag h =>
      cases h with
      | intro f spec => exact ⟨⟨(tag,f),spec⟩⟩
  let witness (i : I) := Classical.choice (existsRow i)
  let tag (i : I) := (witness i).val.1
  let row (i : I) := (witness i).val.2
  cases outer tag with
  | intro c h =>
    cases h with
    | intro pick spec =>
      let f (p : I × Y) := (pick p.1, row (pick p.1) p.2)
      have maps := fiberwise_lex_embedding r r s s pick (fun i => row (pick i))
        spec.left (fun i => (witness (pick i)).property.left) spec.right.left
        (fun i => (witness (pick i)).property.right.left)
      exact ⟨c, f, maps.left, maps.right, fun p =>
        ((witness (pick p.1)).property.right.right p.2).trans (spec.right.right p.1)⟩

end OrdinalRay

#print axioms OrdinalRay.constant_order_copy_prod
