import ConstantOrderCopy
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Monochromatic full order copies in initial ordinals and their lexicographic products. -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u v

/-- A coloring of all points with colors in C has a constant full order copy. -/
def HomogeneousOrderCopies (C : Type v) {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ color : X → C, ∃ c : C, ∃ e : r ↪r r, ∀ x, color (e x) = c

/-- Move between the bundled relation embedding and its three elementary conditions. -/
theorem homogeneous_order_copies_iff {C : Type v} {X : Type u} (r : X → X → Prop) :
    HomogeneousOrderCopies C r ↔ HasConstantOrderCopy C r := by
  constructor
  · intro h color
    obtain ⟨c, e, mono⟩ := h color
    exact ⟨c, e, fun _ _ eq => e.injective eq, fun _ _ => e.map_rel_iff, mono⟩
  · intro h color
    obtain ⟨c, f, inj, rel, mono⟩ := h color
    let e : r ↪r r :=
      { toEmbedding := ⟨f, fun {_ _} eq => inj _ _ eq⟩
        map_rel_iff' := fun {_ _} => rel _ _ }
    exact ⟨c, e, mono⟩

/-- One may first thin every inner block, then thin the outer indices by their
chosen colors. The embeddings in different inner blocks can be different. -/
theorem homogeneous_order_copies_prod {C : Type v} {X Y : Type u}
    (r : X → X → Prop) (s : Y → Y → Prop)
    (outer : HomogeneousOrderCopies C r) (inner : HomogeneousOrderCopies C s) :
    HomogeneousOrderCopies C (Prod.Lex r s) := by
  apply (homogeneous_order_copies_iff _).mpr
  intro color
  obtain ⟨c, f, inj, rel, mono⟩ := constant_order_copy_prod r s
    ((homogeneous_order_copies_iff r).mp outer) ((homogeneous_order_copies_iff s).mp inner) color
  exact ⟨c, f, inj, fun x y => by simpa only [Prod.lex_def] using rel x y, mono⟩

/-- Fewer than the cofinality many colors leave a full monochromatic order copy
in an infinite initial ordinal. -/
theorem homogeneous_initial_ordinal (C : Type) (κ : Cardinal.{0}) (inf : ℵ₀ ≤ κ)
    (few : #C < κ.ord.cof) :
    HomogeneousOrderCopies C (fun x y : κ.ord.ToType => x < y) := by
  intro color
  have size : #κ.ord.ToType = κ := by simp
  obtain ⟨c, full⟩ := Cardinal.infinite_pigeonhole color (by rwa [size]) (by rwa [size])
  let A := color ⁻¹' ({c} : Set C)
  have ordFits : typeLT κ.ord.ToType ≤ typeLT A := by
    rw [Ordinal.type_toType]
    apply Cardinal.ord_le.mpr
    change κ ≤ #(color ⁻¹' {c})
    rw [full, size]
  let q := (Ordinal.type_le_iff'.mp ordFits).some
  exact ⟨c, q.trans (Subtype.relEmbedding (fun x y : κ.ord.ToType => x < y) (· ∈ A)),
    fun x => (q x).property⟩

/-- Relabeling the ordered vertex set preserves the point partition property. -/
theorem homogeneous_order_copies_transport {C : Type v} {X Y : Type u}
    {r : X → X → Prop} {s : Y → Y → Prop} (q : r ≃r s)
    (h : HomogeneousOrderCopies C r) : HomogeneousOrderCopies C s := by
  intro color
  obtain ⟨c, f, same⟩ := h (fun x => color (q x))
  exact ⟨c, q.symm.toRelEmbedding.trans (f.trans q.toRelEmbedding), fun y => same (q.symm y)⟩

/-- The ordinal factors appear in the opposite order from the nesting of the
lexicographic blocks. This closure can be iterated for any finite list of factors. -/
theorem homogeneous_ordinal_mul {C : Type} (α β : Ordinal.{0})
    (a : HomogeneousOrderCopies C (fun x y : α.ToType => x < y))
    (b : HomogeneousOrderCopies C (fun x y : β.ToType => x < y)) :
    HomogeneousOrderCopies C (fun x y : (α * β).ToType => x < y) := by
  let r := fun x y : β.ToType => x < y
  let s := fun x y : α.ToType => x < y
  have eq : Ordinal.type (Prod.Lex r s) = α * β := by
    change Ordinal.type (Prod.Lex (fun x y : β.ToType => x < y) (fun x y : α.ToType => x < y)) = _
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  let q := (Ordinal.type_eq.mp (eq.trans (Ordinal.type_toType (α * β)).symm)).some
  exact homogeneous_order_copies_transport q (homogeneous_order_copies_prod r s b a)

end OrdinalRay

#print axioms OrdinalRay.homogeneous_order_copies_iff
#print axioms OrdinalRay.homogeneous_order_copies_prod
#print axioms OrdinalRay.homogeneous_initial_ordinal
#print axioms OrdinalRay.homogeneous_order_copies_transport
#print axioms OrdinalRay.homogeneous_ordinal_mul
