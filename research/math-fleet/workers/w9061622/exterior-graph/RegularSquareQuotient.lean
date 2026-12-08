module

public import SquareQuotient
public import CoreLabelEnumeration

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The actual component quotient is q-regular. The original core row
has degree q+1, including exactly one edge inside its own component. -/
theorem square_quotient_regular (F : Family p s q) (even : q%2=0) (i : Fin p) :
    finiteSum (quotientAdj F i)=q := by
  have deg := core_label_reindex F (coreAdj F (F.label i 0))
  rw [core_degree] at deg
  change finiteSum (fun j => finiteSum (fun b => (squareBlock F i j 0 b).toNat))=q+1 at deg
  rw [sum_congr (fun j => square_row_count F even i j 0),sum_add,sum_delta] at deg
  omega

/-- If a nonzero cross block is represented by a permutation, the two
internal alternating matchings cannot line up under that permutation. -/
theorem square_matching_transport (F : Family p s q) {i j : Fin p} (different : i≠j)
    {f : Fin 4 → Fin 4} (cross : ∀ a b, squareBlock F i j a b=true ↔ f a=b)
    {k l : Bool} (ma : ∀ a b, squareBlock F i i a b=true ↔ alternate k a=b)
    (mb : ∀ a b, squareBlock F j j a b=true ↔ alternate l a=b) (a : Fin 4) :
    f (alternate k a)≠alternate l (f a) := by
  intro equal
  have injSides (x y : Fin 4) : (Sum.inl (F.label i x) : Vertex p s)≠.inl (F.label j y) :=
    fun e => different (core_label_injective F (Sum.inl.inj e)).1
  let x : Vertex p s := .inl (F.label i a)
  let y : Vertex p s := .inl (F.label j (f (alternate k a)))
  let z : Vertex p s := .inl (F.label i (alternate k a))
  let w : Vertex p s := .inl (F.label j (f a))
  have xz : F.adjacent x z=true := (ma _ _).mpr rfl
  have yz : F.adjacent y z=true := (F.symmetric _ _).trans ((cross _ _).mpr rfl)
  have xw : F.adjacent x w=true := (cross _ _).mpr rfl
  have yw : F.adjacent y w=true := (F.symmetric _ _).trans ((mb _ _).mpr equal.symm)
  exact injSides _ _ (F.squareFree x y z w (injSides _ _) xz yz xw yw)

/-- Given dihedral cross labels, the transported matching is concretely
the other of the two alternating perfect matchings. -/
theorem square_other_matching (F : Family p s q) {i j : Fin p} (different : i≠j)
    {f : Fin 4 → Fin 4} (d : Dihedral f) (cross : ∀ a b, squareBlock F i j a b=true ↔ f a=b)
    {k l : Bool} (ma : ∀ a b, squareBlock F i i a b=true ↔ alternate k a=b)
    (mb : ∀ a b, squareBlock F j j a b=true ↔ alternate l a=b) (a : Fin 4) :
    f (alternate k a)=alternate (!l) (f a) := by
  have exclusive : ∀ (b : Bool) (x y : Fin 4), x.val%2≠y.val%2 →
      y≠alternate b x → y=alternate (!b) x := by decide
  have parity : ∀ (b : Bool) (x : Fin 4), x.val%2≠(alternate b x).val%2 := by decide
  exact exclusive _ _ _ ((d.2.2 _ _).mp (parity _ _)) (square_matching_transport F different cross ma mb a)

#print axioms square_quotient_regular
#print axioms square_other_matching

end Erdos552.ExteriorGraph
