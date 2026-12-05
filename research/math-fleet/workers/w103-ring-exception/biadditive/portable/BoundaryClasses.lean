import Std

/-! Two cliques are joined by the identity matching and a second matching
from a derangement. Their rectangles separate a pair of coordinates. -/
namespace Ramsey552.BoundaryClasses

abbrev Class (F : Type u) := Bool × F

/-- The directed choice of f only specifies the second matching between
the two layers. The resulting relation is symmetric. -/
def Edge (f : F→F) : Class F→Class F→Prop
  | (false,i),(false,j) => i≠j
  | (true,i),(true,j) => i≠j
  | (false,i),(true,j) => i=j ∨ f i=j
  | (true,i),(false,j) => i=j ∨ f j=i

theorem symmetric (f : F→F) (x y : Class F) (h : Edge f x y) : Edge f y x := by
  rcases x with ⟨b,i⟩
  rcases y with ⟨d,j⟩
  cases b <;> cases d <;> simp [Edge] at * <;> grind

theorem loopless (f : F→F) (x : Class F) : ¬Edge f x x := by
  rcases x with ⟨b,i⟩
  cases b <;> simp [Edge]

/-- Each rectangle of class edges has a coordinate in which both row
labels and both column labels differ. -/
theorem corners (f : F→F) (inj : ∀ i j, f i=f j → i=j)
    {i j u v : Class F} (ij : i≠j) (uv : u≠v)
    (iu : Edge f i u) (ju : Edge f j u) (iv : Edge f i v) (jv : Edge f j v) :
    (i.1≠j.1 ∧ u.1≠v.1) ∨ (i.2≠j.2 ∧ u.2≠v.2) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  rcases u with ⟨c,u⟩
  rcases v with ⟨d,v⟩
  have ir := inj i j
  have ic := inj u v
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Edge] at * <;> grind

/-- All neighbors, parametrized by the other same-layer classes or one
of the two cross-layer matchings. -/
def neighbor (f g : F→F) (side : Bool) (i : F) :
    Sum {j : F // j≠i} Bool→Class F
  | .inl j => (side,j.val)
  | .inr false => (!side,i)
  | .inr true => (!side,if side then g i else f i)

theorem neighbor_injective (f g : F→F) (fg : ∀ i, f (g i)=i) (free : ∀ i, f i≠i)
    (side : Bool) (i : F) : ∀ a b, neighbor f g side i a=neighbor f g side i b → a=b := by
  have gfree : g i≠i := by
    intro h
    have eq := fg i
    rw [h] at eq
    exact free i eq
  intro a b eq
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg Prod.snd eq))
    | inr y => cases side <;> cases y <;> simp [neighbor] at eq
  | inr x =>
    cases b with
    | inl y => cases side <;> cases x <;> simp [neighbor] at eq
    | inr y => cases side <;> cases x <;> cases y <;> simp [neighbor] at * <;> grind

private theorem neighbor_edge (f g : F→F) (fg : ∀ i, f (g i)=i) (side : Bool) (i : F)
    (a : Sum {j : F // j≠i} Bool) : Edge f (side,i) (neighbor f g side i a) := by
  cases a with
  | inl j => cases side <;> exact Ne.symm j.property
  | inr j => cases side <;> cases j <;> simp [neighbor,Edge,fg]

theorem neighbor_image (f g : F→F) (fg : ∀ i, f (g i)=i) (gf : ∀ i, g (f i)=i)
    (side : Bool) (i : F) (y : Class F) :
    Edge f (side,i) y ↔ ∃ a, neighbor f g side i a=y := by
  constructor
  · rcases y with ⟨d,j⟩
    cases side <;> cases d
    · intro h
      exact ⟨.inl ⟨j,Ne.symm h⟩,rfl⟩
    · intro h
      rcases h with h|h
      · exact ⟨.inr false,by simp [neighbor,h]⟩
      · exact ⟨.inr true,by simp [neighbor,h]⟩
    · intro h
      rcases h with h|h
      · exact ⟨.inr false,by simp [neighbor,h]⟩
      · have eq : g i=j := by rw [←h,gf]
        exact ⟨.inr true,by simp [neighbor,eq]⟩
    · intro h
      exact ⟨.inl ⟨j,Ne.symm h⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact neighbor_edge f g fg side i a

#print axioms symmetric
#print axioms loopless
#print axioms corners
#print axioms neighbor_injective
#print axioms neighbor_image
end Ramsey552.BoundaryClasses
