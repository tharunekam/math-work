import Std

namespace FleetHelpers.ColourExtension

universe u

/-- Label used when adjoining one colour to a template. -/
inductive Point (α : Type u) where
  | old (x : α)
  | fresh

/-- The ordinary-edge and repeated-pair conditions for a tetrahedron-free template. -/
structure Valid {α : Type u} (D : α → α → Prop) (E : α → α → α → Prop) : Prop where
  noOpposite : ∀ x y, D x y → D y x → False
  noFork : ∀ x y z, E x y z → D x y → D x z → False
  noTetrahedron : ∀ x y z t, E x y z → E x y t → E x z t → E y z t → False

/-- I points to the new colour and O receives from it. -/
def arcs {α : Type u} (D : α → α → Prop) (I O : α → Prop) : Point α → Point α → Prop
  | .old x, .old y => D x y
  | .old x, .fresh => I x
  | .fresh, .old y => O y
  | .fresh, .fresh => False

/-- The new ordinary link has membership relation L. -/
def edges {α : Type u} (E : α → α → α → Prop) (L : α → α → Prop) :
    Point α → Point α → Point α → Prop
  | .old x, .old y, .old z => E x y z
  | .fresh, .old x, .old y => L x y
  | .old x, .fresh, .old y => L x y
  | .old x, .old y, .fresh => L x y
  | _, _, _ => False

/-- A possible new link avoids both kinds of forced missing pair and
omits at least one pair on each old ordinary edge. -/
structure Admissible {α : Type u} (D : α → α → Prop) (E : α → α → α → Prop)
    (I O : α → Prop) (L : α → α → Prop) : Prop where
  disjoint : ∀ x, I x → O x → False
  freshFork : ∀ x y, L x y → O x → O y → False
  oldFork : ∀ x y, L x y → I x → D x y → False
  hits : ∀ x y z, E x y z → L x y → L x z → L y z → False

/-- Exact one-colour extension test. On symmetric ordinary edges and links this
enumerates every way of extending a tetrahedron-free repeated-colour template. -/
theorem valid_iff {α : Type u} (D : α → α → Prop) (E : α → α → α → Prop)
    (I O : α → Prop) (L : α → α → Prop) :
    Valid (arcs D I O) (edges E L) ↔ Valid D E ∧ Admissible D E I O L := by
  constructor
  · intro v
    constructor
    · exact ⟨fun x y => v.noOpposite (.old x) (.old y),
        fun x y z => v.noFork (.old x) (.old y) (.old z),
        fun x y z t => v.noTetrahedron (.old x) (.old y) (.old z) (.old t)⟩
    · exact ⟨fun x => v.noOpposite (.old x) .fresh,
        fun x y => v.noFork .fresh (.old x) (.old y),
        fun x y => v.noFork (.old x) .fresh (.old y),
        fun x y z => v.noTetrahedron (.old x) (.old y) (.old z) .fresh⟩
  · intro h
    have v := h.1
    have s := h.2
    constructor
    · intro x y a b
      cases x <;> cases y
      case old.old x y => exact v.noOpposite x y a b
      case old.fresh x => exact s.disjoint x a b
      case fresh.old y => exact s.disjoint y b a
      case fresh.fresh => exact a
    · intro x y z e a b
      cases x <;> cases y <;> cases z
      case old.old.old x y z => exact v.noFork x y z e a b
      case old.old.fresh x y => exact s.oldFork x y e b a
      case old.fresh.old x z => exact s.oldFork x z e a b
      case fresh.old.old y z => exact s.freshFork y z e a b
      all_goals exact e
    · intro x y z t h₁ h₂ h₃ h₄
      cases x <;> cases y <;> cases z <;> cases t
      case old.old.old.old x y z t => exact v.noTetrahedron x y z t h₁ h₂ h₃ h₄
      case old.old.old.fresh x y z => exact s.hits x y z h₁ h₂ h₃ h₄
      case old.old.fresh.old x y t => exact s.hits x y t h₂ h₁ h₃ h₄
      case old.fresh.old.old x z t => exact s.hits x z t h₃ h₁ h₂ h₄
      case fresh.old.old.old y z t => exact s.hits y z t h₄ h₁ h₂ h₃
      all_goals first | exact h₁ | exact h₂ | exact h₃ | exact h₄

end FleetHelpers.ColourExtension
