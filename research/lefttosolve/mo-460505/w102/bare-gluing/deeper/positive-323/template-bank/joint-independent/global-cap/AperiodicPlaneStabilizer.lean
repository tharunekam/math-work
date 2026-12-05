import Init

namespace Specimen323.PlaneStabilizer

universe u v

/-- A translation preserves membership in both directions. -/
def Period {X : Type u} (plane : X → Prop) (move : X → X) : Prop :=
  ∀ x, plane x ↔ plane (move x)

theorem period_of_forward_order_three {X : Type u} {plane : X → Prop} {move : X → X}
    (orderThree : ∀ x, move (move (move x)) = x)
    (forward : ∀ x, plane x → plane (move x)) : Period plane move := by
  intro x
  constructor
  · exact forward x
  · intro hx
    have h3 := forward (move (move x)) (forward (move x) hx)
    rw [orderThree x] at h3
    exact h3

/-- A pair in a periodic direction forces a second translation by its Steiner third. -/
theorem period_of_translated_joins {X : Type u} {plane : X → Prop} {move third : X → X}
    (firstPeriod : Period plane move)
    (thirdOrder : ∀ x, third (third (third x)) = x)
    (closed : ∀ x, plane x → plane (move x) → plane (third x)) :
    Period plane third := by
  apply period_of_forward_order_three thirdOrder
  intro x hx
  exact closed x hx ((firstPeriod x).mp hx)

/-- Four distinguishable common points force a plane to agree with its translate. -/
def FourPointPlaneRule {X : Type u} {H : Type v}
    (plane : X → Prop) (shift : H → X → X) : Prop :=
  ∀ (h : H) (p : Fin 4 → X),
    (∀ i j, p i = p j → i = j) →
    (∀ i, plane (p i) ∧ plane (shift h (p i))) →
    Period plane (shift h)

/-- Four distinct commuting period translations make every nonempty overlap a period. -/
theorem period_of_overlap_four_translates {X : Type u} {H : Type v}
    {plane : X → Prop} {shift : H → X → X} (rule : FourPointPlaneRule plane shift)
    (family : Fin 4 → X → X)
    (distinct : ∀ x i j, family i x = family j x → i = j)
    (preserve : ∀ i x, plane x → plane (family i x))
    (commute : ∀ h i x, shift h (family i x) = family i (shift h x))
    (h : H) (x : X) (one : plane x) (two : plane (shift h x)) :
    Period plane (shift h) := by
  apply rule h (fun i => family i x) (distinct x)
  intro i
  constructor
  · exact preserve i x one
  · rw [commute h i x]
    exact preserve i (shift h x) two

/-- A plane with a nonempty proper translate intersection has no such four-period family. -/
theorem no_four_period_family {X : Type u} {H : Type v}
    {plane : X → Prop} {shift : H → X → X} (rule : FourPointPlaneRule plane shift)
    (h : H) (x y : X) (one : plane x) (two : plane (shift h x))
    (three : plane y) (outside : ¬plane (shift h y))
    (family : Fin 4 → X → X)
    (distinct : ∀ p i j, family i p = family j p → i = j)
    (preserve : ∀ i p, plane p → plane (family i p))
    (commute : ∀ d i p, shift d (family i p) = family i (shift d p)) : False := by
  have z := period_of_overlap_four_translates rule family distinct preserve commute h x one two
  exact outside ((z y).mp three)

end Specimen323.PlaneStabilizer
