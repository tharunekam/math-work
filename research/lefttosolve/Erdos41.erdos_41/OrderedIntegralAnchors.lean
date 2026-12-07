module
prelude
public import Init.Data.List.Sublist
public import Init.Classical

@[expose] public section
namespace Erdos41.OrderedIntegralAnchors

variable {G : Type u} [Zero G] [Add G] [Sub G]

/-- Integral expressions obtained from the listed site values. -/
inductive Span (sites : List G) : G → Prop
  | member {x} : x ∈ sites → Span sites x
  | zero : Span sites 0
  | add {a b} : Span sites a → Span sites b → Span sites (a+b)
  | sub {a b} : Span sites a → Span sites b → Span sites (a-b)

theorem Span.replace {s t : List G} (h : ∀ x ∈ s, Span t x)
    {y : G} (hy : Span s y) : Span t y := by
  induction hy with
  | member hm => exact h _ hm
  | zero => exact .zero
  | add _ _ ia ib => exact .add ia ib
  | sub _ _ ia ib => exact .sub ia ib

theorem Span.cons {s : List G} {y : G} (hy : Span s y) (x : G) :
    Span (x :: s) y :=
  hy.replace (fun _ hz => .member (List.Mem.tail x hz))

/-- Each chosen site is outside the integral span of sites chosen later. -/
inductive Independent : List G → Prop
  | nil : Independent []
  | cons {x : G} {s : List G} : (Span s x → False) → Independent s → Independent (x :: s)

theorem choose_anchors (sites : List G) :
    ∃ a : List G, a.Sublist sites ∧ Independent a ∧ ∀ x ∈ sites, Span a x := by
  induction sites with
  | nil =>
    exact ⟨[], .slnil, .nil, fun x hx => by cases hx⟩
  | cons x s ih =>
    obtain ⟨a, ha, hi, hg⟩ := ih
    cases Classical.em (Span a x) with
    | inl old =>
      refine ⟨a, ha.cons x, hi, ?_⟩
      intro y hy
      cases hy with
      | head => exact old
      | tail _ h => exact hg _ h
    | inr old =>
      refine ⟨x :: a, ha.cons_cons x, .cons old hi, ?_⟩
      intro y hy
      cases hy with
      | head => exact .member (List.Mem.head _)
      | tail _ h => exact (hg _ h).cons x

/-- A Boolean selection records the actual chosen positions even for repeated input values. -/
inductive MaskedSum : List G → List Bool → G → Prop
  | nil : MaskedSum [] [] 0
  | skip {a : G} {s m y} : MaskedSum s m y → MaskedSum (a :: s) (false :: m) y
  | take {a : G} {s m y} : MaskedSum s m y → MaskedSum (a :: s) (true :: m) (a+y)

theorem MaskedSum.inSpan {s : List G} {m y} (h : MaskedSum s m y) : Span s y := by
  induction h with
  | nil => exact .zero
  | skip _ ih => exact ih.cons _
  | take _ ih => exact .add (.member (List.Mem.head _)) (ih.cons _)

/-- Every integral anchor list has distinct sums for all distinct position masks.
The two explicit arithmetic laws hold in any additive group with right subtraction. -/
theorem distinct_masks
    (cancel : ∀ a b c : G, a+b = a+c → b=c)
    (recover : ∀ a b : G, (a+b)-b=a)
    {s : List G} (hi : Independent s) {u v : List Bool} {b c : G}
    (hu : MaskedSum s u b) (hv : MaskedSum s v c) (eq : b=c) : u=v := by
  induction hi generalizing u v b c with
  | nil => cases hu; cases hv; rfl
  | @cons x s fresh _ ih =>
    cases hu with
    | skip h =>
      cases hv with
      | skip k => exact congrArg (List.cons false) (ih h k eq)
      | @take _ _ _ z k =>
        have hspan : Span s (x+z) := eq ▸ h.inSpan
        exact False.elim (fresh (recover x z ▸ Span.sub hspan k.inSpan))
    | @take _ _ _ y h =>
      cases hv with
      | skip k =>
        have hspan : Span s (x+y) := eq.symm ▸ k.inSpan
        exact False.elim (fresh (recover x y ▸ Span.sub hspan h.inSpan))
      | take k => exact congrArg (List.cons true) (ih h k (cancel _ _ _ eq))

end Erdos41.OrderedIntegralAnchors

#print axioms Erdos41.OrderedIntegralAnchors.choose_anchors
#print axioms Erdos41.OrderedIntegralAnchors.distinct_masks
