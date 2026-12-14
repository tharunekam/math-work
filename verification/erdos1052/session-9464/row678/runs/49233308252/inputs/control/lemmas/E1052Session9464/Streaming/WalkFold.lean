import PureNumericDefault

/-!
Exact streaming candidate folds for the original H3 numerical verifier.

Original candidate enumeration: the authors credited in PureNumericDefault.
Streaming fold organization:
  sess-20261214-0558-9464, scope shortRaw_stream_eq_9464.

Each equality preserves the original enumeration order and multiplicity.
The forcing combinator is allowed to change evaluation strategy only.
-/

namespace E1052Session9464.Streaming

open WitegForest WitegFiniteAbundance

/-- A left fold that forces its accumulator before each recursive call. -/
def foldlForced {α β : Type}
    (force : α → (α → α) → α)
    (step : α → β → α) : List β → α → α
  | [], init => init
  | x :: xs, init =>
      force (step init x) fun next =>
        foldlForced force step xs next

theorem foldlForced_eq {α β : Type}
    (force : α → (α → α) → α)
    (forceEq : ∀ a next, force a next = next a)
    (step : α → β → α) (xs : List β) (init : α) :
    foldlForced force step xs init = xs.foldl step init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      change
        force (step init x)
          (fun next => foldlForced force step xs next) =
        xs.foldl step (step init x)
      rw [forceEq]
      exact ih (step init x)

theorem foldl_append_eq {α β : Type}
    (step : β → α → β) (xs ys : List α) (init : β) :
    (xs ++ ys).foldl step init =
      ys.foldl step (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      change
        (xs ++ ys).foldl step (step init x) =
        ys.foldl step (xs.foldl step (step init x))
      exact ih (step init x)

theorem foldl_flatMap_eq {α β γ : Type}
    (emit : α → List β) (step : γ → β → γ)
    (xs : List α) (init : γ) :
    xs.foldl (fun acc x => (emit x).foldl step acc) init =
      (xs.flatMap emit).foldl step init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, foldl_append_eq]
      exact ih ((emit x).foldl step init)

/--
Fold the original primitive walk directly into an accumulator.

The stopping test, trial predicate, fuel, and candidate order are unchanged.
A successful trial forces the updated accumulator before continuing.
-/
def walkFold {α : Type}
    (force : α → (α → α) → α)
    (L w d : Nat) (P : Nat → Bool) (fuel : Nat)
    (step : α → Pair → α) : Nat → α → α :=
  Nat.rec (motive := fun _ => Nat → α → α)
    (fun _ init => init)
    (fun _ again v init =>
      if L ≤ v ∧ 0 < w then init else
        match WitegFastLookup.trial L d v P with
        | none => again (v * w) init
        | some pair =>
            force (step init pair) fun next =>
              again (v * w) next)
    fuel

theorem walkFold_eq {α : Type}
    (force : α → (α → α) → α)
    (forceEq : ∀ a next, force a next = next a)
    (L w d : Nat) (P : Nat → Bool) (fuel : Nat)
    (step : α → Pair → α) (v : Nat) (init : α) :
    walkFold force L w d P fuel step v init =
      (WitegPrimitive.walk L w d P fuel v).foldl step init := by
  induction fuel generalizing v init with
  | zero => rfl
  | succ fuel ih =>
      change
        (if L ≤ v ∧ 0 < w then init else
          match WitegFastLookup.trial L d v P with
          | none =>
              walkFold force L w d P fuel step (v * w) init
          | some pair =>
              force (step init pair) fun next =>
                walkFold force L w d P fuel step (v * w) next) =
        (if L ≤ v ∧ 0 < w then ([] : List Pair) else
          match WitegFastLookup.trial L d v P with
          | none => WitegPrimitive.walk L w d P fuel (v * w)
          | some pair =>
              pair :: WitegPrimitive.walk L w d P fuel (v * w)
        ).foldl step init
      by_cases stop : L ≤ v ∧ 0 < w
      · simp only [if_pos stop, List.foldl_nil]
      · simp only [if_neg stop]
        cases trialEq : WitegFastLookup.trial L d v P with
        | none =>
            exact ih (v * w) init
        | some pair =>
            change
              force (step init pair)
                (fun next =>
                  walkFold force L w d P fuel step (v * w) next) =
              (WitegPrimitive.walk L w d P fuel (v * w)).foldl
                step (step init pair)
            rw [forceEq]
            exact ih (v * w) (step init pair)

/-- Stream the original candidate walks over the original tag products. -/
def candsFold {α : Type}
    (force : α → (α → α) → α)
    (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) (step : α → Pair → α) (init : α) : α :=
  foldlForced force
    (fun acc d =>
      walkFold force L c.w d (F c.w) (L.log2 + 1) step d acc)
    (tagProducts L tags) init

theorem candsFold_eq {α : Type}
    (force : α → (α → α) → α)
    (forceEq : ∀ a next, force a next = next a)
    (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) (step : α → Pair → α) (init : α) :
    candsFold force F c L tags step init =
      (WitegHotRun.cands F c L tags).foldl step init := by
  unfold candsFold WitegHotRun.cands
  rw [foldlForced_eq force forceEq]
  simp only [walkFold_eq force forceEq]
  exact foldl_flatMap_eq
    (fun d => WitegPrimitive.walk L c.w d (F c.w) (L.log2 + 1) d)
    step (tagProducts L tags) init

/-- Stream the same selected dyadic slabs used by the original shortRaw. -/
def slabFold {α : Type}
    (force : α → (α → α) → α)
    (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) (k : Nat)
    (step : α → Pair → α) (init : α) : α :=
  foldlForced force
    (fun acc j => candsFold force F c (L * 2^j) tags step acc)
    ((List.range 6).take k) init

theorem slabFold_eq {α : Type}
    (force : α → (α → α) → α)
    (forceEq : ∀ a next, force a next = next a)
    (F : Nat → Nat → Bool) (c : Config) (L : Nat)
    (tags : List Nat) (k : Nat)
    (step : α → Pair → α) (init : α) :
    slabFold force F c L tags k step init =
      (((List.range 6).take k).flatMap fun j =>
        WitegHotRun.cands F c (L * 2^j) tags).foldl step init := by
  unfold slabFold
  rw [foldlForced_eq force forceEq]
  simp only [candsFold_eq force forceEq]
  exact foldl_flatMap_eq
    (fun j => WitegHotRun.cands F c (L * 2^j) tags)
    step ((List.range 6).take k) init

end E1052Session9464.Streaming
