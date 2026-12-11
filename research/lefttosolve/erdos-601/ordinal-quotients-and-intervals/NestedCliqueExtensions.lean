prelude
import Init.Classical
import Init.Data.Nat.Basic

namespace OrdinalRay

universe u

/-- When every large subfamily has a vertex leaving a large neighborhood,
there is an infinite clique in the initial family. Every finite prefix also
has an entire large family of common extensions. -/
theorem clique_with_large_prefix_extensions {V : Type u} (edge : V → V → Prop)
    (loopless : ∀ x, ¬ edge x x) (large : (V → Prop) → Prop) (J : V → Prop)
    (start : large J)
    (extend : ∀ A : V → Prop, large A → ∃ x, A x ∧ large (fun y => A y ∧ edge x y)) :
    ∃ f : Nat → V, (∀ i j, f i = f j → i = j) ∧ (∀ i, J (f i)) ∧
      (∀ i j, i < j → edge (f i) (f j)) ∧
      ∀ n, ∃ A : V → Prop, large A ∧ ∀ y, A y → J y ∧ ∀ i, i < n → edge (f i) y := by
  let St := {A : V → Prop // large A}
  let pick (s : St) := Classical.choose (extend s.val s.property)
  have spec (s : St) : s.val (pick s) ∧ large (fun y => s.val y ∧ edge (pick s) y) :=
    Classical.choose_spec (extend s.val s.property)
  let step (s : St) : St := ⟨fun y => s.val y ∧ edge (pick s) y,(spec s).2⟩
  let seq : Nat → St := Nat.rec ⟨J,start⟩ (fun _ s => step s)
  let f (n : Nat) := pick (seq n)
  have safe (n : Nat) : ∀ y, (seq n).val y → J y ∧ ∀ i, i < n → edge (f i) y := by
    induction n with
    | zero =>
      intro y hy
      exact ⟨hy,fun i h => False.elim (Nat.not_lt_zero i h)⟩
    | succ n ih =>
      intro y hy
      have both : (seq n).val y ∧ edge (f n) y := hy
      refine ⟨(ih y both.1).1,?_⟩
      intro i lt
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
      | inl eq => exact eq.symm ▸ both.2
      | inr before => exact (ih y both.1).2 i before
  have edges (i j : Nat) (lt : i < j) : edge (f i) (f j) :=
    (safe j (f j) (spec (seq j)).1).2 i lt
  refine ⟨f,?_,fun i => (safe i (f i) (spec (seq i)).1).1,edges,?_⟩
  · intro i j eq
    cases Nat.lt_trichotomy i j with
    | inl lt => exact False.elim (loopless (f j) (eq ▸ edges i j lt))
    | inr split =>
      cases split with
      | inl same => exact same
      | inr gt => exact False.elim (loopless (f i) (eq.symm ▸ edges j i gt))
  · intro n
    exact ⟨(seq n).val,(seq n).property,safe n⟩

end OrdinalRay

#print axioms OrdinalRay.clique_with_large_prefix_extensions
