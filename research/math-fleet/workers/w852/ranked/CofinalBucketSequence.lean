prelude
import Init.Classical
import Init.Data.Nat.Lemmas

set_option autoImplicit false

/-! Extract increasingly heavy, distinct terms of a countable family. -/

namespace OrdinalRay

universe u

/-- In a countably indexed family with no maximal weight, ordered so any two
weights admit a strictly larger term, one sequence strictly increases and
eventually dominates every original weight. No regularity assumption is used. -/
theorem cofinal_sequence_of_joint_upper_terms {C : Type u}
    (lt : C → C → Prop) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (irr : ∀ a, ¬ lt a a) (weight : Nat → C)
    (joint : ∀ i j, ∃ k, lt (weight i) (weight k) ∧ lt (weight j) (weight k)) :
    ∃ pick : Nat → Nat, (∀ n m, n < m → lt (weight (pick n)) (weight (pick m))) ∧
      (∀ i n, i ≤ n → lt (weight i) (weight (pick n))) ∧
      ∀ i j, pick i = pick j → i = j := by
  let next (i j : Nat) := (joint i j).choose
  let pick (n : Nat) := Nat.rec (motive := fun _ => Nat) (next 0 0) (fun i old => next old (i + 1)) n
  have step (n : Nat) : lt (weight (pick n)) (weight (pick (n+1))) :=
    (joint (pick n) (n+1)).choose_spec.1
  have diag (i : Nat) : lt (weight i) (weight (pick i)) := by
    cases i with
    | zero => exact (joint 0 0).choose_spec.1
    | succ k => exact (joint (pick k) (k+1)).choose_spec.2
  have strict (n m : Nat) (h : n < m) : lt (weight (pick n)) (weight (pick m)) := by
    induction m with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ m ih =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl eq => cases eq; exact step n
      | inr less => exact trans (ih less) (step m)
  refine ⟨pick, strict, ?_, ?_⟩
  · intro i n h
    cases Nat.eq_or_lt_of_le h with
    | inl eq => cases eq; exact diag i
    | inr less => exact trans (diag i) (strict i n less)
  · intro i j eq
    cases Nat.lt_trichotomy i j with
    | inl less =>
      have h := strict i j less
      rw [eq] at h
      exact False.elim (irr _ h)
    | inr h =>
      cases h with
      | inl same => exact same
      | inr less =>
        have h := strict j i less
        rw [eq] at h
        exact False.elim (irr _ h)

end OrdinalRay

#print axioms OrdinalRay.cofinal_sequence_of_joint_upper_terms
