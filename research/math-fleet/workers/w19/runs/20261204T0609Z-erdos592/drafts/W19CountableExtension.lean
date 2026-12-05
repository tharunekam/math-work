/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.Monotone.Basic

namespace W19CountableExtension
universe u
variable {V : Type u}

/-- An induced embedding of a finite initial segment, respecting arbitrary
vertexwise requirements. -/
def Good (F : SimpleGraph ℕ) (G : SimpleGraph V) (P : ℕ → V → Prop)
    (k : ℕ) (f : Fin k → V) : Prop :=
  Function.Injective f ∧ (∀ i j, G.Adj (f i) (f j) ↔ F.Adj i.val j.val) ∧
    ∀ i, P i.val (f i)

/-- Compatible finite extension, not mere existence of finite embeddings,
is sufficient to embed the entire countable graph. Stages may add many
vertices simultaneously. -/
theorem countable_of_extensions (F : SimpleGraph ℕ) (G : SimpleGraph V)
    (P : ℕ → V → Prop) (k : ℕ → ℕ) (hk : Monotone k)
    (cofinal : ∀ i : ℕ, ∃ n, i < k n)
    (base : ∃ f, Good F G P (k 0) f)
    (extend : ∀ n (f : Fin (k n) → V), Good F G P (k n) f →
      ∃ g : Fin (k (n+1)) → V, Good F G P (k (n+1)) g ∧
        ∀ i : Fin (k n), g ⟨i.val,lt_of_lt_of_le i.isLt (hk (Nat.le_succ n))⟩ = f i) :
    ∃ f : ℕ → V, Function.Injective f ∧
      (∀ i j, G.Adj (f i) (f j) ↔ F.Adj i j) ∧ ∀ i, P i (f i) := by
  classical
  let State (n : ℕ) := {f : Fin (k n) → V // Good F G P (k n) f}
  let initial : State 0 := ⟨Classical.choose base,Classical.choose_spec base⟩
  let next (n : ℕ) (s : State n) : State (n+1) :=
    ⟨Classical.choose (extend n s.val s.property),
      (Classical.choose_spec (extend n s.val s.property)).1⟩
  let states : (n : ℕ) → State n := Nat.rec initial next
  have step_eq (n : ℕ) (i : Fin (k n)) :
      (states (n+1)).val ⟨i.val,lt_of_lt_of_le i.isLt (hk (Nat.le_succ n))⟩ =
        (states n).val i := by
    exact (Classical.choose_spec (extend n (states n).val (states n).property)).2 i
  have coherent (n m : ℕ) (h : n ≤ m) (i : Fin (k n)) :
      (states m).val ⟨i.val,lt_of_lt_of_le i.isLt (hk h)⟩ = (states n).val i := by
    induction h with
    | refl => rfl
    | @step m h ih =>
      exact (step_eq m ⟨i.val,lt_of_lt_of_le i.isLt (hk h)⟩).trans ih
  let stage (i : ℕ) := Classical.choose (cofinal i)
  have hstage (i : ℕ) : i < k (stage i) := Classical.choose_spec (cofinal i)
  let f (i : ℕ) := (states (stage i)).val ⟨i,hstage i⟩
  have at_stage (i n : ℕ) (h : stage i ≤ n) :
      (states n).val ⟨i,lt_of_lt_of_le (hstage i) (hk h)⟩ = f i :=
    coherent (stage i) n h ⟨i,hstage i⟩
  refine ⟨f,?_,?_,?_⟩
  · intro i j hij
    let n := max (stage i) (stage j)
    have hi : stage i ≤ n := le_max_left _ _
    have hj : stage j ≤ n := le_max_right _ _
    have eq : (states n).val ⟨i,lt_of_lt_of_le (hstage i) (hk hi)⟩ =
        (states n).val ⟨j,lt_of_lt_of_le (hstage j) (hk hj)⟩ :=
      (at_stage i n hi).trans (hij.trans (at_stage j n hj).symm)
    exact congrArg Fin.val ((states n).property.1 eq)
  · intro i j
    let n := max (stage i) (stage j)
    have hi : stage i ≤ n := le_max_left _ _
    have hj : stage j ≤ n := le_max_right _ _
    rw [← at_stage i n hi, ← at_stage j n hj]
    exact (states n).property.2.1 _ _
  · intro i
    exact (states (stage i)).property.2.2 ⟨i,hstage i⟩

end W19CountableExtension
