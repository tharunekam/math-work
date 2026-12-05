import TwoRow
import HitterIsolation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace Erdos77TriangleIsolation

abbrev Pair (old new : Nat) := Fin old × Fin new

def Hits {P : Type*} (clauses : Finset (Finset P)) (S : Finset P) : Prop :=
  ∀ C ∈ clauses, ∃ p ∈ S, p ∈ C

def Avoids {P : Type*} (clauses : Finset (Finset P)) (S : Finset P) : Prop :=
  ∀ C ∈ clauses, ¬ C ⊆ S

/-- On a fully triangle-avoiding interface, a feasible coloring yields a positive
one-interaction cost whose unique minimum over all required hitters is also safe. -/
theorem isolate_safe_minimum
    (old new kept : Nat) (color : Nat → Nat → Bool)
    (triangleFree : ∀ i j k, i < j → j < k → k < old + new + kept →
      ¬ (color i j = color i k ∧ color i k = color j k))
    (required forbidden : Finset (Finset (Pair old new)))
    (S : Finset (Pair old new)) (hitsS : Hits required S) (safeS : Avoids forbidden S) :
    ∃ (H : Finset (Pair old new)) (w : Fin old → Fin new → ℝ),
      H ⊆ S ∧ Hits required H ∧ Avoids forbidden H ∧
      (∀ i j, 0 < w i j) ∧ Erdos77TwoRow.Represented w ∧
      ∀ T, Hits required T → H ≠ T →
        H.sum (fun p => w p.1 p.2) < T.sum (fun p => w p.1 p.2) := by
  classical
  obtain ⟨H, sub, hitsH, minimal⟩ :=
    Erdos77TwoRow.exists_minimal_feasible S (Hits required) hitsS
  let cost (p : Pair old new) : Nat := if p ∈ H then 1 else H.card + 1
  let w (i : Fin old) (j : Fin new) : ℝ := (cost (i, j) : ℝ)
  have positive (i : Fin old) (j : Fin new) : 0 < w i j := by
    have h : 0 < cost (i, j) := by
      by_cases mem : (i, j) ∈ H <;> simp [cost, mem]
    change (0 : ℝ) < (cost (i, j) : ℝ)
    exact_mod_cast h
  refine ⟨H, w, sub, hitsH, ?_, positive,
    Erdos77TwoRow.complete_paint_represents_costs old new kept color triangleFree w positive, ?_⟩
  · intro C hC inH
    exact safeS C hC (inH.trans sub)
  · intro T hitsT different
    have strict := Erdos77HitterIsolation.unique_min_of_penalty H (Hits required) minimal cost
      (fun x hx => by simp [cost, hx]) (fun x hx => by simp [cost, hx]) T hitsT different
    have strictReal : (↑(H.sum cost) : ℝ) < ↑(T.sum cost) := by exact_mod_cast strict
    simpa only [w, Nat.cast_sum] using strictReal

#print axioms isolate_safe_minimum

end Erdos77TriangleIsolation
