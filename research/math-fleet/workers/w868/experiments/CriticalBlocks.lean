import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

namespace W868.CriticalBlocks

open SimpleGraph
open scoped BigOperators

variable {V : Type*}

/-- The centre has its own class. Another vertex is classified by its colour
and whether it is a neighbour of the centre. -/
private noncomputable def tag (G : SimpleGraph V) (v : V) (c : V → Fin 4) (x : V) :
    Option (Fin 4 × Bool) := by
  classical
  exact if x = v then none else some (c x, decide (G.Adj v x))

private theorem tag_none (G : SimpleGraph V) (v : V) (c : V → Fin 4) (x : V) :
    tag G v c x = none ↔ x = v := by
  classical
  by_cases h : x = v <;> simp [tag, h]

private theorem tag_some (G : SimpleGraph V) (v : V) (c : V → Fin 4) (x : V)
    (i : Fin 4) (b : Bool) :
    tag G v c x = some (i, b) ↔ x ≠ v ∧ c x = i ∧ (G.Adj v x ↔ b = true) := by
  classical
  by_cases h : x = v
  · subst x
    simp [tag]
  · cases b <;> by_cases e : G.Adj v x <;> simp [tag, h, e]

variable [Fintype V]

/-- The normalized graph data used to choose a finite SAT case. The two
Boolean blocks of each colour may be indexed in arbitrary order. -/
theorem normalize (G : SimpleGraph V) (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y = i) :
    ∃ (size : Option (Fin 4 × Bool) → ℕ)
      (e : (Σ j, Fin (size j)) ≃ V),
      size none = 1 ∧
      (∀ q, e ⟨none, q⟩ = v) ∧
      (∀ i b q, e ⟨some (i, b), q⟩ ≠ v ∧ c (e ⟨some (i, b), q⟩) = i ∧
        (G.Adj v (e ⟨some (i, b), q⟩) ↔ b = true)) ∧
      (∀ i b b' q q', ¬ G.Adj (e ⟨some (i, b), q⟩) (e ⟨some (i, b'), q'⟩)) ∧
      (∀ i, 0 < size (some (i, true))) ∧
      1 + (∑ i : Fin 4, (size (some (i, true)) + size (some (i, false)))) = Fintype.card V ∧
      (∑ i : Fin 4, size (some (i, true))) = Nat.card (G.neighborSet v) ∧
      ∃ perm : Equiv.Perm (Fin 4), Monotone (fun i => toLex
        (size (some (perm i, true)) + size (some (perm i, false)),
          size (some (perm i, true)))) := by
  classical
  let f := tag G v c
  let Fib (j : Option (Fin 4 × Bool)) := {x : V // f x = j}
  let size (j : Option (Fin 4 × Bool)) := Fintype.card (Fib j)
  let idx (j : Option (Fin 4 × Bool)) : Fin (size j) ≃ Fib j := (Fintype.equivFin _).symm
  let e : (Σ j, Fin (size j)) ≃ V :=
    (Equiv.sigmaCongrRight idx).trans (Equiv.sigmaFiberEquiv f)
  have label (j : Option (Fin 4 × Bool)) (q : Fin (size j)) : f (e ⟨j, q⟩) = j :=
    (idx j q).property
  have centre : size none = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨v, (tag_none G v c v).mpr rfl⟩, ?_⟩
    intro y
    exact Subtype.ext ((tag_none G v c y.val).mp y.property)
  have props (i : Fin 4) (b : Bool) (q : Fin (size (some (i, b)))) :=
    (tag_some G v c _ i b).mp (label (some (i, b)) q)
  refine ⟨size, e, centre, fun q => (tag_none G v c _).mp (label none q), props, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b b' q q' edge
    have p := props i b q
    have p' := props i b' q'
    exact off _ _ p.1 p'.1 edge (p.2.1.trans p'.2.1.symm)
  · intro i
    obtain ⟨x, edge, equal⟩ := seen i
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨x, (tag_some G v c x i true).mpr ⟨edge.ne.symm, equal, by simp [edge]⟩⟩⟩
  · have total := Fintype.card_congr e
    simp only [Fintype.card_sigma, Fintype.card_fin] at total
    simpa only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, centre] using total
  · let g (x : G.neighborSet v) : Fin 4 := c x.val
    let neighborFib (i : Fin 4) := {x : G.neighborSet v // g x = i}
    let eqv (i : Fin 4) : neighborFib i ≃ Fib (some (i, true)) := {
      toFun x := ⟨x.val.val, (tag_some G v c _ i true).mpr
        ⟨x.val.property.ne.symm, x.property, ⟨fun _ => rfl, fun _ => x.val.property⟩⟩⟩
      invFun x := by
        have p := (tag_some G v c _ i true).mp x.property
        exact ⟨⟨x.val, p.2.2.mpr rfl⟩, p.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    have eqcard (i : Fin 4) : size (some (i, true)) = Fintype.card (neighborFib i) :=
      (Fintype.card_congr (eqv i)).symm
    have total := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
    simp only [eqcard, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_sigma] using total
  · let profile (i : Fin 4) : ℕ ×ₗ ℕ :=
      toLex (size (some (i, true)) + size (some (i, false)), size (some (i, true)))
    exact ⟨Tuple.sort profile, Tuple.monotone_sort profile⟩

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.normalize
