import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

private structure Prefix (V : Type u) (U : Set V) where
  tip : U
  visited : Finset V
  tip_mem : tip.val ∈ visited

/-- When every vertex has infinitely many remaining neighbours inside a nonempty set,
one can start at any chosen vertex and extend a self-avoiding path forever. -/
theorem ray_inside_of_infinite_neighbors {V : Type u} (G : SimpleGraph V)
    (U : Set V) (v : U) (h : ∀ x ∈ U, (U ∩ G.neighborSet x).Infinite) :
    ∃ f : ℕ → V, f 0 = v.val ∧ (∀ n, f n ∈ U) ∧
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)) := by
  classical
  let next (s : Prefix V U) := ((h s.tip.val s.tip.property).exists_notMem_finset s.visited).choose
  have spec (s : Prefix V U) : next s ∈ U ∩ G.neighborSet s.tip.val ∧ next s ∉ s.visited :=
    ((h s.tip.val s.tip.property).exists_notMem_finset s.visited).choose_spec
  let extend (s : Prefix V U) : Prefix V U :=
    ⟨⟨next s, (spec s).1.1⟩, insert (next s) s.visited, Finset.mem_insert_self _ _⟩
  let state : ℕ → Prefix V U := Nat.rec ⟨v, {v.val}, Finset.mem_singleton_self _⟩
    (fun _ s => extend s)
  have step (n : ℕ) : state (n + 1) = extend (state n) := rfl
  have mono : Monotone (fun n => (state n).visited) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [step]
    exact Finset.subset_insert _ _
  have apart (i j : ℕ) (hij : i < j) : (state i).tip.val ≠ (state j).tip.val := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt i.zero_le hij))
    have hold := mono (Nat.le_of_lt_succ hij) (state i).tip_mem
    have hfresh := (spec (state j)).2
    intro heq
    exact hfresh (heq ▸ hold)
  refine ⟨fun n => (state n).tip.val, rfl, fun n => (state n).tip.property, ?_, ?_⟩
  · intro i j e
    rcases lt_trichotomy i j with less | equal | greater
    · exact (apart i j less e).elim
    · exact equal
    · exact (apart j i greater e.symm).elim
  · intro n
    exact (spec (state n)).1.2

/-- In every nonempty induced part of a rayless graph one may remove a vertex
together with only finitely many neighbours that still belong to that part. -/
theorem finite_neighbors_in_every_part {V : Type u} (G : SimpleGraph V)
    (hr : ¬ HasRay G) (U : Set V) (hne : U.Nonempty) :
    ∃ v ∈ U, (U ∩ G.neighborSet v).Finite := by
  classical
  by_contra! h
  obtain ⟨v, hv⟩ := hne
  obtain ⟨f, _, _, hi, ha⟩ := ray_inside_of_infinite_neighbors G U ⟨v, hv⟩ (by
    intro x hx
    exact h x hx)
  exact hr ⟨f, hi, ha⟩

end OrdinalRay

#print axioms OrdinalRay.ray_inside_of_infinite_neighbors
#print axioms OrdinalRay.finite_neighbors_in_every_part
