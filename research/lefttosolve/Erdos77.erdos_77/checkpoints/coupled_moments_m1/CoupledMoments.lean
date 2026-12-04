import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite common-neighborhood moments for Erdős 77

Exact double counts and the coupled degree-moment inequality used in
`strategy.md`. These lemmas do not assert a limit for Ramsey numbers.
-/

open scoped BigOperators

namespace Erdos77Moments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common neighbors of a tuple, with repeated coordinates allowed. -/
def commonTuple (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (t : Fin q → V) : Finset V :=
  Finset.univ.filter (fun v => ∀ i, G.Adj (t i) v)

/-- The common neighbors of a finite vertex set. -/
def commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∀ u ∈ S, G.Adj u v)

omit [DecidableEq V] in
@[simp] theorem mem_commonTuple (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (t : Fin q → V) (v : V) :
    v ∈ commonTuple G t ↔ ∀ i, G.Adj (t i) v := by
  simp [commonTuple]

@[simp] theorem mem_commonFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    v ∈ commonFinset G S ↔ ∀ u ∈ S, G.Adj u v := by
  simp [commonFinset]

/-- The number of ordered `q`-tuples drawn from a finite set. -/
theorem card_tuples_mem (S : Finset V) (q : ℕ) :
    ((Finset.univ : Finset (Fin q → V)).filter (fun t => ∀ i, t i ∈ S)).card =
      S.card ^ q := by
  let e : {t : Fin q → V // ∀ i, t i ∈ S} ≃ (Fin q → S) :=
    { toFun := fun t i => ⟨t.1 i, t.2 i⟩
      invFun := fun t => ⟨fun i => (t i).1, fun i => (t i).2⟩
      left_inv := fun t => by rfl
      right_inv := fun t => by rfl }
  calc
    _ = Fintype.card {t : Fin q → V // ∀ i, t i ∈ S} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin q → S) := Fintype.card_congr e
    _ = S.card ^ q := by simp

/-- Finite incidence counting, with the two sides interchanged. -/
theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [DecidableRel P] :
    (∑ a ∈ s, (t.filter (P a)).card) =
      ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem subset_commonTuple_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (t : Fin q → V) (S : Finset V) :
    S ⊆ commonTuple G t ↔ ∀ i, t i ∈ commonFinset G S := by
  simp only [Finset.subset_iff, mem_commonTuple, mem_commonFinset]
  constructor
  · intro h i u hu
    exact (h hu i).symm
  · intro h u hu i
    exact (h i u hu).symm

/-- Exact first common-neighborhood moment over all ordered tuples. -/
theorem sum_commonTuple_card (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    (∑ t : Fin q → V, (commonTuple G t).card) =
      ∑ v : V, G.degree v ^ q := by
  unfold commonTuple
  rw [sum_card_filter_swap]
  apply Finset.sum_congr rfl
  intro v hv
  have hfilter :
      ((Finset.univ : Finset (Fin q → V)).filter (fun t => ∀ i, G.Adj (t i) v)) =
      Finset.univ.filter (fun t : Fin q → V => ∀ i, t i ∈ G.neighborFinset v) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact forall_congr' (fun i => G.adj_comm (t i) v)
  rw [hfilter, card_tuples_mem, SimpleGraph.card_neighborFinset_eq_degree]

/-- Exact clique-family moment. The family may be any finite collection of vertex sets. -/
theorem sum_family_in_commonTuple (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (F : Finset (Finset V)) :
    (∑ t : Fin q → V, (F.filter (fun S => S ⊆ commonTuple G t)).card) =
      ∑ S ∈ F, (commonFinset G S).card ^ q := by
  rw [sum_card_filter_swap]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [subset_commonTuple_iff]
  exact card_tuples_mem (commonFinset G S) q

/-- The two color degrees sum to the number of other vertices. -/
theorem degree_add_compl_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v + Gᶜ.degree v = Fintype.card V - 1 := by
  rw [G.degree_compl]
  exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v))

/-- Coupled degree convexity in an integer form, without divisions. -/
theorem coupled_degree_moment (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) * (∑ v : V, (G.degree v ^ q + Gᶜ.degree v ^ q)) := by
  calc
    _ = ∑ _v : V, (Fintype.card V - 1) ^ q := by simp
    _ ≤ ∑ v : V, 2 ^ (q - 1) * (G.degree v ^ q + Gᶜ.degree v ^ q) := by
      apply Finset.sum_le_sum
      intro v hv
      have h := add_pow_le (Nat.zero_le (G.degree v)) (Nat.zero_le (Gᶜ.degree v)) q
      rwa [degree_add_compl_degree] at h
    _ = _ := by rw [Finset.mul_sum]

#print axioms card_tuples_mem
#print axioms sum_commonTuple_card
#print axioms sum_family_in_commonTuple
#print axioms coupled_degree_moment

end Erdos77Moments
