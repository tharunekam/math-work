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

/-- The degree lower bound expressed as the combined tuple-neighborhood count. -/
theorem coupled_commonTuple_moment (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) * (∑ t : Fin q → V,
        ((commonTuple G t).card + (commonTuple Gᶜ t).card)) := by
  rw [Finset.sum_add_distrib, sum_commonTuple_card, sum_commonTuple_card,
    ← Finset.sum_add_distrib]
  exact coupled_degree_moment G q

/-- A uniform common-neighborhood bound controls the exact family moment. -/
theorem family_moment_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (q B : ℕ) (F : Finset (Finset V))
    (hB : ∀ S ∈ F, (commonFinset G S).card ≤ B) :
    (∑ S ∈ F, (commonFinset G S).card ^ q) ≤ F.card * B ^ q := by
  calc
    _ ≤ ∑ _S ∈ F, B ^ q := by
      exact Finset.sum_le_sum (fun S hS => Nat.pow_le_pow_left (hB S hS) q)
    _ = _ := by simp

/-- Sum a finite deletion estimate over all common-neighborhood tuples. -/
theorem sum_commonTuple_le_of_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (q A B : ℕ) (F : Finset (Finset V))
    (hdelete : ∀ t : Fin q → V,
      (commonTuple G t).card ≤ A + (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (hB : ∀ S ∈ F, (commonFinset G S).card ≤ B) :
    (∑ t : Fin q → V, (commonTuple G t).card) ≤
      A * Fintype.card V ^ q + F.card * B ^ q := by
  calc
    _ ≤ ∑ t : Fin q → V,
        (A + (F.filter (fun S => S ⊆ commonTuple G t)).card) := by
      exact Finset.sum_le_sum (fun t _ => hdelete t)
    _ = A * Fintype.card V ^ q + ∑ S ∈ F, (commonFinset G S).card ^ q := by
      rw [Finset.sum_add_distrib, sum_family_in_commonTuple]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (family_moment_le_card_mul G q B F hB) _

/-- The integer `p=1` coupled Ramsey moment bound, from finite deletion estimates.

The families represent cliques of each color, but the theorem only needs the
displayed deletion and common-neighborhood hypotheses. -/
theorem coupled_moment_of_deletion (G : SimpleGraph V) [DecidableRel G.Adj]
    (q A B : ℕ) (F H : Finset (Finset V))
    (hred : ∀ t : Fin q → V,
      (commonTuple G t).card ≤ A + (F.filter (fun S => S ⊆ commonTuple G t)).card)
    (hblue : ∀ t : Fin q → V,
      (commonTuple Gᶜ t).card ≤ A + (H.filter (fun S => S ⊆ commonTuple Gᶜ t)).card)
    (hFred : ∀ S ∈ F, (commonFinset G S).card ≤ B)
    (hHblue : ∀ S ∈ H, (commonFinset Gᶜ S).card ≤ B) :
    Fintype.card V * (Fintype.card V - 1) ^ q ≤
      2 ^ (q - 1) *
        (2 * A * Fintype.card V ^ q + (F.card + H.card) * B ^ q) := by
  have hr := sum_commonTuple_le_of_deletion G q A B F hred hFred
  have hb := sum_commonTuple_le_of_deletion Gᶜ q A B H hblue hHblue
  have hsum :
      (∑ t : Fin q → V, ((commonTuple G t).card + (commonTuple Gᶜ t).card)) ≤
      2 * A * Fintype.card V ^ q + (F.card + H.card) * B ^ q := by
    rw [Finset.sum_add_distrib]
    calc
      _ ≤ (A * Fintype.card V ^ q + F.card * B ^ q) +
          (A * Fintype.card V ^ q + H.card * B ^ q) := Nat.add_le_add hr hb
      _ = _ := by
        rw [two_mul, Nat.add_mul, Nat.add_mul]
        ac_rfl
  exact (coupled_commonTuple_moment G q).trans (Nat.mul_le_mul_left _ hsum)

#print axioms card_tuples_mem
#print axioms sum_commonTuple_card
#print axioms sum_family_in_commonTuple
#print axioms coupled_degree_moment
#print axioms coupled_moment_of_deletion

end Erdos77Moments
