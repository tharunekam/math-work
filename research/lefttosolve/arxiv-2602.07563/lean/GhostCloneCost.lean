import GhostPhysical

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostCloneCost

open WastlundGhostPhysical WastlundGhostDeletion

variable {R C K : Type*} [DecidableEq R] [DecidableEq C] [Fintype K]

def allowed (S : Set C) (r : R ⊕ C) (c : C) : Prop :=
  ∀ j, r = Sum.inr j → j=c ∧ j∈S

def cost (w : R → C → ℝ) (x : C → ℝ) (S : Set C) (B : ℝ) (r : R ⊕ C) (c : C) : ℝ := by
  classical
  exact if allowed S r c then (physical r c).1.elim (x c) (fun y => w y c) else B+1

theorem physicalScore (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (h : ∀ i, allowed S (r i) (c i)) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ i, cost w x S B (r i) (c i)) = amount w x (edges r c) := by
  classical
  rw [price]
  exact Finset.sum_congr rfl (fun i _ => by simp [cost,h i])

theorem penaltyExceeds (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) (bad : ¬ ∀ i, allowed S (r i) (c i)) :
    B < ∑ i, cost w x S B (r i) (c i) := by
  classical
  push_neg at bad
  obtain ⟨i,hi⟩ := bad
  have nonneg (j : K) : 0 ≤ cost w x S B (r j) (c j) := by
    unfold cost
    split
    · cases hr : r j with
      | inl a => simpa [physical,hr] using hw a (c j)
      | inr d => simpa [physical,hr] using hx (c j)
    · linarith
  have he := Finset.single_le_sum (f := fun j : K => cost w x S B (r j) (c j))
    (fun j _ => nonneg j) (Finset.mem_univ i)
  have hc : cost w x S B (r i) (c i) = B+1 := by simp [cost,hi]
  rw [hc] at he
  linarith

theorem respectsEnabled (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (h : ∀ i, allowed S (r i) (c i)) :
    respects r c ∧ enabled S (edges r c) := by
  classical
  refine ⟨fun i j e => (h i j e).1,?_⟩
  intro j hj
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
  have hcol : c i = j := congrArg Prod.snd he
  cases hr : r i with
  | inl a =>
    have hrow := congrArg Prod.fst he
    simp [physical,hr] at hrow
  | inr d =>
    have h := h i d hr
    exact (h.1.trans hcol) ▸ h.2

/-- A sufficiently cheap minimizer of the unrestricted cloned board is
physical, legal, and enabled. Its cloned cost is its original edge cost. -/
theorem decodeBelow (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) (hle : (∑ i, cost w x S B (r i) (c i)) ≤ B) :
    WastlundGhostEdge.Legal (edges r c) ∧ enabled S (edges r c) ∧
      (∑ i, cost w x S B (r i) (c i)) = amount w x (edges r c) := by
  have ha : ∀ i, allowed S (r i) (c i) := by
    by_contra hn
    exact (not_lt_of_ge hle) (penaltyExceeds S r c w x B hB hw hx hn)
  have he := respectsEnabled S r c ha
  exact ⟨edges_legal r c he.1,he.2,physicalScore S r c ha w x B⟩

end WastlundGhostCloneCost
