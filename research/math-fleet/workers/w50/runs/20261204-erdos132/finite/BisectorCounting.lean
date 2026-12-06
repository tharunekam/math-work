import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace Erdos132.BisectorCounting
open Finset
open scoped Classical

def equidistant {α β : Type*} (δ : α → α → β) (x : α) (P : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, δ x a = δ x b

noncomputable def centers {α β : Type*} (δ : α → α → β) (A P : Finset α) : Finset α :=
  A.filter (fun x => equidistant δ x P)

noncomputable def shared {α β : Type*} (δ : α → α → β) (A : Finset α) : Finset (Finset α) :=
  (A.powersetCard 2).filter (fun P => 2 ≤ (centers δ A P).card)

theorem choose_bound (m : ℕ) : 2*m ≤ m.choose 2 + 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases low : m ≤ 1
    · interval_cases m <;> decide
    · have step : (m+1).choose 2 = m + m.choose 2 := by
        rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]
      omega

theorem seventeen {α : Type*} (A : Finset α) (g : α → ℕ)
    (size : A.card=13) (sum : ∑ x ∈ A, g x = 28) :
    17 ≤ ∑ x ∈ A, (g x).choose 2 := by
  have h := Finset.sum_le_sum (s:=A) (fun x _ => choose_bound (g x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,sum,Finset.sum_const,size] at h
  omega

/-- Count unordered equal-label neighbor pairs by choosing the center, then
by choosing the two endpoints. A pair has at most one label at a fixed center. -/
theorem double_count {α β : Type*} (δ : α → α → β) (A : Finset α) (H : Finset β)
    (N : α → β → Finset α)
    (labels : ∀ x ∈ A, ∀ d ∈ H, ∀ y ∈ N x d, y ∈ A ∧ δ x y=d) :
    (∑ d ∈ H, ∑ x ∈ A, (N x d).card.choose 2) ≤
      ∑ P ∈ A.powersetCard 2, (centers δ A P).card := by
  classical
  have at_x (x : α) (hx : x ∈ A) : (∑ d ∈ H, (N x d).card.choose 2) ≤
      ((A.powersetCard 2).filter (fun P => equidistant δ x P)).card := by
    let T (d : β) := (N x d).powersetCard 2
    have dis : (H : Set β).PairwiseDisjoint T := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro P Pi Pj
      obtain ⟨pi,card⟩ := mem_powersetCard.mp Pi
      obtain ⟨pj,_⟩ := mem_powersetCard.mp Pj
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < P.card by omega)
      exact ne ((labels x hx i hi y (pi hy)).2.symm.trans (labels x hx j hj y (pj hy)).2)
    have inclusion : H.biUnion T ⊆ (A.powersetCard 2).filter (fun P => equidistant δ x P) := by
      intro P hP
      obtain ⟨d,hd,hdP⟩ := mem_biUnion.mp hP
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hdP
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card⟩,?_⟩
      · exact fun y hy => (labels x hx d hd y (sub hy)).1
      · intro a ha b hb
        exact (labels x hx d hd a (sub ha)).2.trans (labels x hx d hd b (sub hb)).2.symm
    calc
      _ = ∑ d ∈ H, (T d).card := by simp [T,card_powersetCard]
      _ = (H.biUnion T).card := (card_biUnion dis).symm
      _ ≤ _ := card_le_card inclusion
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ x ∈ A, ((A.powersetCard 2).filter (fun P => equidistant δ x P)).card :=
      Finset.sum_le_sum at_x
    _ = _ := by
      simp only [centers,Finset.card_eq_sum_ones,Finset.sum_filter]
      rw [Finset.sum_comm]

theorem mass {α β : Type*} (δ : α → α → β) (A : Finset α) (H : Finset β)
    (N : α → β → Finset α) (size : A.card=13) (five : H.card=5)
    (incidences : ∀ d ∈ H, ∑ x ∈ A, (N x d).card=28)
    (labels : ∀ x ∈ A, ∀ d ∈ H, ∀ y ∈ N x d, y ∈ A ∧ δ x y=d) :
    85 ≤ ∑ P ∈ A.powersetCard 2, (centers δ A P).card := by
  have lower := Finset.sum_le_sum (s:=H) (fun d hd =>
    seventeen A (fun x => (N x d).card) size (incidences d hd))
  have cap := double_count δ A H N labels
  rw [Finset.sum_const,five] at lower
  exact (show 85 ≤ _ from lower).trans cap

theorem excess {α β : Type*} (δ : α → α → β) (A : Finset α) (size : A.card=13)
    (mass : 85 ≤ ∑ P ∈ A.powersetCard 2, (centers δ A P).card) :
    7 ≤ ∑ P ∈ A.powersetCard 2, ((centers δ A P).card-1) := by
  have le := Finset.sum_le_sum (s:=A.powersetCard 2) (fun P _ =>
    show (centers δ A P).card ≤ 1+((centers δ A P).card-1) by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,card_powersetCard,size] at le
  norm_num at le
  omega

theorem shared_bound {α β : Type*} (δ : α → α → β) (A : Finset α) (size : A.card=13)
    (mass : 85 ≤ ∑ P ∈ A.powersetCard 2, (centers δ A P).card) (L : ℕ)
    (cap : ∀ P ∈ A.powersetCard 2, (centers δ A P).card ≤ L) :
    7 ≤ (shared δ A).card * (L-1) := by
  classical
  have le := Finset.sum_le_sum (s:=A.powersetCard 2) (fun P hP =>
    show (centers δ A P).card-1 ≤ (if 2 ≤ (centers δ A P).card then L-1 else 0) by
      have h := cap P hP
      split <;> omega)
  have eq : (∑ P ∈ A.powersetCard 2, if 2 ≤ (centers δ A P).card then L-1 else 0) =
      (shared δ A).card*(L-1) := by
    rw [←Finset.sum_filter]
    simp [shared]
  exact (excess δ A size mass).trans (le.trans_eq eq)

end Erdos132.BisectorCounting
#print axioms Erdos132.BisectorCounting.double_count
#print axioms Erdos132.BisectorCounting.mass
#print axioms Erdos132.BisectorCounting.shared_bound
