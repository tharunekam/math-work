import RationalThinning
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77RationalThinning

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- First moment of the number of retained ground points. -/
theorem total_selected {q : ℕ} (w : α → ℕ) (valid : ∀ v, w v ≤ q) :
    (∑ x : α → Fin q, (selected w x).card) =
      (∑ v, w v)*q^(Fintype.card α-1) := by
  classical
  calc
    _ = ∑ v : α, (univ.filter (fun x : α → Fin q => (x v).val < w v)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ)
        (fun x v => (x v).val < w v)
    _ = ∑ v : α, w v*q^(Fintype.card α-1) := by
      apply sum_congr rfl
      intro v _
      simpa [selected] using assignments_containing w valid ({v} : Finset α)
    _ = _ := (sum_mul _ _ _).symm

/-- First moment for the complete family of forbidden t-sets. -/
theorem total_violations {q t : ℕ} (w : α → ℕ) (valid : ∀ v, w v ≤ q)
    (F : Finset (Finset α)) (uniform : ∀ E ∈ F, E.card = t) :
    (∑ x : α → Fin q, (F.filter (fun E => E ⊆ selected w x)).card) =
      (∑ E ∈ F, ∏ v ∈ E, w v)*q^(Fintype.card α-t) := by
  classical
  calc
    _ = ∑ E ∈ F, (univ.filter (fun x : α → Fin q => E ⊆ selected w x)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := F)
        (fun x E => E ⊆ selected w x)
    _ = ∑ E ∈ F, (∏ v ∈ E, w v)*q^(Fintype.card α-t) := by
      apply sum_congr rfl
      intro E hE
      rw [assignments_containing w valid, uniform E hE]
    _ = _ := (sum_mul _ _ _).symm

/-- The exact fractional alteration certificate after clearing all
denominators. The recovered subset has distinct ground points. -/
theorem weighted_avoiding_set {q t m : ℕ} (qp : 0 < q) (tp : 0 < t) (tn : t ≤ Fintype.card α)
    (w : α → ℕ) (valid : ∀ v, w v ≤ q) (F : Finset (Finset α))
    (uniform : ∀ E ∈ F, E.card = t)
    (budget : m*q^t+(∑ E ∈ F, ∏ v ∈ E, w v) ≤ (∑ v, w v)*q^(t-1)) :
    ∃ S : Finset α, m ≤ S.card ∧ ∀ E ∈ F, ¬ E ⊆ S := by
  classical
  let n := Fintype.card α
  have source : q^t*q^(n-t) = q^n := by
    rw [← pow_add]
    congr 1
    dsimp [n]
    omega
  have lower : q^(t-1)*q^(n-t) = q^(n-1) := by
    rw [← pow_add]
    congr 1
    dsimp [n]
    omega
  have covering : m*q^n + (∑ E ∈ F, ∏ v ∈ E, w v)*q^(n-t) ≤ (∑ v, w v)*q^(n-1) := by
    have h := Nat.mul_le_mul_right (q^(n-t)) budget
    rw [add_mul, Nat.mul_assoc, source, Nat.mul_assoc, lower] at h
    exact h
  haveI : Nonempty (α → Fin q) := ⟨fun _ => ⟨0,qp⟩⟩
  obtain ⟨x, good⟩ : ∃ x : α → Fin q,
      m + (F.filter (fun E => E ⊆ selected w x)).card ≤ (selected w x).card := by
    by_contra! many
    have total := sum_lt_sum_of_nonempty (s := (univ : Finset (α → Fin q))) univ_nonempty
      (fun x _ => many x)
    rw [total_selected w valid, sum_add_distrib, total_violations w valid F uniform] at total
    have bad : (∑ v, w v)*q^(n-1) < m*q^n+(∑ E ∈ F, ∏ v ∈ E, w v)*q^(n-t) := by
      simpa [n,Nat.mul_comm m] using total
    exact bad.not_ge covering
  let bad := F.filter (fun E => E ⊆ selected w x)
  obtain ⟨S, sub, clean, card⟩ := Erdos77Deletion.exists_subset_avoiding_family (selected w x) bad (by
    intro E hE
    exact card_pos.mp ((uniform E (mem_filter.mp hE).1) ▸ tp))
  refine ⟨S, ?_, ?_⟩
  · change (selected w x).card ≤ S.card + (F.filter (fun E => E ⊆ selected w x)).card at card
    omega
  · intro E hE eS
    exact clean E (mem_filter.mpr ⟨hE, eS.trans sub⟩) eS

end Erdos77RationalThinning

#print axioms Erdos77RationalThinning.total_selected
#print axioms Erdos77RationalThinning.total_violations
#print axioms Erdos77RationalThinning.weighted_avoiding_set
