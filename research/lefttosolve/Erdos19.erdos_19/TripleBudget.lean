import Mathlib

open Finset

namespace Erdos19Packing

/-- Every color witnesses each of three predicates. A point witnessing all
three consumes one more unit of the pair budget than its contribution to the
three single-predicate counts. -/
theorem three_color_witness_triple_budget {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset α) (c : α → Fin n) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (pHits : ∀ i, ∃ a ∈ S, c a = i ∧ P a)
    (qHits : ∀ i, ∃ a ∈ S, c a = i ∧ Q a)
    (rHits : ∀ i, ∃ a ∈ S, c a = i ∧ R a) :
    3 * n + (S.filter (fun a => P a ∧ Q a ∧ R a)).card ≤
      S.card + (S.filter (fun a => P a ∧ Q a)).card +
      (S.filter (fun a => P a ∧ R a)).card + (S.filter (fun a => Q a ∧ R a)).card := by
  classical
  have lower (V : α → Prop) [DecidablePred V]
      (hit : ∀ i, ∃ a ∈ S, c a = i ∧ V a) : n ≤ (S.filter V).card := by
    have cover : (univ : Finset (Fin n)) ⊆ (S.filter V).image c := by
      intro i hi
      obtain ⟨a, ha, eqn, va⟩ := hit i
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, va⟩, eqn⟩
    simpa only [card_univ, Fintype.card_fin] using (card_le_card cover).trans card_image_le
  have count (V : α → Prop) [DecidablePred V] :
      (∑ a ∈ S, if V a then (1 : ℕ) else 0) = (S.filter V).card := by
    rw [← sum_filter]
    simp
  have units : (∑ _a ∈ S, (1 : ℕ)) = S.card := by simp
  have point (a : α) :
      (if P a then 1 else 0) + (if Q a then 1 else 0) + (if R a then 1 else 0) +
          (if P a ∧ Q a ∧ R a then 1 else 0) ≤
        (1 : ℕ) + (if P a ∧ Q a then 1 else 0) + (if P a ∧ R a then 1 else 0) +
          (if Q a ∧ R a then 1 else 0) := by
    by_cases p : P a <;> by_cases q : Q a <;> by_cases r : R a <;> simp [p, q, r]
  have pooled := sum_le_sum (s := S) (fun a _ => point a)
  simp only [sum_add_distrib, units] at pooled
  rw [count P, count Q, count R, count (fun a => P a ∧ Q a ∧ R a),
    count (fun a => P a ∧ Q a), count (fun a => P a ∧ R a),
    count (fun a => Q a ∧ R a)] at pooled
  have hp := lower P pHits
  have hq := lower Q qHits
  have hr := lower R rHits
  omega

end Erdos19Packing
