import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace W38.SpatialQuartic

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem sum_square (x : E → ℝ) :
    (∑ e, x e) ^ 2 = ∑ e, ∑ f, x e * x f := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum]

theorem incidence_quadratic_identity (A : V → E → ℝ) (x : E → ℝ) :
    (∑ e, x e) ^ 2 - (∑ v, (∑ e, A v e * x e) ^ 2) + (∑ e, x e ^ 2) =
      ∑ e, ∑ f,
        (1 - (∑ v, A v e * A v f) + (if e = f then (1 : ℝ) else 0)) *
          x e * x f := by
  classical
  have hrow :
      (∑ v, (∑ e, A v e * x e) ^ 2) =
        ∑ e, ∑ f, (∑ v, A v e * A v f) * x e * x f := by
    simp_rw [sum_square]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    ring
  have hdiag :
      (∑ e, ∑ f, (if e = f then (1 : ℝ) else 0) * x e * x f) =
        ∑ e, x e ^ 2 := by
    simp [ite_mul, pow_two]
  rw [sum_square, hrow]
  symm
  calc
    _ = (∑ e, ∑ f, x e * x f) -
        (∑ e, ∑ f, (∑ v, A v e * A v f) * x e * x f) +
        (∑ e, ∑ f, (if e = f then (1 : ℝ) else 0) * x e * x f) := by
      simp only [add_mul, sub_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    _ = _ := by rw [hdiag]

omit [Fintype V] in
theorem pair_inter_card [DecidableEq V] (s t : Finset V)
    (hs : s.card = 2) (ht : t.card = 2) :
    (s ∩ t).card = if s = t then 2 else if Disjoint s t then 0 else 1 := by
  classical
  by_cases hst : s = t
  · subst t
    simp [hs]
  · by_cases hd : Disjoint s t
    · simp [hst, hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
    · simp only [hst, if_false, hd]
      have hle : (s ∩ t).card ≤ 2 := by
        calc
          _ ≤ s.card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := hs
      have hne₂ : (s ∩ t).card ≠ 2 := by
        intro h
        have his : s ∩ t = s :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hit : s ∩ t = t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hst (his.symm.trans hit)
      have hne₀ : (s ∩ t).card ≠ 0 := by
        intro h
        apply hd
        refine Finset.disjoint_left.mpr ?_
        intro v hv hv'
        have hm : v ∈ s ∩ t := Finset.mem_inter.mpr ⟨hv, hv'⟩
        rw [Finset.card_eq_zero.mp h] at hm
        simp at hm
      omega

omit [Fintype E] in
theorem incidence_pair_overlap [DecidableEq V] (edge : E → Finset V)
    (hinj : Function.Injective edge) (hcard : ∀ e, (edge e).card = 2)
    (e f : E) :
    (∑ v, (if v ∈ edge e then (1 : ℝ) else 0) *
      (if v ∈ edge f then (1 : ℝ) else 0)) =
        if e = f then 2 else if Disjoint (edge e) (edge f) then 0 else 1 := by
  classical
  have hsum :
      (∑ v, (if v ∈ edge e then (1 : ℝ) else 0) *
        (if v ∈ edge f then (1 : ℝ) else 0)) = ((edge e ∩ edge f).card : ℝ) := by
    calc
      _ = ∑ v, if v ∈ edge e ∩ edge f then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases he : v ∈ edge e <;> by_cases hf : v ∈ edge f <;> simp [he, hf]
      _ = _ := by
        rw [Finset.sum_ite_mem_eq]
        simp
  rw [hsum, pair_inter_card (edge e) (edge f) (hcard e) (hcard f)]
  by_cases hef : e = f
  · subst f
    simp
  · have hne : edge e ≠ edge f := fun h => hef (hinj h)
    by_cases hd : Disjoint (edge e) (edge f) <;> simp [hef, hne, hd]

theorem two_uniform_edge_disjoint_gram_identity [DecidableEq V]
    (edge : E → Finset V) (hinj : Function.Injective edge)
    (hcard : ∀ e, (edge e).card = 2) (x : E → ℝ) :
    (∑ e, x e) ^ 2 -
        (∑ v, (∑ e, (if v ∈ edge e then (1 : ℝ) else 0) * x e) ^ 2) +
        (∑ e, x e ^ 2) =
      ∑ e, ∑ f, if Disjoint (edge e) (edge f) then x e * x f else 0 := by
  classical
  rw [incidence_quadratic_identity]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  rw [incidence_pair_overlap edge hinj hcard e f]
  by_cases hef : e = f
  · subst f
    have hn : ¬ Disjoint (edge e) (edge e) := by
      intro hd
      have hzero := congrArg Finset.card (Finset.disjoint_iff_inter_eq_empty.mp hd)
      have hc := hcard e
      simp only [Finset.inter_self, Finset.card_empty] at hzero
      omega
    simp only [if_neg hn, ite_true]
    ring
  · by_cases hd : Disjoint (edge e) (edge f) <;> simp [hef, hd]

theorem four_phase_pair_frame (x y z : ℝ) :
    x ^ 2 + y ^ 2 + ((x + y - z) / 2) ^ 2 + ((x + y + z) / 2) ^ 2 =
      (x + y) ^ 2 + ((x - y) ^ 2 + z ^ 2) / 2 := by
  ring

end W38.SpatialQuartic
