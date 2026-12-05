import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1

open scoped BigOperators
open Finset

namespace VegaBox

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def orderedEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if G.Adj i j then x i * x j else 0

noncomputable def fractional (w x : V → ℝ) : Finset V :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < w i

/-- Every point of a fixed-mass box admits an endpoint with no larger ordered graph energy.
Only one coordinate can be strictly between zero and its own capacity. -/
theorem exists_endpoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ w i) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i, t i) = (∑ i, s i) ∧ orderedEnergy G t ≤ orderedEnergy G s ∧
      (fractional w t).card ≤ 1 := by
  suffices iter : ∀ n : ℕ, ∀ g : V → ℝ,
      (fractional w g).card ≤ n → (∀ i, 0 ≤ g i ∧ g i ≤ w i) →
      (∑ i, g i) = (∑ i, s i) → orderedEnergy G g ≤ orderedEnergy G s →
      ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = (∑ i, s i) ∧
        orderedEnergy G t ≤ orderedEnergy G s ∧ (fractional w t).card ≤ 1 from
    iter _ s le_rfl hs rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro g hcount hg hm he
    exact ⟨g, hg, hm, he, hcount.trans (by decide)⟩
  | succ n ih =>
    intro g hcount hg hm he
    let F := fractional w g
    by_cases done : F.card ≤ 1
    · exact ⟨g, hg, hm, he, done⟩
    have two : 1 < F.card := lt_of_not_ge done
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp two
    let d (i : V) : ℝ := ∑ j, if G.Adj i j then g j else 0
    obtain ⟨u, v, hu, hv, huv, hdeg⟩ :
        ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧ d u ≤ d v := by
      rcases le_total (d a) (d b) with h | h
      · exact ⟨a, b, ha, hb, hab, h⟩
      · exact ⟨b, a, hb, ha, hab.symm, h⟩
    have hu' : 0 < g u ∧ g u < w u := (Finset.mem_filter.mp hu).2
    have hv' : 0 < g v ∧ g v < w v := (Finset.mem_filter.mp hv).2
    let q := min (w u - g u) (g v)
    have hq : 0 < q := lt_min (sub_pos.mpr hu'.2) hv'.1
    have hqu : q ≤ w u - g u := min_le_left _ _
    have hqv : q ≤ g v := min_le_right _ _
    let g' : V → ℝ := fun i => if i = u then g u + q else if i = v then g v - q else g i
    have hbox : ∀ i, 0 ≤ g' i ∧ g' i ≤ w i := by
      intro i
      by_cases h : i = u
      · subst i
        simp only [g', ite_true]
        exact ⟨add_nonneg (hg u).1 hq.le, by linarith⟩
      · by_cases h' : i = v
        · subst i
          simp only [g', if_neg h, ite_true]
          exact ⟨sub_nonneg.mpr hqv, (sub_le_self _ hq.le).trans (hg v).2⟩
        · simpa only [g', if_neg h, if_neg h'] using hg i
    have hmass : (∑ i, g' i) = (∑ i, g i) := by
      have diff : (∑ i, (g' i - g i)) = 0 := by
        have support : (∑ i, (g' i - g i)) = ∑ i ∈ ({u, v} : Finset V), (g' i - g i) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp only [g', if_neg hi.1, if_neg hi.2, sub_self]
        rw [support, Finset.sum_pair huv]
        simp only [g', ite_true, if_neg huv.symm]
        ring
      rw [Finset.sum_sub_distrib] at diff
      exact sub_eq_zero.mp diff
    have henergy : orderedEnergy G g' ≤ orderedEnergy G g :=
      OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.quad_shift_le G g u v huv q hq.le hdeg
    have decrease : fractional w g' ⊂ F := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hinted : 0 < g' i ∧ g' i < w i := (Finset.mem_filter.mp hi).2
        by_cases h : i = u
        · simpa only [h] using hu
        · by_cases h' : i = v
          · simpa only [h'] using hv
          · simp only [g', if_neg h, if_neg h'] at hinted
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinted⟩
      · intro eqF
        rcases min_cases (w u - g u) (g v) with ⟨hq', _⟩ | ⟨hq', _⟩
        · have hmem : u ∈ fractional w g' := eqF.symm ▸ hu
          have hlt : g' u < w u := (Finset.mem_filter.mp hmem).2.2
          simp only [g', ite_true] at hlt
          change q = w u - g u at hq'
          linarith
        · have hmem : v ∈ fractional w g' := eqF.symm ▸ hv
          have hpos : 0 < g' v := (Finset.mem_filter.mp hmem).2.1
          simp only [g', if_neg huv.symm, ite_true] at hpos
          change q = g v at hq'
          linarith
    have hsmall : (fractional w g').card < (fractional w g).card := Finset.card_lt_card decrease
    exact ih g' (by omega) hbox (hmass.trans hm) (henergy.trans he)

/-- A lower bound checked on all fixed-mass endpoints holds throughout the same box. -/
theorem lower_bound_of_endpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (m K : ℝ)
    (hend : ∀ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) →
      (∑ i, t i) = m → (fractional w t).card ≤ 1 → K ≤ orderedEnergy G t)
    (s : V → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ w i) (hm : (∑ i, s i) = m) :
    K ≤ orderedEnergy G s := by
  obtain ⟨t, ht, hmass, he, hf⟩ := exists_endpoint G w s hs
  exact (hend t ht (hmass.trans hm) hf).trans he

end VegaBox

#print axioms VegaBox.exists_endpoint
#print axioms VegaBox.lower_bound_of_endpoints
