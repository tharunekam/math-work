import Mathlib

namespace MathFleetCapacityProfiles
noncomputable section
open scoped BigOperators

def orderedEnergy {W : Type*} [Fintype W]
    (R : W → W → Prop) [DecidableRel R] (w : W → ℝ) : ℝ :=
  ∑ u : W, ∑ v : W, if R u v then w u*w v else 0

variable {V K : Type*} [Fintype V] [Fintype K]
variable [DecidableEq V] [DecidableEq K]

def groupMass (g : V → K) (w : V → ℝ) (i : K) : ℝ :=
  ∑ v : V, if g v = i then w v else 0

def groupPair (g : V → K) (f : V → V → ℝ) (i j : K) : ℝ :=
  ∑ u : V, if g u = i then
    (∑ v : V, if g v = j then f u v else 0) else 0

theorem sum_fibers (g : V → K) (f : V → ℝ) (H : K → ℝ) :
    (∑ i : K, H i*(∑ v : V, if g v = i then f v else 0)) =
      ∑ v : V, H (g v)*f v := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [mul_ite, mul_zero]
  simp

theorem sum_pair_fibers
    (g : V → K) (f : V → V → ℝ) (H : K → K → ℝ) :
    (∑ i : K, ∑ j : K, H i j*groupPair g f i j) =
      ∑ u : V, ∑ v : V, H (g u) (g v)*f u v := by
  unfold groupPair
  rw [Finset.sum_comm]
  calc
    (∑ j : K, ∑ i : K, H i j*
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
        ∑ j : K, ∑ u : V, H (g u) j*
          (∑ v : V, if g v = j then f u v else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sum_fibers g
        (fun u => ∑ v : V, if g v = j then f u v else 0)
        (fun i => H i j)
    _ = ∑ u : V, ∑ j : K, H (g u) j*
          (∑ v : V, if g v = j then f u v else 0) := Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, H (g u) (g v)*f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_fibers g (f u) (H (g u))

theorem groupMass_nonneg
    (g : V → K) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (i : K) :
    0 ≤ groupMass g w i := by
  unfold groupMass
  apply Finset.sum_nonneg
  intro v hv
  split_ifs <;> simp_all

theorem groupMass_sum (g : V → K) (w : V → ℝ) :
    (∑ i : K, groupMass g w i) = ∑ v : V, w v := by
  simpa only [groupMass, one_mul] using
    sum_fibers g w (fun _ => (1 : ℝ))

theorem groupPair_product (g : V → K) (w : V → ℝ) (i j : K) :
    groupPair g (fun u v => w u*w v) i j =
      groupMass g w i*groupMass g w j := by
  unfold groupPair groupMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  · simp [hi]

theorem groupMass_scale
    (g : V → K) (w : V → ℝ) (t : K → ℝ) (i : K) :
    groupMass g (fun v => w v*t (g v)) i = t i*groupMass g w i := by
  unfold groupMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hi : g v = i
  · simp only [hi, if_true]
    ring
  · simp [hi]

theorem quotient_energy_identity
    (E : K → K → Prop) [DecidableRel E] (g : V → K) (s : V → ℝ) :
    orderedEnergy (fun u v => E (g u) (g v)) s =
      orderedEnergy E (groupMass g s) := by
  have h := sum_pair_fibers g (fun u v => s u*s v)
    (fun i j => if E i j then (1 : ℝ) else 0)
  simp only [groupPair_product, ite_mul, one_mul, zero_mul] at h
  exact h.symm

theorem quotient_energy_bound
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (s : V → ℝ) (hs : ∀ v, 0 ≤ s v)
    (hcover : ∀ u v, R u v → E (g u) (g v)) :
    orderedEnergy R s ≤ orderedEnergy E (groupMass g s) := by
  calc
    orderedEnergy R s ≤ orderedEnergy (fun u v => E (g u) (g v)) s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      by_cases hr : R u v
      · simpa only [if_pos hr, if_pos (hcover u v hr)] using
          (le_rfl : s u*s v ≤ s u*s v)
      · simp only [hr, if_false]
        by_cases he : E (g u) (g v)
        · simp only [he, if_true]
          exact mul_nonneg (hs u) (hs v)
        · simp [he]
    _ = orderedEnergy E (groupMass g s) := quotient_energy_identity E g s

/-- Every nonnegative class allocation within the available class masses
lifts to a bounded vertex allocation, preserving every class mass exactly.
The quotient relation only needs to contain actual interclass edges.
Zero-mass classes and an unused dummy class are allowed. -/
theorem exists_fractional_profile
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (w : V → ℝ) (a : K → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ groupMass g w i)
    (hcover : ∀ u v, R u v → E (g u) (g v)) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∀ i, groupMass g s i = a i) ∧
      (∑ v : V, s v) = (∑ i : K, a i) ∧
      orderedEnergy R s ≤ orderedEnergy E a := by
  let t : K → ℝ := fun i => a i/groupMass g w i
  have ht0 (i : K) : 0 ≤ t i :=
    div_nonneg (ha i) (groupMass_nonneg g w hw i)
  have htmass (i : K) : t i*groupMass g w i = a i := by
    by_cases hz : groupMass g w i = 0
    · have ha0 : a i = 0 := le_antisymm (by simpa [hz] using hcap i) (ha i)
      simp [t, hz, ha0]
    · exact div_mul_cancel₀ _ hz
  have ht1 (i : K) : t i ≤ 1 := by
    by_cases hz : groupMass g w i = 0
    · simp [t, hz]
    · have hm : 0 < groupMass g w i :=
        lt_of_le_of_ne (groupMass_nonneg g w hw i) (Ne.symm hz)
      exact (div_le_one hm).mpr (hcap i)
  let s : V → ℝ := fun v => w v*t (g v)
  have hs0 (v : V) : 0 ≤ s v := mul_nonneg (hw v) (ht0 (g v))
  have hs1 (v : V) : s v ≤ w v := by
    change w v*t (g v) ≤ w v
    calc
      w v*t (g v) ≤ w v*1 := mul_le_mul_of_nonneg_left (ht1 (g v)) (hw v)
      _ = w v := mul_one _
  have hmasses (i : K) : groupMass g s i = a i :=
    (groupMass_scale g w t i).trans (htmass i)
  have hsum : (∑ v : V, s v) = ∑ i : K, a i := by
    rw [← groupMass_sum g s]
    exact Finset.sum_congr rfl (fun i hi => hmasses i)
  have he := quotient_energy_bound R E g s hs0 hcover
  have hmassfn : groupMass g s = a := funext hmasses
  rw [hmassfn] at he
  exact ⟨s, fun v => ⟨hs0 v, hs1 v⟩, hmasses, hsum, he⟩

/-- Exact class capacity and quotient-energy certificates produce a
fractional half-set suitable for the existing half_to_mask rounding lemma. -/
theorem exists_half_of_group_capacities
    (R : V → V → Prop) [DecidableRel R]
    (E : K → K → Prop) [DecidableRel E]
    (g : V → K) (w : V → ℝ) (a : K → ℝ)
    (hw : ∀ v, 0 ≤ w v) (ha : ∀ i, 0 ≤ a i)
    (hcap : ∀ i, a i ≤ groupMass g w i)
    (hcover : ∀ u v, R u v → E (g u) (g v))
    (htotal : (∑ i : K, a i) = 1/2)
    (hcost : orderedEnergy E a ≤ 1/25) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v : V, s v) = 1/2 ∧ orderedEnergy R s ≤ 1/25 := by
  obtain ⟨s, hs, _, hsum, henergy⟩ :=
    exists_fractional_profile R E g w a hw ha hcap hcover
  exact ⟨s, hs, hsum.trans htotal, henergy.trans hcost⟩

end
end MathFleetCapacityProfiles
