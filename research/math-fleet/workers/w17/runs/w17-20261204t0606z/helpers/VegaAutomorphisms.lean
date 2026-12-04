import Mathlib

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

end MathFleetVegaStructure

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

namespace MathFleetVegaAutomorphisms

open scoped BigOperators
abbrev V := MathFleetVegaStructure.V

def leftMap (k : Fin 4) (p : Fin 8) : Fin 8 :=
  if k.val < 2 then p else ![5, 4, 3, 2, 1, 0, 7, 6] p

def rightMap (k : Fin 4) (p : Fin 8) : Fin 8 :=
  match k.val with
  | 0 => p
  | 1 => ![3, 4, 5, 0, 1, 2, 7, 6] p
  | 2 => ![1, 0, 5, 4, 3, 2, 7, 6] p
  | _ => ![4, 3, 2, 1, 0, 5, 6, 7] p

def transform (k : Fin 4) : V → V
  | Sum.inl p => Sum.inl (leftMap k p)
  | Sum.inr p => Sum.inr (rightMap k p)

@[simp] theorem transform_twice : ∀ k : Fin 4, ∀ v : V,
    transform k (transform k v) = v := by decide

def equiv (k : Fin 4) : V ≃ V where
  toFun := transform k
  invFun := transform k
  left_inv := transform_twice k
  right_inv := transform_twice k

@[simp] theorem equiv_apply (k : Fin 4) (v : V) :
    equiv k v = transform k v := rfl

@[simp] theorem equiv_symm_apply (k : Fin 4) (v : V) :
    (equiv k).symm v = transform k v := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem preserves_adjacency : ∀ k : Fin 4, ∀ u v : V,
    MathFleetVegaStructure.adj (transform k u) (transform k v) ↔
      MathFleetVegaStructure.adj u v := by
  decide

theorem sum_transform (k : Fin 4) (f : V → ℝ) :
    (∑ v : V, f (transform k v)) = ∑ v : V, f v := by
  simpa only [equiv_apply] using (equiv k).sum_comp f

theorem groupMass_transform {K : Type*} [DecidableEq K]
    (g : V → K) (w : V → ℝ) (k : Fin 4) (i : K) :
    MathFleetCapacityProfiles.groupMass (fun v => g (transform k v)) w i =
      MathFleetCapacityProfiles.groupMass g (fun v => w (transform k v)) i := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  have h := (equiv k).sum_comp
    (fun v : V => if g v = i then w (transform k v) else 0)
  simpa only [equiv_apply, transform_twice] using h

theorem covers_transformed_label {K : Type*}
    (g : V → K) (E : K → K → Prop)
    (hcover : ∀ u v : V, MathFleetVegaStructure.adj u v → E (g u) (g v))
    (k : Fin 4) :
    ∀ u v : V, MathFleetVegaStructure.adj u v →
      E (g (transform k u)) (g (transform k v)) := by
  intro u v huv
  exact hcover _ _ ((preserves_adjacency k u v).mpr huv)

theorem orderedEnergy_transform (k : Fin 4) (f : V → ℝ) :
    MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj
        (fun v => f (transform k v)) =
      MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj f := by
  classical
  unfold MathFleetCapacityProfiles.orderedEnergy
  have inner (x : V) :
      (∑ y : V, if MathFleetVegaStructure.adj x y then
          f (transform k x) * f (transform k y) else 0) =
        ∑ y : V, if MathFleetVegaStructure.adj (transform k x) y then
          f (transform k x) * f y else 0 := by
    have h := (equiv k).sum_comp
      (fun y : V => if MathFleetVegaStructure.adj (transform k x) y then
        f (transform k x) * f y else 0)
    simpa only [equiv_apply, preserves_adjacency] using h
  calc
    (∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj x y then
      f (transform k x) * f (transform k y) else 0) =
        ∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj (transform k x) y then
          f (transform k x) * f y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact inner x
    _ = ∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj x y then
        f x * f y else 0 := by
      refine Fintype.sum_equiv (equiv k) _ _ ?_
      intro x
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : MathFleetVegaStructure.adj (transform k x) y
      · simp only [equiv_apply, if_pos hxy]
      · simp only [equiv_apply, if_neg hxy]

theorem fractional_half_transport
    (w f : V → ℝ) (k : Fin 4)
    (hf : ∀ v : V, 0 ≤ f v ∧ f v ≤ w (transform k v))
    (hs : (∑ v : V, f v) = 1 / 2)
    (hc : MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj f ≤ 1 / 25) :
    (∀ v : V, 0 ≤ f (transform k v) ∧ f (transform k v) ≤ w v) ∧
    (∑ v : V, f (transform k v)) = 1 / 2 ∧
    MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj
      (fun v => f (transform k v)) ≤ 1 / 25 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simpa only [transform_twice] using hf (transform k v)
  · simpa only [sum_transform] using hs
  · simpa only [orderedEnergy_transform] using hc

end MathFleetVegaAutomorphisms
