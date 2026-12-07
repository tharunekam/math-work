import W863SimplexFaces
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-! Reindex the full barycentric tuple while using the registered affine integration
coordinates. The linear parts form a representation of a finite group, so each
has absolute determinant one. This identifies the upper slice parametrizations
with the single face omitting vertex zero, including their integration measures. -/

namespace W863SimplexReindex

open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped BigOperators

/-- Complete an affine tuple to one with the prescribed total. -/
noncomputable def lift {n : ℕ} (c : ℝ) (u : Param n) : Fin (n+1) → ℝ :=
  Fin.cons (c - ∑ i, u i) u

theorem sum_lift {n : ℕ} (c : ℝ) (u : Param n) : ∑ i, lift c u i = c := by
  simp [lift, Fin.sum_univ_succ]

theorem lift_tail {n : ℕ} (c : ℝ) (v : Fin (n+1) → ℝ) (hv : ∑ i, v i = c) :
    lift c (fun i => v i.succ) = v := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change c - ∑ i : Fin n, v i.succ = v 0
  rw [Fin.sum_univ_succ] at hv
  linarith

noncomputable def act {n : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin (n+1))) (u : Param n) : Param n :=
  fun i => lift c u (σ.symm i.succ)

theorem lift_act {n : ℕ} (c : ℝ) (σ : Equiv.Perm (Fin (n+1))) (u : Param n) :
    lift c (act c σ u) = fun i => lift c u (σ.symm i) := by
  exact lift_tail c (fun i : Fin (n+1) => lift c u (σ.symm i))
    ((Equiv.sum_comp σ.symm (lift c u)).trans (sum_lift c u))

theorem act_one {n : ℕ} (c : ℝ) (u : Param n) : act c 1 u = u := by
  funext i
  rfl

theorem act_mul {n : ℕ} (c : ℝ) (σ τ : Equiv.Perm (Fin (n+1))) (u : Param n) :
    act c (σ * τ) u = act c σ (act c τ u) := by
  funext i
  change lift c u ((σ * τ).symm i.succ) = lift c (act c τ u) (σ.symm i.succ)
  rw [lift_act]
  rfl

theorem lift_add {n : ℕ} (c d : ℝ) (u v : Param n) :
    lift (c+d) (u+v) = lift c u + lift d v := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp only [lift, Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem lift_smul {n : ℕ} (a c : ℝ) (u : Param n) :
    lift (a*c) (a • u) = a • lift c u := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  simp only [lift, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]

noncomputable def representation (n : ℕ) : Equiv.Perm (Fin (n+1)) →* Module.End ℝ (Param n) where
  toFun σ := {
    toFun := act 0 σ
    map_add' := fun u v => funext fun i => by
      simpa only [zero_add, Pi.add_apply, act] using congrFun (lift_add 0 0 u v) (σ.symm i.succ)
    map_smul' := fun a u => funext fun i => by
      simpa only [mul_zero, Pi.smul_apply, act, RingHom.id_apply] using
        congrFun (lift_smul a 0 u) (σ.symm i.succ) }
  map_one' := LinearMap.ext fun u => act_one 0 u
  map_mul' σ τ := LinearMap.ext fun u => act_mul 0 σ τ u

theorem affine_split {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (u : Param n) :
    act 1 σ u = act 1 σ 0 + representation n σ u := by
  funext i
  change lift 1 u (σ.symm i.succ) = lift 1 0 (σ.symm i.succ) + lift 0 u (σ.symm i.succ)
  simpa only [add_zero, zero_add, Pi.add_apply] using
    congrFun (lift_add 1 0 (0 : Param n) u) (σ.symm i.succ)

theorem abs_det {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    |LinearMap.det (representation n σ)| = 1 := by
  let k := orderOf σ
  have hk : k ≠ 0 := (orderOf_pos σ).ne'
  have hp : (LinearMap.det (representation n σ)) ^ k = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk).mp
  rw [← abs_pow, hp, abs_one]

theorem continuous_act {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Continuous (act 1 σ) := by
  have eq : act 1 σ = fun u => act 1 σ 0 + representation n σ u := funext (affine_split σ)
  rw [eq]
  exact continuous_const.add (representation n σ).continuous_of_finiteDimensional

theorem preserves_volume {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (act 1 σ) volume volume := by
  let L := representation n σ
  have unit : |LinearMap.det L| = 1 := abs_det σ
  have nonzero : LinearMap.det L ≠ 0 := by
    intro h
    simp [h] at unit
  have hL : MeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi nonzero, abs_inv, unit, inv_one,
      ENNReal.ofReal_one, one_smul]
  have eq : act 1 σ = (fun v : Param n => act 1 σ 0 + v) ∘ L := funext (affine_split σ)
  rw [eq]
  exact (measurePreserving_add_left volume (act 1 σ 0)).comp hL

theorem domain_iff {n : ℕ} (u : Param n) :
    u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ↔ ∀ i, 0 ≤ lift 1 u i := by
  constructor
  · rintro ⟨h, total⟩ i
    exact Fin.cases (sub_nonneg.mpr total) h i
  · intro h
    exact ⟨fun i => h i.succ, sub_nonneg.mp (h 0)⟩

theorem preimage_domain {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    act 1 σ ⁻¹' OMA.S_wp_hodge_conjecture.stdSimplex n = OMA.S_wp_hodge_conjecture.stdSimplex n := by
  ext u
  change act 1 σ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ↔
    u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
  rw [domain_iff, domain_iff, lift_act]
  constructor
  · intro h i
    simpa using h (σ i)
  · intro h i
    exact h (σ.symm i)

noncomputable def homeomorph {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Param n ≃ₜ Param n where
  toFun := act 1 σ
  invFun := act 1 σ⁻¹
  left_inv u := by rw [← act_mul]; simpa using act_one 1 u
  right_inv u := by rw [← act_mul]; simpa using act_one 1 u
  continuous_toFun := continuous_act σ
  continuous_invFun := continuous_act σ⁻¹

theorem integral_act {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (f : Param n → ℂ) :
    (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, f (act 1 σ u)) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, f u := by
  have h := (preserves_volume σ).setIntegral_preimage_emb
    (homeomorph σ).toMeasurableEquiv.measurableEmbedding f (OMA.S_wp_hodge_conjecture.stdSimplex n)
  rwa [preimage_domain] at h

/-- Put the omitted barycentric weight in a prescribed slot, retaining the order
of the other coordinates. -/
def place {n : ℕ} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans (finSuccEquiv' i).symm

theorem lift_place {n : ℕ} (i : Fin (n+1)) (u : Param n) :
    lift 1 (act 1 (place i) u) = i.insertNth (1 - ∑ j, u j) u := by
  rw [lift_act]
  apply Fin.eq_insertNth_iff.mpr
  constructor
  · simp [place, lift]
  · funext j
    change lift 1 u ((place i).symm (i.succAbove j)) = u j
    simp [place, lift]

/-- All upper endpoints in coordinatewise slicing parametrize the same face
with the same integration measure. -/
theorem integral_upper {n : ℕ} (i : Fin (n+1)) (f : Param (n+1) → ℂ) :
    (∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, f (i.insertNth (1 - ∑ j, u j) u)) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, f (W863SimplexFaces.faceAffine 0 u) := by
  change _ = ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, f (lift 1 u)
  simpa only [lift_place] using integral_act (place i) (fun v => f (lift 1 v))

end W863SimplexReindex
