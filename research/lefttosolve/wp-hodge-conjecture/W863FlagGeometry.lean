import W863ProjectorFamily
import Mathlib.Topology.Homotopy.Basic

/-! Continuous coordinate weights and flag planes in the registered projective model. -/

namespace W863FlagGeometry

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863ProjectorFamily

abbrev Full (n : ℕ) := projectivize (⊤ : Submodule ℂ (Coordinates n))

def flagPlane {n : ℕ} (a : Fin (n + 1)) : Submodule ℂ (Coordinates n) where
  carrier := {z | ∀ i : Fin (n + 1), a < i → z i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro z w hz hw i hi
    change z i + w i = 0
    rw [hz i hi, hw i hi, add_zero]
  smul_mem' := by
    intro r z hz i hi
    change r * z i = 0
    rw [hz i hi, mul_zero]

theorem mem_flagPlane {n : ℕ} (a : Fin (n + 1)) (z : Coordinates n) :
    z ∈ flagPlane a ↔ ∀ i : Fin (n + 1), a < i → z i = 0 := Iff.rfl

/-- Norms of the nonnegative diagonal entries avoid a choice of homogeneous representative. -/
noncomputable def «prefix» {n : ℕ} (x : HSpace n) (i : Fin (n + 2)) : ℝ :=
  ∑ j ∈ (Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.val)), ‖x (j, j)‖

theorem continuous_prefix {n : ℕ} (i : Fin (n + 2)) :
    Continuous (fun x : HSpace n => «prefix» x i) :=
  continuous_finsetSum _ fun j _ => (continuous_apply (j, j)).norm

theorem prefix_monotone {n : ℕ} (x : HSpace n) : Monotone («prefix» x) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hl).2 hij⟩
  · intro l _ _
    exact norm_nonneg _

theorem prefix_eq_zero {n : ℕ} (z : Coordinates n) (i : Fin (n + 2))
    (h : ∀ j : Fin (n + 1), j.val < i.val → z j = 0) : «prefix» (projPt z) i = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [projPt, h j (Finset.mem_filter.mp hj).2]

theorem prefix_pos_iff {n : ℕ} (z : Coordinates n) (i : Fin (n + 2)) :
    0 < «prefix» (projPt z) i ↔ ∃ j : Fin (n + 1), j.val < i.val ∧ z j ≠ 0 := by
  constructor
  · intro h
    by_contra! zero
    exact (ne_of_gt h) (prefix_eq_zero z i zero)
  · rintro ⟨j, hj, hne⟩
    have nz : z ≠ 0 := fun eq => hne (congrFun eq j)
    have hd : (projPt z) (j, j) ≠ 0 :=
      div_ne_zero (mul_ne_zero hne (star_ne_zero.mpr hne)) (sum_mul_star_ne_zero nz)
    apply Finset.sum_pos' (fun _ _ => norm_nonneg _)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, norm_pos_iff.mpr hd⟩

theorem first_nonzero {n : ℕ} (z : Coordinates n) (hne : z ≠ 0) :
    ∃ i : Fin (n + 1), z i ≠ 0 ∧ ∀ j, j < i → z j = 0 := by
  classical
  let s := Finset.univ.filter (fun i : Fin (n + 1) => z i ≠ 0)
  have ex : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨u, hu⟩ := ex
  have nonempty : s.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  let i := s.min' nonempty
  have hi : i ∈ s := Finset.min'_mem s nonempty
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  intro j hj
  by_contra h
  have inside : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact (not_le_of_gt hj) (Finset.min'_le s j inside)

/-- At time zero each coordinate has weight one. At time one only «prefix» masses below
the cutoff retain positive weights. -/
def radialWeight (t : unitInterval) (τ e : ℝ) : ℝ :=
  (1 - t.val) + t.val * max (τ - e) 0

theorem radialWeight_zero (τ e : ℝ) : radialWeight 0 τ e = 1 := by simp [radialWeight]
theorem radialWeight_one (τ e : ℝ) : radialWeight 1 τ e = max (τ - e) 0 := by simp [radialWeight]

theorem weight_positive (t : unitInterval) {τ : ℝ} (hτ : 0 < τ) : 0 < radialWeight t τ 0 := by
  rw [radialWeight, sub_zero, max_eq_left hτ.le]
  by_cases ht : t.val = 0
  · simp [ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) hτ)

noncomputable def weighted {n : ℕ} (x : HSpace n) (t : unitInterval) (τ : ℝ) :
    Module.End ℂ (Coordinates n) where
  toFun z i := (radialWeight t τ («prefix» x i.castSucc) : ℂ) * z i
  map_add' _z _w := funext fun _i => mul_add _ _ _
  map_smul' _r _z := funext fun _i => mul_left_comm _ _ _

theorem weighted_zero {n : ℕ} (x : HSpace n) (τ : ℝ) (z : Coordinates n) :
    weighted x 0 τ z = z := by
  funext i
  change (radialWeight 0 τ («prefix» x i.castSucc) : ℂ) * z i = z i
  rw [radialWeight_zero, Complex.ofReal_one, one_mul]

theorem weighted_ne_zero {n : ℕ} (z : Coordinates n) (hne : z ≠ 0)
    (t : unitInterval) {τ : ℝ} (hτ : 0 < τ) : weighted (projPt z) t τ z ≠ 0 := by
  obtain ⟨i, hi, before⟩ := first_nonzero z hne
  have hz := prefix_eq_zero z i.castSucc before
  have hr : (radialWeight t τ («prefix» (projPt z) i.castSucc) : ℂ) ≠ 0 := by
    rw [hz, Complex.ofReal_ne_zero]
    exact (weight_positive t hτ).ne'
  intro eq
  exact (mul_ne_zero hr hi) (congrFun eq i)

theorem weighted_one_mem {n : ℕ} (x : HSpace n) (τ : ℝ) (z : Coordinates n)
    (a : Fin (n + 1)) (past : ∀ i : Fin (n + 1), a < i → τ ≤ «prefix» x i.castSucc) :
    weighted x 1 τ z ∈ flagPlane a := by
  intro i hi
  change (radialWeight 1 τ («prefix» x i.castSucc) : ℂ) * z i = 0
  rw [radialWeight_one, max_eq_right (sub_nonpos.mpr (past i hi)), Complex.ofReal_zero, zero_mul]

/-- The weighted path varies continuously both in the underlying projector and the cutoff. -/
theorem radial_path {n : ℕ} {T : Type*} [TopologicalSpace T] (x : T → Full n)
    (hx : Continuous x) (τ : T → ℝ) (hτ : Continuous τ) (pos : ∀ t, 0 < τ t) :
    ∃ M : C(unitInterval × T, Full n), ∀ (t : unitInterval) (a : T) (z : Coordinates n),
      z ≠ 0 → projPt z = (x a).val → (M (t, a)).val = projPt (weighted (x a).val t (τ a) z) := by
  let b : unitInterval × T → Full n := fun s => x s.2
  let F (s : unitInterval × T) := weighted (x s.2).val s.1 (τ s.2)
  have hF : Continuous (fun v : (unitInterval × T) × Coordinates n => F v.1 v.2) := by
    apply continuous_pi
    intro i
    have tm : Continuous (fun v : (unitInterval × T) × Coordinates n => (v.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have ct := (hτ.comp continuous_snd).comp
      (continuous_fst : Continuous (Prod.fst : ((unitInterval × T) × Coordinates n) → unitInterval × T))
    have ep := ((continuous_prefix i.castSucc).comp (continuous_subtype_val.comp hx)).comp
      (continuous_snd.comp
        (continuous_fst : Continuous (Prod.fst : ((unitInterval × T) × Coordinates n) → unitInterval × T)))
    exact (Complex.continuous_ofReal.comp ((continuous_const.sub tm).add
      (tm.mul ((ct.sub ep).max continuous_const)))).mul ((continuous_apply i).comp continuous_snd)
  have nz (s : unitInterval × T) (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = (b s).val) :
      F s z ≠ 0 := by
    change weighted (x s.2).val s.1 (τ s.2) z ≠ 0
    change projPt z = (x s.2).val at he
    rw [← he]
    exact weighted_ne_zero z hz s.1 (pos s.2)
  have mem (s : unitInterval × T) : project b F s ∈ projectivize (⊤ : Submodule ℂ (Coordinates n)) := by
    have hl := lift_spec _ (b s)
    exact ⟨F s (lift _ (b s)), Submodule.mem_top, nz s _ hl.2.1 hl.2.2, rfl⟩
  let M : C(unitInterval × T, Full n) :=
    ⟨fun s => ⟨project b F s, mem s⟩, (continuous_project b F (hx.comp continuous_snd) hF nz).subtype_mk mem⟩
  exact ⟨M, fun t a z hz he => project_eq b F (t, a) z hz he⟩

end W863FlagGeometry

namespace W863FlagGeometry

open W863LinearPlanes

theorem flagPlane_finrank_le {n : ℕ} (a : Fin (n + 1)) :
    Module.finrank ℂ (flagPlane a) ≤ a.val + 1 := by
  let e : Fin (a.val + 1) → Fin (n + 1) := fun j =>
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt a.isLt)⟩
  let restrict : flagPlane a →ₗ[ℂ] (Fin (a.val + 1) → ℂ) :=
    { toFun := fun z j => z.val (e j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective restrict := by
    intro z w eq
    apply Subtype.ext
    funext i
    by_cases hi : i.val ≤ a.val
    · let j : Fin (a.val + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
      have he : e j = i := Fin.ext rfl
      have bits := congrFun eq j
      change z.val (e j) = w.val (e j) at bits
      simpa only [he] using bits
    · have past : a < i := lt_of_not_ge hi
      exact ((mem_flagPlane a z.val).mp z.property i past).trans
        ((mem_flagPlane a w.val).mp w.property i past).symm
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

end W863FlagGeometry
