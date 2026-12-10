import W863FlagData
import W863FlagGeometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Changes of frame on the registered space of rank-one projectors.
The inverse image of a coordinate flag plane is a projective linear plane of the same dimension. -/

namespace W863FrameAction

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863ProjectorFamily
open W863FlagGeometry W863FlagData

variable {n m : ℕ}

/-- The two linear maps are multiplication by the matrix and its ordinary inverse. -/
noncomputable def frameEquiv (A : Frame n) (hA : A.det ≠ 0) :
    Coordinates n ≃ₗ[ℂ] Coordinates n :=
  { A.mulVecLin with
    invFun := (A⁻¹).mulVec
    left_inv := by
      intro z
      change (A⁻¹).mulVec (A.mulVec z) = z
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec]
    right_inv := by
      intro z
      change A.mulVec ((A⁻¹).mulVec z) = z
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
        Matrix.one_mulVec] }

private theorem map_nonzero (e : Coordinates n ≃ₗ[ℂ] Coordinates n) {z : Coordinates n}
    (hz : z ≠ 0) : e z ≠ 0 :=
  fun h => hz (e.injective (h.trans e.map_zero.symm))

noncomputable def act (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (x : Full n) : Full n :=
  ⟨project (fun y : Full n => y) (fun _ => e.toLinearMap) x,
    e (lift ⊤ x), by trivial, map_nonzero e (lift_spec ⊤ x).2.1, rfl⟩

theorem act_repr (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (x : Full n)
    (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val) :
    (act e x).val = projPt (e z) :=
  project_eq (fun y : Full n => y) (fun _ => e.toLinearMap) x z hz he

theorem continuous_act (e : Coordinates n ≃ₗ[ℂ] Coordinates n) : Continuous (act e) := by
  have h := continuous_project (fun y : Full n => y) (fun _ => e.toLinearMap) continuous_id
    (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)
    (fun _ _ hz _ => map_nonzero e hz)
  exact h.subtype_mk (fun x => (act e x).property)

theorem symm_act (e : Coordinates n ≃ₗ[ℂ] Coordinates n) (x : Full n) :
    act e.symm (act e x) = x := by
  let z := lift ⊤ x
  have hz := (lift_spec ⊤ x).2
  apply Subtype.ext
  calc
    _ = projPt (e.symm (e z)) :=
      act_repr e.symm _ (e z) (map_nonzero e hz.1) (act_repr e x z hz.1 hz.2).symm
    _ = x.val := (congrArg projPt (e.symm_apply_apply z)).trans hz.2

noncomputable def frameAction (A : Frame n) (hA : A.det ≠ 0) : Full n ≃ₜ Full n where
  toFun := act (frameEquiv A hA)
  invFun := act (frameEquiv A hA).symm
  left_inv := symm_act _
  right_inv := symm_act (frameEquiv A hA).symm
  continuous_toFun := continuous_act _
  continuous_invFun := continuous_act _

theorem frameAction_repr (A : Frame n) (hA : A.det ≠ 0) (x : Full n)
    (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val) :
    (frameAction A hA x).val = projPt (A.mulVec z) :=
  act_repr (frameEquiv A hA) x z hz he

theorem frameAction_symm_repr (A : Frame n) (hA : A.det ≠ 0) (x : Full n)
    (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val) :
    ((frameAction A hA).symm x).val = projPt ((A⁻¹).mulVec z) :=
  act_repr (frameEquiv A hA).symm x z hz he

theorem prefix_frame_iff (A : Frame n) (hA : A.det ≠ 0) (x : Full n)
    (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val) (i : Fin (n+2)) :
    0 < «prefix» (frameAction A hA x).val i ↔ ∃ j : Fin (n+1), j.val < i.val ∧ A.mulVec z j ≠ 0 := by
  rw [frameAction_repr A hA x z hz he]
  exact prefix_pos_iff _ _

theorem prefix_first_iff (A : Frame n) (hA : A.det ≠ 0) (x : Full n)
    (z : Coordinates n) (hz : z ≠ 0) (he : projPt z = x.val)
    (r : Fin (n+1)) (hn : A.mulVec z r ≠ 0) (first : ∀ j, j < r → A.mulVec z j = 0)
    (i : Fin (n+2)) : 0 < «prefix» (frameAction A hA x).val i ↔ r.val < i.val := by
  rw [prefix_frame_iff A hA x z hz he i]
  constructor
  · rintro ⟨j, hj, hne⟩
    have le : r ≤ j := le_of_not_gt (fun h => hne (first j h))
    exact lt_of_le_of_lt (show r.val ≤ j.val from le) hj
  · intro hi
    exact ⟨r, hi, hn⟩

/-- A coordinate flag plane, expressed in the original coordinates. -/
noncomputable def inverseFlag (A : Frame n) (hA : A.det ≠ 0) (a : Fin (n+1)) :
    Submodule ℂ (Coordinates n) := (flagPlane a).comap (frameEquiv A hA).toLinearMap

theorem mem_inverseFlag_projectivize (A : Frame n) (hA : A.det ≠ 0)
    (a : Fin (n+1)) (x : Full n) :
    x.val ∈ projectivize (inverseFlag A hA a) ↔ (frameAction A hA x).val ∈ projectivize (flagPlane a) := by
  let z := lift ⊤ x
  have hz := (lift_spec ⊤ x).2
  calc
    x.val ∈ projectivize (inverseFlag A hA a) ↔ projPt z ∈ projectivize (inverseFlag A hA a) := by
      change (x.val ∈ _ ↔ projPt (lift ⊤ x) ∈ _)
      rw [hz.2]
    _ ↔ z ∈ inverseFlag A hA a := projPt_mem_iff _ _ hz.1
    _ ↔ (frameEquiv A hA) z ∈ flagPlane a := Iff.rfl
    _ ↔ projPt ((frameEquiv A hA) z) ∈ projectivize (flagPlane a) :=
      (projPt_mem_iff _ _ (map_nonzero (frameEquiv A hA) hz.1)).symm
    _ ↔ (frameAction A hA x).val ∈ projectivize (flagPlane a) := by
      change (projPt (A.mulVec z) ∈ projectivize (flagPlane a) ↔ _)
      rw [frameAction_repr A hA x z hz.1 hz.2]

/-- Restricting coordinates and extending by zero are inverse linear maps. -/
noncomputable def flagCoordinates (a : Fin (n+1)) : flagPlane a ≃ₗ[ℂ] (Fin (a.val+1) → ℂ) where
  toFun z i := z.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt a.isLt)⟩
  invFun v := ⟨fun i => if h : i.val ≤ a.val then v ⟨i.val, Nat.lt_succ_of_le h⟩ else 0, by
    intro i hi
    exact dif_neg (not_le_of_gt (show a.val < i.val from hi))⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    change (if h : i.val ≤ a.val then z.val ⟨i.val,
      lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.succ_le_of_lt a.isLt)⟩ else 0) = z.val i
    split_ifs with h
    · rfl
    · exact ((mem_flagPlane a z.val).mp z.property i (show a < i from lt_of_not_ge h)).symm
  right_inv v := by
    funext i
    change (if h : i.val ≤ a.val then v ⟨i.val, Nat.lt_succ_of_le h⟩ else 0) = v i
    simp only [dif_pos (Nat.le_of_lt_succ i.isLt)]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def inverseFlagEquiv (A : Frame n) (hA : A.det ≠ 0) (a : Fin (n+1)) :
    inverseFlag A hA a ≃ₗ[ℂ] flagPlane a where
  toFun z := ⟨frameEquiv A hA z.val, z.property⟩
  invFun y := ⟨(frameEquiv A hA).symm y.val, by
    change frameEquiv A hA ((frameEquiv A hA).symm y.val) ∈ flagPlane a
    rw [LinearEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv z := Subtype.ext ((frameEquiv A hA).symm_apply_apply z.val)
  right_inv y := Subtype.ext ((frameEquiv A hA).apply_symm_apply y.val)
  map_add' z w := Subtype.ext ((frameEquiv A hA).map_add z.val w.val)
  map_smul' r z := Subtype.ext ((frameEquiv A hA).map_smul r z.val)

theorem finrank_inverseFlag (A : Frame n) (hA : A.det ≠ 0) (a : Fin (n+1)) :
    Module.finrank ℂ (inverseFlag A hA a) = a.val + 1 := by
  simpa only [Module.finrank_fin_fun] using ((inverseFlagEquiv A hA a).trans (flagCoordinates a)).finrank_eq

noncomputable def productAction (A : Frames n m) (h : A ∈ openFrames n m) :
    (Full n × Full m) ≃ₜ (Full n × Full m) where
  toFun x := (frameAction A.1 h.1 x.1, frameAction A.2 h.2 x.2)
  invFun y := ((frameAction A.1 h.1).symm y.1, (frameAction A.2 h.2).symm y.2)
  left_inv x := Prod.ext ((frameAction _ _).symm_apply_apply x.1) ((frameAction _ _).symm_apply_apply x.2)
  right_inv y := Prod.ext ((frameAction _ _).apply_symm_apply y.1) ((frameAction _ _).apply_symm_apply y.2)
  continuous_toFun := ((frameAction _ _).continuous.comp continuous_fst).prodMk
    ((frameAction _ _).continuous.comp continuous_snd)
  continuous_invFun := ((frameAction _ _).symm.continuous.comp continuous_fst).prodMk
    ((frameAction _ _).symm.continuous.comp continuous_snd)

/-- Frame action in the registered Segre embedding, with partial traces as the inverse product coordinates. -/
noncomputable def segreAction (A : Frames n m) (h : A ∈ openFrames n m) :
    W863SegreProduct.image (Full n) (Full m) ≃ₜ W863SegreProduct.image (Full n) (Full m) :=
  let S := W863SegreProduct.projectiveHomeomorph (⊤ : Submodule ℂ (Coordinates n))
    (⊤ : Submodule ℂ (Coordinates m))
  S.symm.trans ((productAction A h).trans S)

end W863FrameAction
