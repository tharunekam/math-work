import W863FrameAction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Paths from the identity to an arbitrary invertible complex frame, and continuous
actions of such paths on the registered projectors. -/

namespace W863FramePaths

open OMA.S_wp_hodge_conjecture W863FlagData W863FlagGeometry W863LinearPlanes
open W863FrameAction W863ProjectorFamily

noncomputable def pencil {n : ℕ} (A : Frame n) (z : ℂ) : Frame n :=
  fun i j => (1 - z) * (1 : Frame n) i j + z * A i j

theorem pencil_zero {n : ℕ} (A : Frame n) : pencil A 0 = 1 := by
  ext i j
  simp [pencil]

theorem pencil_one {n : ℕ} (A : Frame n) : pencil A 1 = A := by
  ext i j
  simp [pencil]

theorem continuous_pencil {n : ℕ} (A : Frame n) : Continuous (pencil A) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)

noncomputable def symbolic {n : ℕ} (A : Frame n) :
    Matrix (Fin (n+1)) (Fin (n+1)) (Polynomial ℂ) :=
  fun i j => (1 - Polynomial.X) * Polynomial.C ((1 : Frame n) i j) +
    Polynomial.X * Polynomial.C (A i j)

theorem eval_det {n : ℕ} (A : Frame n) (z : ℂ) :
    (symbolic A).det.eval z = (pencil A z).det := by
  change (Polynomial.evalRingHom z) (symbolic A).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change Polynomial.eval z ((1 - Polynomial.X) * Polynomial.C ((1 : Frame n) i j) +
    Polynomial.X * Polynomial.C (A i j)) = _
  change Polynomial.eval z ((1 - Polynomial.X) * Polynomial.C ((1 : Frame n) i j) +
    Polynomial.X * Polynomial.C (A i j)) =
    (1 - z) * (1 : Frame n) i j + z * A i j
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]

/-- The parameter moves in the complex plane around the finitely many singular points
of the matrix pencil. Its endpoints are the identity and the prescribed frame. -/
theorem frame_path {n : ℕ} (A : Frame n) (hA : A.det ≠ 0) :
    ∃ F : unitInterval → Frame n, Continuous F ∧ F 0 = 1 ∧ F 1 = A ∧
      ∀ t, (F t).det ≠ 0 := by
  classical
  let p := (symbolic A).det
  have hz : p.eval 0 = 1 := (eval_det A 0).trans (by rw [pencil_zero, Matrix.det_one])
  have hn : p ≠ 0 := by
    intro hp
    simp [hp] at hz
  let bad : Finset ℂ := p.roots.toFinset
  have member (z : ℂ) : z ∈ bad ↔ (pencil A z).det = 0 := by
    change z ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hn]
    change (symbolic A).det.eval z = 0 ↔ _
    rw [eval_det]
  have h0 : (0 : ℂ) ∈ (↑bad : Set ℂ)ᶜ := fun h => by
    exact one_ne_zero (by simpa only [pencil_zero, Matrix.det_one] using (member 0).mp h)
  have h1 : (1 : ℂ) ∈ (↑bad : Set ℂ)ᶜ := fun h =>
    hA (pencil_one A ▸ (member 1).mp h)
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  obtain ⟨γ, avoid⟩ := (Set.Countable.isPathConnected_compl_of_one_lt_rank hr
    bad.finite_toSet.countable).joinedIn 0 h0 1 h1
  exact ⟨fun t => pencil A (γ t), (continuous_pencil A).comp γ.continuous,
    by change pencil A (γ 0) = 1; rw [γ.source, pencil_zero],
    by change pencil A (γ 1) = A; rw [γ.target, pencil_one],
    fun t h => avoid t ((member _).mpr h)⟩

theorem identity_action {n : ℕ} (h : (1 : Frame n).det ≠ 0) (x : Full n) :
    frameAction 1 h x = x := by
  apply Subtype.ext
  have ex := (lift_spec ⊤ x).2
  rw [frameAction_repr 1 h x (lift ⊤ x) ex.1 ex.2, Matrix.one_mulVec, ex.2]

theorem continuous_varying_action {T : Type*} [TopologicalSpace T] {n : ℕ}
    (F : T → Frame n) (x : T → Full n) (hF : Continuous F) (hx : Continuous x)
    (inv : ∀ t, (F t).det ≠ 0) :
    Continuous (fun t => frameAction (F t) (inv t) (x t)) := by
  have mul : Continuous (fun v : T × Coordinates n => (F v.1).mulVecLin v.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun v : T × Coordinates n => ∑ j, F v.1 i j * v.2 j)
    exact continuous_finsetSum Finset.univ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp (hF.comp continuous_fst))).mul
        ((continuous_apply j).comp continuous_snd))
  have h := continuous_project x (fun t => (F t).mulVecLin) hx mul
    (fun t z hz _ eq => hz ((frameEquiv (F t) (inv t)).injective
      (eq.trans (frameEquiv (F t) (inv t)).map_zero.symm)))
  exact h.subtype_mk (fun t => (frameAction (F t) (inv t) (x t)).property)

end W863FramePaths
