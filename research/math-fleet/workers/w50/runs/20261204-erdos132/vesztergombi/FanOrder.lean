import RankOneMiddle
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Sort

namespace Erdos132.FanOrder
open Erdos132.RankOneInner (Plane Inner neighbors)
open Erdos132.RankOneMiddle (det)
open OMA.R_erdos_132_R2 (dist_sq_coords)
open scoped Classical

private noncomputable def X (A B : ℝ) (u v : Plane) : ℝ :=
  A * (v.ofLp 0 - u.ofLp 0) + B * (v.ofLp 1 - u.ofLp 1)

private noncomputable def Y (A B : ℝ) (u v : Plane) : ℝ :=
  A * (v.ofLp 1 - u.ofLp 1) - B * (v.ofLp 0 - u.ofLp 0)

/-- Strict separation from the hull of the other sites gives a common positive
coordinate for the rays based at an extreme vertex. -/
private theorem positive_axes {S : Finset Plane} {u : Plane} (extreme : ¬ Inner S u) :
    ∃ A B : ℝ, ∀ v ∈ S.erase u, 0 < X A B u v := by
  classical
  obtain ⟨f, q, hu, hq⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ ((S.erase u : Finset Plane) : Set Plane))
    ((S.erase u).finite_toSet.isCompact_convexHull ℝ).isClosed extreme
  let e : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g : Plane := WithLp.toLp 2 ![(0 : ℝ), 1]
  refine ⟨f e, f g, ?_⟩
  intro v hv
  have h := hu.trans (hq v (subset_convexHull ℝ _ hv))
  have hvu : v - u = (v.ofLp 0 - u.ofLp 0) • e + (v.ofLp 1 - u.ofLp 1) • g := by
    ext i
    fin_cases i <;> simp [e, g, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
  have hf := congrArg (fun z : Plane => f z) hvu
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hf
  dsimp [X]
  nlinarith only [h, hf]

private theorem radius {A B : ℝ} (u v : Plane) :
    X A B u v ^ 2 + Y A B u v ^ 2 = (A^2 + B^2) * dist v u ^ 2 := by
  simp only [X, Y, dist_sq_coords]
  ring

private theorem oriented {A B : ℝ} (u v w : Plane) :
    X A B u v * Y A B u w - X A B u w * Y A B u v = (A^2 + B^2) * det u v w := by
  simp only [X, Y, det]
  ring

private theorem separation {A B : ℝ} (u v w : Plane) :
    (X A B u v - X A B u w)^2 + (Y A B u v - Y A B u w)^2 =
      (A^2 + B^2) * dist v w ^ 2 := by
  simp only [X, Y, dist_sq_coords]
  ring

private theorem slope_injective {A B d : ℝ} {u v w : Plane} (scale : 0 < A^2 + B^2)
    (pv : 0 < X A B u v) (pw : 0 < X A B u w) (hv : dist v u = d) (hw : dist w u = d)
    (eqn : Y A B u v / X A B u v = Y A B u w / X A B u w) : v = w := by
  let k := Y A B u v / X A B u v
  have yv : Y A B u v = k * X A B u v := ((eq_div_iff pv.ne').mp rfl).symm
  have yw : Y A B u w = k * X A B u w := ((eq_div_iff pw.ne').mp eqn).symm
  have rv := radius (A := A) (B := B) u v
  have rw' := radius (A := A) (B := B) u w
  rw [yv, hv] at rv
  rw [yw, hw] at rw'
  have fact : ((X A B u v)^2 - (X A B u w)^2) * (1+k^2) = 0 := by
    linear_combination rv - rw'
  have positive : 0 < 1+k^2 := by positivity
  have squares := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right positive.ne')
  have xx := (sq_eq_sq₀ pv.le pw.le).mp squares
  have yy : Y A B u v = Y A B u w := by rw [yv, yw, xx]
  have h := separation (A := A) (B := B) u v w
  rw [xx, yy, sub_self, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  have z := (mul_eq_zero.mp h.symm).resolve_left scale.ne'
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp z)

/-- Select any requested number of rays and list them with positive determinants
in increasing angular order. The separating halfplane makes the slope chart single-valued. -/
theorem select {S : Finset Plane} {u : Plane} {d : ℝ} {k : ℕ}
    (hd : 0 < d) (extreme : ¬Inner S u) (hk : 0 < k) (size : k ≤ (neighbors S d u).card) :
    ∃ v : Fin k → Plane, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
      (∀ i, dist (v i) u = d) ∧ ∀ i j, i < j → 0 < det u (v i) (v j) := by
  classical
  let P := neighbors S d u
  obtain ⟨A, B, pos⟩ := positive_axes extreme
  have hx {v : Plane} (hv : v ∈ P) : 0 < X A B u v := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hv
    exact pos v (Finset.mem_erase.mpr ⟨dist_pos.mp (he.symm ▸ hd), hs⟩)
  obtain ⟨v₀, h₀⟩ := Finset.card_pos.mp (hk.trans_le size)
  have scale : 0 < A^2+B^2 := by
    by_contra! h
    have a : A = 0 := sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg A, sq_nonneg B])
    have b : B = 0 := sq_eq_zero_iff.mp (by linarith only [h, sq_nonneg A, sq_nonneg B])
    simpa [a, b, X] using hx h₀
  let key (v : Plane) := Y A B u v / X A B u v
  have inj : Set.InjOn key (P : Set Plane) := by
    intro v hv w hw e
    exact slope_injective scale (hx hv) (hx hw) (Finset.mem_filter.mp hv).2
      (Finset.mem_filter.mp hw).2 e
  have bound : k ≤ (P.image key).card := by rw [Finset.card_image_of_injOn inj]; exact size
  obtain ⟨I, hI, cardI⟩ := Finset.exists_subset_card_eq bound
  let f := I.orderEmbOfFin cardI
  have pick (i : Fin k) : ∃ v ∈ P, key v = f i :=
    Finset.mem_image.mp (hI (I.orderEmbOfFin_mem cardI i))
  choose v mem value using pick
  refine ⟨v, fun i j h => f.injective ((value i).symm.trans ((congrArg key h).trans (value j))),
    fun i => (Finset.mem_filter.mp (mem i)).1,
    fun i => (Finset.mem_filter.mp (mem i)).2, ?_⟩
  intro i j lt
  have e : key (v i) < key (v j) := by rw [value i, value j]; exact f.strictMono lt
  have he := (div_lt_div_iff₀ (hx (mem i)) (hx (mem j))).mp e
  have o := oriented (A := A) (B := B) u (v i) (v j)
  have hp : 0 < (A^2+B^2)*det u (v i) (v j) := by nlinarith only [he, o]
  exact (mul_pos_iff_of_pos_left scale).mp hp

#print axioms Erdos132.FanOrder.select
end Erdos132.FanOrder
