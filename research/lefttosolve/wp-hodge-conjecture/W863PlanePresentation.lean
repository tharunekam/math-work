import W863LinearPlanes
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Compare the projector model with the usual projective quotient of a complex
linear subspace. The nonzero diagonal charts have explicit representatives given
by columns of the projector. -/

namespace W863PlanePresentation

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1 W863LinearPlanes

variable {n : ℕ} (W : Submodule ℂ (Coordinates n))

abbrev NonzeroVectors := {w : W // w ≠ 0}

theorem coe_ne_zero (u : NonzeroVectors W) : ((u.1 : W) : Coordinates n) ≠ 0 :=
  fun h => u.2 (Subtype.ext h)

noncomputable def vectorProjector (u : NonzeroVectors W) : projectivize W :=
  ⟨projPt (u.1 : Coordinates n), u.1, u.1.property, coe_ne_zero W u, rfl⟩

theorem vectorProjector_scale (a b : NonzeroVectors W) (t : ℂ) (h : a.val = t • b.val) :
    vectorProjector W a = vectorProjector W b := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact a.2 (h.trans (zero_smul ℂ b.val))
  apply Subtype.ext
  apply (projPt_eq_iff (coe_ne_zero W a) (coe_ne_zero W b)).mpr
  exact ⟨t, ht, fun i => congrArg (fun z : W => (z : Coordinates n) i) h⟩

/-- The registered projector gives the canonical quotient map on projective points. -/
noncomputable def toProjector : Projectivization ℂ W → projectivize W :=
  Projectivization.lift (vectorProjector W) (vectorProjector_scale W)

theorem toProjector_mk (w : W) (hw : w ≠ 0) :
    toProjector W (Projectivization.mk ℂ w hw) = vectorProjector W ⟨w, hw⟩ := rfl

theorem toProjector_bijective : Function.Bijective (toProjector W) := by
  constructor
  · intro p q
    induction p using Projectivization.ind with
    | h u hu =>
      induction q using Projectivization.ind with
      | h v hv =>
        intro h
        have he : projPt (u : Coordinates n) = projPt (v : Coordinates n) :=
          congrArg Subtype.val h
        obtain ⟨t, _, htu⟩ := (projPt_eq_iff (coe_ne_zero W ⟨u, hu⟩)
          (coe_ne_zero W ⟨v, hv⟩)).mp he
        apply (Projectivization.mk_eq_mk_iff' ℂ u v hu hv).mpr
        exact ⟨t, Subtype.ext (funext fun i => (htu i).symm)⟩
  · rintro ⟨x, z, hzW, hz, hx⟩
    let w : W := ⟨z, hzW⟩
    have hw : w ≠ 0 := fun hn => hz (congrArg Subtype.val hn)
    exact ⟨Projectivization.mk ℂ w hw, Subtype.ext hx⟩

noncomputable def projectorEquiv : Projectivization ℂ W ≃ projectivize W :=
  Equiv.ofBijective (toProjector W) (toProjector_bijective W)

def column (M : HSpace n) (j : Fin (n + 1)) : Coordinates n := fun i => M (i, j)

theorem column_projPt (z : Coordinates n) (j : Fin (n + 1)) :
    column (projPt z) j = (star (z j) / (∑ i, z i * star (z i))) • z := by
  funext i
  change z i * star (z j) / _ = (_ / _) * z i
  simp only [div_eq_mul_inv]
  ring

theorem column_mem (x : projectivize W) (j : Fin (n + 1)) : column x.val j ∈ W := by
  obtain ⟨z, hzW, _, hx⟩ := x.property
  rw [← hx, column_projPt]
  exact W.smul_mem _ hzW

theorem exists_chart (x : projectivize W) : ∃ j : Fin (n + 1), x.val (j, j) ≠ 0 := by
  obtain ⟨z, _, hz, hx⟩ := x.property
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨j, ?_⟩
  rw [← hx]
  exact div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) (sum_mul_star_ne_zero hz)

theorem column_ne_zero (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    column x.val j ≠ 0 := fun h => hj (congrFun h j)

theorem projPt_column (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    projPt (column x.val j) = x.val := by
  obtain ⟨z, _, hz, hx⟩ := x.property
  have hzj : z j ≠ 0 := by
    intro he
    apply hj
    rw [← hx]
    simp [projPt, he]
  refine Eq.trans ?_ hx
  apply (projPt_eq_iff (column_ne_zero W x j hj) hz).mpr
  refine ⟨star (z j) / (∑ i, z i * star (z i)),
    div_ne_zero (star_ne_zero.mpr hzj) (sum_mul_star_ne_zero hz), ?_⟩
  exact fun i => congrFun ((congrArg (fun M => column M j) hx.symm).trans (column_projPt z j)) i

/-- On the j-th nonzero diagonal chart, the j-th column is a nonzero representative. -/
noncomputable def chartRepresentative (x : projectivize W) (j : Fin (n + 1))
    (hj : x.val (j, j) ≠ 0) : NonzeroVectors W :=
  ⟨⟨column x.val j, column_mem W x j⟩,
    fun h => column_ne_zero W x j hj (congrArg Subtype.val h)⟩

theorem vectorProjector_chart (x : projectivize W) (j : Fin (n + 1)) (hj : x.val (j, j) ≠ 0) :
    vectorProjector W (chartRepresentative W x j hj) = x :=
  Subtype.ext (projPt_column W x j hj)

end W863PlanePresentation
