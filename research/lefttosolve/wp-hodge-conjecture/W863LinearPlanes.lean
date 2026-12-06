import OMAReductions.R_wp_hodge_conjecture_R1
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Linear subspaces are projectively algebraic in the registered projector model.
The hyperplane-avoidance bound for a projective linear subspace is exactly its
ordinary complex vector dimension minus one, with the zero subspace allowed. -/

namespace W863LinearPlanes

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open scoped BigOperators

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℂ

/-- The projectivization of a linear subspace, expressed using the registered map. -/
def projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) : Set (HSpace n) :=
  {x | ∃ z : Coordinates n, z ∈ W ∧ z ≠ 0 ∧ projPt z = x}

theorem projPt_mem_iff {n : ℕ} (W : Submodule ℂ (Coordinates n))
    (z : Coordinates n) (hz : z ≠ 0) : projPt z ∈ projectivize W ↔ z ∈ W := by
  constructor
  · rintro ⟨w, hw, hw₀, he⟩
    obtain ⟨a, _, ha⟩ := (projPt_eq_iff hz hw₀).mp he.symm
    have e : z = a • w := funext ha
    exact e.symm ▸ W.smul_mem a hw
  · exact fun hw => ⟨z, hw, hz, rfl⟩

/-- Values of any linear form are its dot product with the coordinate coefficients. -/
theorem linear_expansion {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) (z : Coordinates n) :
    (∑ i, f (Pi.single i 1) * z i) = f z := by
  classical
  have h : z = ∑ i, z i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

noncomputable def equation {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i

theorem equation_homogeneous {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) :
    (equation f).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ i

theorem eval_equation {n : ℕ} (f : Module.Dual ℂ (Coordinates n)) (z : Coordinates n) :
    MvPolynomial.eval z (equation f) = f z := by
  simpa only [equation, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    using linear_expansion f z

/-- The common zero locus of the homogeneous linear forms annihilating W. -/
theorem projAlg_projectivize {n : ℕ} (W : Submodule ℂ (Coordinates n)) :
    ProjAlg n (projectivize W) := by
  refine ⟨equation '' (W.dualAnnihilator : Set (Module.Dual ℂ (Coordinates n))), ?_, ?_⟩
  · rintro _ ⟨f, _, rfl⟩
    exact ⟨1, equation_homogeneous f⟩
  · intro x
    constructor
    · rintro ⟨z, hzW, hz, hx⟩
      refine ⟨z, hz, hx, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact (eval_equation f z).trans ((Submodule.mem_dualAnnihilator f).mp hf z hzW)
    · rintro ⟨z, hz, hx, heqs⟩
      refine ⟨z, ?_, hz, hx⟩
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W)]
      apply (Submodule.mem_dualCoannihilator z).mpr
      intro f hf
      exact (eval_equation f z).symm.trans (heqs _ ⟨f, hf, rfl⟩)

private noncomputable def rowMap {n k : ℕ} (L : Fin (k + 1) → Coordinates n) :
    Coordinates n →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun z j := ∑ i, L j i * z i
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    funext j
    change (∑ i, L j i * (a * z i)) = a * ∑ i, L j i * z i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem rank_le_of_small {n k : ℕ} (W : Submodule ℂ (Coordinates n))
    (h : SmallSupport n k (projectivize W)) : Module.finrank ℂ W ≤ k + 1 := by
  obtain ⟨L, hL⟩ := h.2
  let F := (rowMap L).comp W.subtype
  have inj : Function.Injective F := by
    intro u v huv
    apply sub_eq_zero.mp
    by_contra hne
    have nz : ((u - v : W) : Coordinates n) ≠ 0 := fun he => hne (Subtype.ext he)
    obtain ⟨j, hj⟩ := hL _ nz ((projPt_mem_iff W _ nz).mpr (u - v).property)
    have zero : F (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact hj (congrFun zero j)
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

theorem small_of_rank_le {n k : ℕ} (W : Submodule ℂ (Coordinates n))
    (hr : Module.finrank ℂ W ≤ k + 1) : SmallSupport n k (projectivize W) := by
  classical
  let r := Module.finrank ℂ W
  let e : W ≃ₗ[ℂ] (Fin r → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  let localRow (i : Fin r) : Module.Dual ℂ W := (LinearMap.proj i).comp e.toLinearMap
  let row (j : Fin (k + 1)) : Module.Dual ℂ (Coordinates n) :=
    if h : j.val < r then Subspace.dualLift W (localRow ⟨j.val, h⟩) else 0
  refine ⟨projAlg_projectivize W, fun j i => row j (Pi.single i 1), ?_⟩
  intro z hz hzP
  let w : W := ⟨z, (projPt_mem_iff W z hz).mp hzP⟩
  have ew : e w ≠ 0 := by
    intro he
    have hw : w = 0 := e.injective (he.trans e.map_zero.symm)
    exact hz (congrArg Subtype.val hw)
  obtain ⟨i, hi⟩ : ∃ i : Fin r, e w i ≠ 0 := by
    by_contra! he
    exact ew (funext he)
  let j : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  refine ⟨j, ?_⟩
  rw [linear_expansion (row j) z]
  have erow : row j = Subspace.dualLift W (localRow i) := dif_pos i.isLt
  rw [erow]
  change Subspace.dualLift W (localRow i) (w : Coordinates n) ≠ 0
  rw [Subspace.dualLift_of_subtype]
  exact hi

theorem smallSupport_iff_finrank {n k : ℕ} (W : Submodule ℂ (Coordinates n)) :
    SmallSupport n k (projectivize W) ↔ Module.finrank ℂ W ≤ k + 1 :=
  ⟨rank_le_of_small W, small_of_rank_le W⟩

end W863LinearPlanes
