import BSDResearch.RegisteredBasisChange

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-! The matrix–Northcott lemmas below are backported from Tau Ceti, commit 4d3f3c89a8fc2a8aff0ea481b5e733c0ee0984cc, blob 64664c3adf7e280eacfab8fd1b422d159f52828c. -/

namespace Matrix

open scoped Matrix

variable {ι : Type*} [Fintype ι]

/-- A symmetric real matrix is positive semidefinite if its quadratic form has the Northcott
property on the integer lattice. -/
theorem IsSymm.posSemidef_of_northcott {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hN : Northcott (fun z : ι → ℤ ↦
      (fun i ↦ (z i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (z i : ℝ)))) : A.PosSemidef := by
  classical
  let := hN
  let q : (ι → ℝ) → ℝ := fun x ↦ x ⬝ᵥ A *ᵥ x
  have hcont : Continuous q := by
    unfold q Matrix.mulVec dotProduct
    fun_prop
  have hsmul (t : ℝ) (x : ι → ℝ) : q (t • x) = t ^ 2 * q x := by
    simp [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two,
      mul_assoc]
  have hint (z : ι → ℤ) : 0 ≤ q (fun i ↦ (z i : ℝ)) := by
    by_contra hz
    have hzneg := lt_of_not_ge hz
    have hzne : z ≠ 0 := by
      intro h
      simp [h, q] at hzneg
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
    have hfinite : (Set.univ : Set ℤ).Finite := by
      refine (Northcott.finite_le (h := fun z : ι → ℤ ↦ q (fun i ↦ (z i : ℝ))) 0).of_injOn
        (f := fun n : ℤ ↦ n • z) ?_ ?_
      · intro n _
        have heq : (fun i ↦ ((n • z) i : ℝ)) = (n : ℝ) • (fun i ↦ (z i : ℝ)) := by
          ext i
          simp
        simp only [Set.mem_ofPred_eq]
        rw [heq, hsmul]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hzneg.le
      · intro n _ m _ h
        exact mul_right_cancel₀ hi (by simpa using congrFun h i)
    exact Set.infinite_univ hfinite
  have hnonneg (x : ι → ℝ) : 0 ≤ q x := by
    refine (DenseRange.piMap (fun _ : ι ↦ Rat.denseRange_cast)).induction_on x
      (isClosed_le continuous_const hcont) ?_
    intro y
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors ℤ) y
    choose z hz using hd
    have heq : (fun i ↦ (z i : ℝ)) = (d : ℤ) • (fun i ↦ (y i : ℝ)) := by
      ext i
      simpa [Algebra.smul_def] using congrArg (fun r : ℚ ↦ (r : ℝ)) (hz i)
    have h := hint z
    rw [heq, ← Int.cast_smul_eq_zsmul ℝ, hsmul] at h
    exact nonneg_of_mul_nonneg_right h
      (sq_pos_of_ne_zero (by exact_mod_cast (nonZeroDivisors.ne_zero d.property)))
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using hA) ?_
  simpa [q] using hnonneg

/-- Integer-lattice Northcott finiteness precludes a nonzero real null direction. -/
theorem IsSymm.eq_zero_of_mulVec_eq_zero_of_northcott {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hN : Northcott (fun z : ι → ℤ ↦
      (fun i ↦ (z i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (z i : ℝ))))
    {x : ι → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  classical
  let := hN
  let q : (ι → ℝ) → ℝ := fun x ↦ x ⬝ᵥ A *ᵥ x
  have hcont : Continuous q := by
    unfold q Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact
    (Set.Icc (fun _ : ι ↦ (-1 : ℝ)) 0)).bddAbove_image hcont.continuousOn
  have hs : Set.Finite {z : ι → ℤ | q (fun i ↦ (z i : ℝ)) ≤ C} :=
    Northcott.finite_le C
  let r : ℝ → ι → ℤ := fun t i ↦ ⌊t * x i⌋
  -- Rounding leaves an error in the compact cube [-1, 0]^ι. The null direction
  -- contributes neither a square term nor a cross term, by symmetry.
  have hr : ∀ t, r t ∈ {z : ι → ℤ | q (fun i ↦ (z i : ℝ)) ≤ C} := by
    intro t
    let e : ι → ℝ := (fun i ↦ (r t i : ℝ)) - t • x
    have he : e ∈ Set.Icc (fun _ : ι ↦ (-1 : ℝ)) 0 := by
      constructor <;> intro i
      · have := Int.lt_floor_add_one (t * x i)
        dsimp [e, r]
        linarith
      · exact sub_nonpos.mpr (Int.floor_le (t * x i))
    have hcross : x ⬝ᵥ A *ᵥ (fun i ↦ (r t i : ℝ)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hx, zero_dotProduct]
    have hq : q e = q (fun i ↦ (r t i : ℝ)) := by
      simp [q, e, mulVec_sub, mulVec_smul, hx, sub_dotProduct, smul_dotProduct, hcross]
    simpa only [Set.mem_ofPred_eq, hq] using hC (Set.mem_image_of_mem q he)
  ext i
  by_contra hi
  -- If a null vector has a nonzero coordinate, its rounded multiples attain every
  -- integer in that coordinate, contradicting the finite quadratic sublevel set.
  apply Set.infinite_univ (α := ℤ)
  refine (hs.image (fun z ↦ z i)).subset ?_
  intro z _
  refine ⟨r ((z : ℝ) / x i), hr _, ?_⟩
  simp [r, div_mul_cancel₀ _ hi]

/-- A symmetric real matrix is positive definite if its quadratic form has the Northcott
property on the integer lattice. No rationality assumption on its entries is needed. -/
theorem IsSymm.posDef_of_northcott {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hN : Northcott (fun z : ι → ℤ ↦
      (fun i ↦ (z i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (z i : ℝ)))) : A.PosDef := by
  classical
  apply (hA.posSemidef_of_northcott hN).posDef_iff_det_ne_zero.mpr
  intro hdet
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hA.eq_zero_of_mulVec_eq_zero_of_northcott hN hAv)

end Matrix


/- The exact-height Northcott argument in this section is credited to
@Zrix790 (desk notes 998409 and 1002119), using @coulterj's bound from
note 717745. Here that bound follows from the compiled Stoll backport. -/
namespace OMA.BSDDuplication
open WeierstrassCurve
open scoped Classical
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
variable {K : Type*} [Field K] [NumberField K]

theorem uniform_duplication (E : Affine K) [E.IsElliptic] :
    ∃ C : ℝ, ∀ P : E.Point, |xHeight ((2 : ℕ) • P) - 4 * xHeight P| ≤ C := by
  obtain ⟨C, hC⟩ := Affine.approx_parallelogram_law E
  have heq (P : E.Point) : P.mwHeight = xHeight P := by
    rw [Affine.Point.mwHeight_eq_logHeight₁]
    cases P with
    | zero => simp [Affine.Point.xRep, xHeight]
    | some x y h => rfl
  refine ⟨C, fun P ↦ ?_⟩
  have h := hC P P
  simp only [heq, sub_self, show xHeight (0 : E.Point) = 0 from rfl, add_zero] at h
  rw [two_nsmul]
  convert h using 2 <;> ring
end OMA.BSDDuplication

namespace OMA.BSDHeightLimit

open WeierstrassCurve Filter
open scoped Classical Topology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]

noncomputable def approximation (P : E.Point) (n : ℕ) : ℝ :=
  xHeight ((2 ^ n : ℕ) • P) / (4 : ℝ) ^ n

omit [E.IsElliptic] in
lemma approximation_step {C : ℝ}
    (hC : ∀ Q : E.Point, |xHeight ((2 : ℕ) • Q) - 4 * xHeight Q| ≤ C)
    (P : E.Point) (n : ℕ) :
    dist (approximation P n) (approximation P (n + 1)) ≤ (C / 4) * (1 / 4 : ℝ) ^ n := by
  let Q := (2 ^ n : ℕ) • P
  have hd : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • Q := by
    rw [pow_succ, mul_nsmul]
  rw [dist_comm, Real.dist_eq, approximation, approximation, hd, pow_succ]
  change |xHeight ((2 : ℕ) • Q) / (4 ^ n * 4) - xHeight Q / 4 ^ n| ≤ _
  have hdiff : xHeight ((2 : ℕ) • Q) / (4 ^ n * 4) - xHeight Q / 4 ^ n =
      (xHeight ((2 : ℕ) • Q) - 4 * xHeight Q) / (4 ^ n * 4) := by ring
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (4 : ℝ) ^ n * 4)]
  calc
    _ ≤ C / (4 ^ n * 4) := div_le_div_of_nonneg_right (hC Q) (by positivity)
    _ = _ := by rw [div_pow, one_pow]; ring

theorem approximation_tendsto (P : E.Point) :
    Tendsto (approximation P) atTop (𝓝 (canonicalHeight P)) := by
  obtain ⟨C, hC⟩ := OMA.BSDDuplication.uniform_duplication E
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4 : ℝ) (C / 4) (by norm_num) (approximation_step hC P))
  have he : canonicalHeight P = a := ha.limUnder_eq
  exact he.symm ▸ ha

theorem approximation_error {C : ℝ}
    (hC : ∀ Q : E.Point, |xHeight ((2 : ℕ) • Q) - 4 * xHeight Q| ≤ C)
    (P : E.Point) (n : ℕ) :
    |approximation P n - canonicalHeight P| ≤ C / (3 * 4 ^ n) := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) (C / 4) (by norm_num)
    (approximation_step hC P) (approximation_tendsto P) n
  rw [Real.dist_eq] at h
  calc
    _ ≤ _ := h
    _ = _ := by rw [div_pow, one_pow]; ring

end OMA.BSDHeightLimit

open WeierstrassCurve Height Filter
open scoped Classical Topology
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture OMA.BSDHeightLimit

namespace OMA.BSDNorthcott

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

theorem finite_xHeight_le (B : ℝ) : {P : E.Point | xHeight P ≤ B}.Finite := by
  let s := {x : K | logHeight₁ x ≤ B}
  have hs : s.Finite := NumberField.finite_setOfPred_logHeight₁_le K B
  apply Set.Finite.of_finite_fibers (fun P : E.Point => P.xRep)
  · apply ((hs.image (fun x : K => ![x, 1])).insert ![1, 0]).subset
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => exact Set.mem_insert _ _
    | some x y h => exact .inr ⟨x, hP, rfl⟩
  · rintro _ ⟨P, _, rfl⟩
    apply (Set.toFinite ({P, -P} : Set E.Point)).subset
    intro Q hQ
    exact Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hQ.2

variable [E.IsElliptic]

theorem finite_canonicalHeight_le (B : ℝ) :
    {P : E.Point | canonicalHeight P ≤ B}.Finite := by
  obtain ⟨C, hC⟩ := OMA.BSDDuplication.uniform_duplication E
  apply (finite_xHeight_le (E := E) (B + C / 3)).subset
  intro P hP
  have err := (abs_le.mp (approximation_error hC P 0)).2
  simp [approximation] at err
  change canonicalHeight P ≤ B at hP
  change xHeight P ≤ B + C / 3
  linarith

end OMA.BSDNorthcott


namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing

open WeierstrassCurve Matrix
open scoped Classical Matrix BigOperators
variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]

theorem pairing_diagonal (X : E.Point) : pairing X X = canonicalHeight X := by
  have h := height_parallelogram X X
  rw [sub_self, height_zero, add_zero] at h
  unfold pairing
  linarith

/-- The integer quadratic form in the Gram matrix on a lift tuple computes
the exact registered height of its corresponding integer linear combination. -/
theorem gram_quadraticForm_int {r : ℕ} (P : Fin r → E.Point) (z : Fin r → ℤ) :
    (fun i ↦ (z i : ℝ)) ⬝ᵥ gram P *ᵥ (fun i ↦ (z i : ℝ)) =
      canonicalHeight (∑ i, z i • P i) := by
  let M : Matrix (Fin r) (Fin 1) ℤ := fun i _ ↦ z i
  have h := congrArg (fun N : Matrix (Fin 1) (Fin 1) ℝ ↦ N 0 0) (gram_transformTuple P M)
  have hM : M.map (Int.castRingHom ℝ) = (fun i _ ↦ (z i : ℝ)) := by
    ext i j
    rfl
  rw [hM, Matrix.mul_assoc] at h
  simpa only [gram, transformTuple, M, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.mulVec, dotProduct, pairing_diagonal] using h.symm

/-- Positive definiteness for any tuple representing an integral basis of
the Mordell–Weil quotient. Northcott finiteness controls all real null directions. -/
theorem gram_posDef_of_basis_lifts {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))
    (P : Fin r → E.Point) (hP : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) :
    (gram P).PosDef := by
  have hs : (gram P).IsSymm := by
    ext i j
    exact pairing_comm (P j) (P i)
  let combine (z : Fin r → ℤ) : E.Point := ∑ i, z i • P i
  have key (z : Fin r → ℤ) :
      (Submodule.torsion ℤ E.Point).mkQ (combine z) = b.equivFun.symm z := by
    simp only [combine, map_sum, map_zsmul, hP, Module.Basis.equivFun_symm_apply]
  have hinj : Function.Injective combine := by
    intro x y h
    apply b.equivFun.symm.injective
    rw [← key, ← key, h]
  apply hs.posDef_of_northcott
  refine ⟨fun C ↦ ?_⟩
  simp_rw [gram_quadraticForm_int]
  exact (OMA.BSDNorthcott.finite_canonicalHeight_le (E := E) C).preimage hinj.injOn

/-- The registered regulator factor is strictly positive for every finite
basis and every lift tuple supplied by the WP statement. -/
theorem regulator_pos_of_basis_lifts {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))
    (P : Fin r → E.Point) (hP : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i) :
    0 < regulator P := by
  change 0 < |(gram P).det|
  exact (gram_posDef_of_basis_lifts b P hP).det_pos.trans_le (le_abs_self _)

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.gram_quadraticForm_int
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.gram_posDef_of_basis_lifts
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.regulator_pos_of_basis_lifts
