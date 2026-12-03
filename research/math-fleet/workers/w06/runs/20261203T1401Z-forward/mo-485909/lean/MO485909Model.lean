import MO485909Defs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped Matrix.Norms.L2Operator Topology ComplexOrder ENNReal
open Filter

namespace OMA.S_mo_485909

def BlockPositive (a : Algebra) : Prop := ∀ j, (a j).PosSemidef

noncomputable def blockMass (a : Algebra) (j : ℕ) : ℝ≥0∞ :=
  (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (a j).trace.re

theorem trace_eq_sum_mass (a : Algebra) : trace a = ∑' j, blockMass a j := rfl

theorem trace_add_positive {a b : Algebra} (ha : BlockPositive a) (hb : BlockPositive b) :
    trace (a + b) = trace a + trace b := by
  rw [trace_eq_sum_mass, trace_eq_sum_mass, trace_eq_sum_mass, ← ENNReal.tsum_add]
  congr 1
  funext j
  change _ * ENNReal.ofReal ((a j + b j).trace.re) = _ * _ + _ * _
  rw [Matrix.trace_add, Complex.add_re, ENNReal.ofReal_add
    (Complex.nonneg_iff.mp (ha j).trace_nonneg).1
    (Complex.nonneg_iff.mp (hb j).trace_nonneg).1, mul_add]

theorem trace_star_mul_eq_mul_star (a : Algebra) : trace (star a * a) = trace (a * star a) := by
  unfold trace
  congr 1
  funext j
  change _ * ENNReal.ofReal (star (a j) * a j).trace.re =
    _ * ENNReal.ofReal (a j * star (a j)).trace.re
  rw [Matrix.trace_mul_comm]

theorem trace_zero_iff_of_positive {a : Algebra} (ha : BlockPositive a) :
    trace a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hj := ENNReal.tsum_eq_zero.mp h
    apply lp.ext
    funext j
    apply (ha j).trace_eq_zero_iff.mp
    apply Complex.ext
    · have hz : ENNReal.ofReal (a j).trace.re = 0 := by
        rcases mul_eq_zero.mp (hj j) with hz | hz
        · simp at hz
        · exact hz
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (Complex.nonneg_iff.mp (ha j).trace_nonneg).1
    · exact (Complex.nonneg_iff.mp (ha j).trace_nonneg).2.symm
  · rintro rfl
    simp [trace]

/-- Central truncations of a bounded family to finitely many matrix summands. -/
noncomputable def truncateBlocks (F : Finset ℕ) (a : Algebra) : Algebra :=
  ⟨fun j => if j ∈ F then a j else 0, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ F
    · simpa [hj] using lp.norm_apply_le_norm ENNReal.top_ne_zero a j
    · simp [hj]⟩⟩

@[simp] theorem truncateBlocks_apply (F : Finset ℕ) (a : Algebra) (j : ℕ) :
    truncateBlocks F a j = if j ∈ F then a j else 0 := rfl

theorem trace_truncateBlocks (F : Finset ℕ) (a : Algebra) :
    trace (truncateBlocks F a) = ∑ j ∈ F, blockMass a j := by
  rw [trace_eq_sum_mass, tsum_eq_sum (s := F)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [blockMass, hj]
  · intro j hj
    simp [blockMass, hj]

theorem trace_truncateBlocks_finite (F : Finset ℕ) (a : Algebra) :
    trace (truncateBlocks F a) < ⊤ := by
  rw [trace_truncateBlocks, ENNReal.sum_lt_top]
  intro j _
  dsimp [blockMass]
  finiteness

theorem trace_eq_iSup_truncateBlocks (a : Algebra) :
    trace a = ⨆ F : Finset ℕ, trace (truncateBlocks F a) := by
  simp_rw [trace_truncateBlocks]
  exact ENNReal.tsum_eq_iSup_sum

theorem truncateBlocks_positive {a : Algebra} (ha : BlockPositive a) (F : Finset ℕ) :
    BlockPositive (truncateBlocks F a) ∧ BlockPositive (a - truncateBlocks F a) := by
  constructor <;> intro j
  · by_cases hj : j ∈ F <;> simp [hj, ha j, Matrix.PosSemidef.zero]
  · change (a j - truncateBlocks F a j).PosSemidef
    by_cases hj : j ∈ F <;> simp [hj, ha j, Matrix.PosSemidef.zero]

/-- Normality test for arbitrary directed nets. Positive increasing strong limits have
increasing block trace and converge on every diagonal matrix coefficient. -/
theorem trace_normal_blockNet {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra)
    (hmono : ∀ j, Monotone fun i => ((a i) j).trace.re)
    (hcoeff : ∀ j (k : Fin (2 ^ j)),
      Tendsto (fun i => (((a i) j) k k).re) atTop (𝓝 ((b j) k k).re)) :
    trace b = ⨆ i, trace (a i) := by
  have htr (j : ℕ) : Tendsto (fun i => ((a i) j).trace.re) atTop (𝓝 (b j).trace.re) := by
    simpa [Matrix.trace, Complex.re_sum] using
      (tendsto_finsetSum Finset.univ (fun k _ => hcoeff j k))
  have hmass (j : ℕ) : Tendsto (fun i => blockMass (a i) j) atTop (𝓝 (blockMass b j)) := by
    exact ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htr j))
      (Or.inr (by simp))
  apply le_antisymm
  · rw [trace_eq_sum_mass, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    apply le_of_tendsto' (tendsto_finsetSum F (fun j _ => hmass j))
    intro i
    exact (ENNReal.sum_le_tsum F).trans (le_iSup (fun i => trace (a i)) i)
  · apply iSup_le
    intro i
    apply ENNReal.tsum_le_tsum
    intro j
    simpa only [mul_comm] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hmono j).ge_of_tendsto (htr j) i))
        ((2 ^ j : ℝ≥0∞)⁻¹))

noncomputable abbrev ModelFiber (j : ℕ) := EuclideanSpace ℂ (Fin (2 ^ j))
noncomputable abbrev ModelHilbert := lp ModelFiber 2

noncomputable abbrev fiberEquiv (j : ℕ) :=
  Matrix.toEuclideanCLM (n := Fin (2 ^ j)) (𝕜 := ℂ)

noncomputable def blockAction (a : Algebra) : ModelHilbert →L[ℂ] ModelHilbert :=
  lp.mapCLM 2 (fun j => (fiberEquiv j) (a j)) (norm_nonneg a)
    (fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero a j)

@[simp] theorem blockAction_apply (a : Algebra) (x : ModelHilbert) (j : ℕ) :
    (blockAction a x) j = (fiberEquiv j) (a j) (x j) := rfl

noncomputable def fiberCut (j : ℕ) : ModelHilbert →L[ℂ] ModelHilbert :=
  (lp.singleContinuousLinearMap ℂ ModelFiber 2 j).comp (lp.evalCLM ℂ ModelFiber 2 j)

@[simp] theorem fiberCut_apply (j : ℕ) (x : ModelHilbert) :
    fiberCut j x = lp.single 2 j (x j) := rfl

theorem fiberCut_selfAdjoint (j : ℕ) : star (fiberCut j) = fiberCut j := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp [lp.inner_single_left, lp.inner_single_right]

/-- Concrete von Neumann algebra on the Hilbert orthogonal sum. -/
noncomputable def operatorModel : VonNeumannAlgebra ModelHilbert where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range fiberCut)
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem fiberCut_commutes (a : Algebra) (j : ℕ) :
    fiberCut j * blockAction a = blockAction a * fiberCut j := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  change lp.single (E := ModelFiber) 2 j ((fiberEquiv j) (a j) (x j)) i =
    (fiberEquiv i) (a i) (lp.single (E := ModelFiber) 2 j (x j) i)
  by_cases h : i = j
  · subst i
    rw [lp.single_apply_self, lp.single_apply_self]
  · simp [lp.single_apply_ne, h]

theorem blockAction_mem (a : Algebra) : blockAction a ∈ operatorModel := by
  apply (StarSubalgebra.mem_centralizer_iff ℂ).2
  rintro _ ⟨j, rfl⟩
  exact ⟨fiberCut_commutes a j, by simpa [fiberCut_selfAdjoint] using fiberCut_commutes a j⟩

noncomputable def fiberCompression (T : ModelHilbert →L[ℂ] ModelHilbert) (j : ℕ) :
    ModelFiber j →L[ℂ] ModelFiber j :=
  (lp.evalCLM ℂ ModelFiber 2 j).comp (T.comp (lp.singleContinuousLinearMap ℂ ModelFiber 2 j))

theorem fiberCompression_norm_le (T : ModelHilbert →L[ℂ] ModelHilbert) (j : ℕ) :
    ‖fiberCompression T j‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(T (lp.single 2 j v)) j‖ ≤ _
  calc
    _ ≤ ‖T (lp.single 2 j v)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖ * ‖lp.single 2 j v‖ := T.le_opNorm _
    _ = _ := by rw [lp.norm_single (by norm_num)]

noncomputable def compressionFamily (T : ModelHilbert →L[ℂ] ModelHilbert) : Algebra :=
  ⟨fun j ↦ (fiberEquiv j).symm (fiberCompression T j), memℓp_infty ⟨‖T‖, by
    rintro _ ⟨j, rfl⟩
    change ‖(fiberEquiv j) ((fiberEquiv j).symm (fiberCompression T j))‖ ≤ _
    simpa using fiberCompression_norm_le T j⟩⟩

theorem compressionFamily_blockAction (a : Algebra) : compressionFamily (blockAction a) = a := by
  apply lp.ext
  funext j
  apply (fiberEquiv j).injective
  change (fiberEquiv j) ((fiberEquiv j).symm (fiberCompression (blockAction a) j)) = _
  rw [StarAlgEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  change (fiberEquiv j) (a j) ((lp.single 2 j v) j) = _
  rw [lp.single_apply_self]
  rfl

theorem blockAction_compressionFamily {T : ModelHilbert →L[ℂ] ModelHilbert}
    (hT : T ∈ operatorModel) : blockAction (compressionFamily T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  have hc := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hT (fiberCut j) ⟨j, rfl⟩).1
  have he := congrArg (fun S : ModelHilbert →L[ℂ] ModelHilbert => (S x) j) hc
  change (lp.single 2 j ((T x) j)) j = (T (lp.single 2 j (x j))) j at he
  rw [lp.single_apply_self] at he
  change (fiberEquiv j) ((fiberEquiv j).symm (fiberCompression T j)) (x j) = _
  rw [StarAlgEquiv.apply_symm_apply]
  exact he.symm

theorem blockAction_range : Set.range blockAction = (operatorModel : Set _) := by
  ext T
  constructor
  · rintro ⟨a, rfl⟩
    exact blockAction_mem a
  · intro h
    exact ⟨compressionFamily T, blockAction_compressionFamily h⟩

theorem blockAction_norm (a : Algebra) : ‖blockAction a‖ = ‖a‖ := by
  apply le_antisymm
  · exact lp.norm_mapCLM_le _ _ _ _
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro j
    have h := congrArg (fun z : Algebra => z j) (compressionFamily_blockAction a)
    rw [← h, Matrix.cstar_norm_def]
    change ‖(fiberEquiv j) ((fiberEquiv j).symm (fiberCompression (blockAction a) j))‖ ≤ _
    rw [StarAlgEquiv.apply_symm_apply]
    exact fiberCompression_norm_le _ _

theorem blockAction_mul (a b : Algebra) :
    blockAction (a * b) = blockAction a * blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j * b j) (x j) =
    (fiberEquiv j) (a j) ((fiberEquiv j) (b j) (x j))
  rw [map_mul]
  rfl

theorem blockAction_star (a : Algebra) : blockAction (star a) = star (blockAction a) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext j
  change inner ℂ ((fiberEquiv j) (star (a j)) (x j)) (y j) =
    inner ℂ (x j) ((fiberEquiv j) (a j) (y j))
  rw [map_star]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem trace_smul_positive (a : Algebra) (t : ℝ) (ht : 0 ≤ t) :
    trace ((t : ℂ) • a) = ENNReal.ofReal t * trace a := by
  rw [trace_eq_sum_mass, trace_eq_sum_mass, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  change _ * ENNReal.ofReal (((t : ℂ) • a j).trace.re) = _ * (_ * _)
  rw [Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ENNReal.ofReal_mul ht]
  ac_rfl

/-- Strong-operator convergence and increasing Loewner order imply the normality identity
for the weighted trace. The index type can be any nonempty directed preorder. -/
theorem trace_normal_strong {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra)
    (hmono : ∀ i l, i ≤ l → BlockPositive (a l - a i))
    (hSOT : ∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
      (𝓝 (blockAction b x))) : trace b = ⨆ i, trace (a i) := by
  apply trace_normal_blockNet
  · intro j i l hil
    have hp := Complex.nonneg_iff.mp ((hmono i l hil j).trace_nonneg)
    change 0 ≤ ((a l j - a i j).trace).re ∧ _ at hp
    simpa [Matrix.trace_sub] using hp.1
  · intro j k
    let v : ModelFiber j := WithLp.toLp 2 (Pi.single k (1 : ℂ))
    let x : ModelHilbert := lp.single 2 j v
    have hc : Continuous (fun y : ModelHilbert => ((y j) k).re) :=
      Complex.continuous_re.comp ((PiLp.continuous_apply _ _ k).comp
        (lp.evalCLM ℂ ModelFiber 2 j).continuous)
    have hdiag (c : Algebra) : (((blockAction c x) j) k).re = ((c j) k k).re := by
      change (((fiberEquiv j) (c j) ((lp.single 2 j v) j)) k).re = _
      rw [lp.single_apply_self]
      simp [fiberEquiv, v]
    have hl := hc.continuousAt.tendsto.comp (hSOT x)
    change Tendsto (fun i => (((blockAction (a i) x) j) k).re) atTop
      (𝓝 (((blockAction b x) j) k).re) at hl
    simp_rw [hdiag] at hl
    exact hl

theorem blockAction_one : blockAction 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (1 : Block j) (x j) = x j
  simp

theorem blockAction_add (a b : Algebra) :
    blockAction (a + b) = blockAction a + blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j + b j) (x j) = _
  rw [map_add]
  rfl

theorem blockAction_sub (a b : Algebra) :
    blockAction (a - b) = blockAction a - blockAction b := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (a j - b j) (x j) = _
  rw [map_sub]
  rfl

theorem blockAction_smul (c : ℂ) (a : Algebra) : blockAction (c • a) = c • blockAction a := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (fiberEquiv j) (c • a j) (x j) = _
  rw [map_smul]
  rfl

theorem single_adjoint_eq_eval (j : ℕ) :
    (lp.singleContinuousLinearMap ℂ ModelFiber 2 j).adjoint = lp.evalCLM ℂ ModelFiber 2 j := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x v
  change inner ℂ (x j) v = inner ℂ x (lp.single 2 j v)
  rw [lp.inner_single_right]

open scoped MatrixOrder in
theorem blockPositive_iff_operatorPositive (a : Algebra) :
    BlockPositive a ↔ (blockAction a).IsPositive := by
  constructor
  · intro ha
    choose y hy using fun j => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha j).nonneg
    let b : Algebra := ⟨y, memℓp_infty ⟨‖a‖ + 1, by
      rintro _ ⟨j, rfl⟩
      have hn := lp.norm_apply_le_norm ENNReal.top_ne_zero a j
      rw [hy j, CStarRing.norm_star_mul_self] at hn
      nlinarith [norm_nonneg a, sq_nonneg (‖y j‖ - 1)]⟩⟩
    have hab : a = star b * b := lp.ext (funext hy)
    rw [hab, blockAction_mul, blockAction_star]
    exact ContinuousLinearMap.isPositive_adjoint_comp_self _
  · intro ha j
    have hc := ha.adjoint_conj (lp.singleContinuousLinearMap ℂ ModelFiber 2 j)
    rw [single_adjoint_eq_eval] at hc
    have hcomp : (fiberCompression (blockAction a) j).IsPositive := hc
    have haction : fiberCompression (blockAction a) j = (fiberEquiv j) (a j) := by
      apply ContinuousLinearMap.ext
      intro v
      change (fiberEquiv j) (a j) ((lp.single 2 j v) j) = _
      rw [lp.single_apply_self]
    rw [haction] at hcomp
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hcomp)
    have he : a j = star ((fiberEquiv j).symm y) * (fiberEquiv j).symm y := calc
      a j = (fiberEquiv j).symm ((fiberEquiv j) (a j)) :=
        ((fiberEquiv j).symm_apply_apply _).symm
      _ = (fiberEquiv j).symm (star y * y) := congrArg (fun z => (fiberEquiv j).symm z) hy
      _ = (fiberEquiv j).symm (star y) * (fiberEquiv j).symm y :=
        (fiberEquiv j).symm.map_mul' _ _
      _ = _ := congrArg (fun z : Block j => z * (fiberEquiv j).symm y)
        ((fiberEquiv j).symm.map_star' y)
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_normal_operatorNet {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ι → Algebra) (b : Algebra) (hmono : Monotone (fun i => blockAction (a i)))
    (hSOT : ∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
      (𝓝 (blockAction b x))) : trace b = ⨆ i, trace (a i) := by
  apply trace_normal_strong a b _ hSOT
  intro i l hil
  rw [blockPositive_iff_operatorPositive, blockAction_sub]
  exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr (hmono hil))

/-- The explicit concrete von Neumann realization and the faithful normal semifinite
trace laws for the algebra used in the counterexample. The directed-net test is in
the Loewner order and the genuine strong operator topology of the representation. -/
structure ModelCertificate : Prop where
  image : Set.range blockAction = (operatorModel : Set _)
  injective : Function.Injective blockAction
  opNorm (a : Algebra) : ‖blockAction a‖ = ‖a‖
  unit : blockAction 1 = 1
  add (a b : Algebra) : blockAction (a + b) = blockAction a + blockAction b
  smul (c : ℂ) (a : Algebra) : blockAction (c • a) = c • blockAction a
  mul (a b : Algebra) : blockAction (a * b) = blockAction a * blockAction b
  adjoint (a : Algebra) : blockAction (star a) = star (blockAction a)
  positive (a : Algebra) : BlockPositive a ↔ (blockAction a).IsPositive
  additive {a b : Algebra} : BlockPositive a → BlockPositive b → trace (a+b) = trace a + trace b
  homogeneous (a : Algebra) (t : ℝ) : 0 ≤ t → trace ((t : ℂ) • a) = ENNReal.ofReal t * trace a
  tracial (a : Algebra) : trace (star a * a) = trace (a * star a)
  faithful {a : Algebra} : BlockPositive a → (trace a = 0 ↔ a = 0)
  normal {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (a : ι → Algebra)
    (b : Algebra) : Monotone (fun i => blockAction (a i)) →
      (∀ x : ModelHilbert, Tendsto (fun i => blockAction (a i) x) atTop
        (𝓝 (blockAction b x))) → trace b = ⨆ i, trace (a i)
  semifinite (a : Algebra) : BlockPositive a →
    (∀ F : Finset ℕ, BlockPositive (truncateBlocks F a) ∧
      BlockPositive (a - truncateBlocks F a) ∧ trace (truncateBlocks F a) < ⊤) ∧
      trace a = ⨆ F : Finset ℕ, trace (truncateBlocks F a)

theorem modelCertificate : ModelCertificate where
  image := blockAction_range
  injective := Function.LeftInverse.injective compressionFamily_blockAction
  opNorm := blockAction_norm
  unit := blockAction_one
  add := blockAction_add
  smul := blockAction_smul
  mul := blockAction_mul
  adjoint := blockAction_star
  positive := blockPositive_iff_operatorPositive
  additive := trace_add_positive
  homogeneous := trace_smul_positive
  tracial := trace_star_mul_eq_mul_star
  faithful := trace_zero_iff_of_positive
  normal := trace_normal_operatorNet
  semifinite a ha := ⟨fun F => ⟨(truncateBlocks_positive ha F).1,
    (truncateBlocks_positive ha F).2, trace_truncateBlocks_finite F a⟩,
    trace_eq_iSup_truncateBlocks a⟩

end OMA.S_mo_485909
