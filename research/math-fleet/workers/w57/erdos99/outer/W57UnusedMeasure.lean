import W57UnusedArea
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set MeasureTheory Metric EuclideanGeometry EstablishedExternalResults
open scoped Classical BigOperators ENNReal

namespace W57.UnusedMeasure

/-- The integral of a weight is at most the fundamental-cell measure times
a uniform bound on its finite sums along translated orbits. -/
theorem weighted_cell_bound {G E : Type*} [AddGroup G] [Countable G]
    [AddAction G E] [MeasurableSpace E] {μ : Measure E}
    [MeasurableConstVAdd G E] [VAddInvariantMeasure G E μ]
    {P : Set E} (hP : IsAddFundamentalDomain G P μ)
    {f : E → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (hcap : ∀ x : E, ∀ S : Finset G, ∑ g ∈ S, f (g +ᵥ x) ≤ c) :
    (∫⁻ x, f x ∂μ) ≤ c * μ P := by
  have hm (g : G) : Measurable (fun x : E => f (g +ᵥ x)) :=
    hf.comp (measurable_const_vadd g)
  rw [hP.lintegral_eq_tsum'' f,← lintegral_tsum (fun g => (hm g).aemeasurable)]
  calc
    (∫⁻ x in P, ∑' g : G, f (g +ᵥ x) ∂μ) ≤ ∫⁻ _ in P, c ∂μ := by
      apply lintegral_mono
      intro x
      change (∑' g : G, f (g +ᵥ x)) ≤ c
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le (hcap x)
    _ = c * μ P := by simp

/-- A uniform cap on the number of orbit points of a measurable set bounds its area. -/
theorem area_le_of_finite_counts {G E : Type*} [AddGroup G] [Countable G]
    [AddAction G E] [MeasurableSpace E] {μ : Measure E}
    [MeasurableConstVAdd G E] [VAddInvariantMeasure G E μ]
    {P U : Set E} (hP : IsAddFundamentalDomain G P μ) (hU : MeasurableSet U) (N : ℕ)
    (hcap : ∀ x : E, ∀ S : Finset G, (S.filter (fun g => g +ᵥ x ∈ U)).card ≤ N) :
    μ U ≤ (N : ℝ≥0∞) * μ P := by
  classical
  let f : E → ℝ≥0∞ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hU
  have h := weighted_cell_bound hP hf (c := (N:ℝ≥0∞)) (by
    intro x S
    have he : (∑ g ∈ S, f (g +ᵥ x)) = ((S.filter (fun g => g +ᵥ x ∈ U)).card : ℝ≥0∞) := by
      calc
        _ = ∑ g ∈ S.filter (fun g => g +ᵥ x ∈ U), (1 : ℝ≥0∞) := by
          simp only [Finset.sum_filter,f,Set.indicator_apply]
        _ = _ := by simp
    rw [he]
    exact_mod_cast hcap x S)
  simpa [f,lintegral_indicator hU] using h

/-- The available region after deleting H. -/
def available (K : Set ℝ²) (S : Finset ℝ²) : Set ℝ² :=
  interior K ∩ ⋂ p : ↥S, {x | 1 ≤ dist (p : ℝ²) x}

theorem measurable_available (K : Set ℝ²) (S : Finset ℝ²) : MeasurableSet (available K S) := by
  apply isOpen_interior.measurableSet.inter
  exact MeasurableSet.iInter fun p : ↥S =>
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet

/-- The optimizer bound applies to every countable one-separated translation
lattice which has a fundamental cell for plane volume. -/
theorem optimizer_area_le_cell {A H : Finset ℝ²} {K P : Set ℝ²} (L : AddSubgroup ℝ²)
    [Countable L] (hP : IsAddFundamentalDomain L P volume)
    (hL : ∀ u v : L, u ≠ v → 1 ≤ dist (u : ℝ²) (v : ℝ²))
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hAK : (A : Set ℝ²) ⊆ K)
    (hK : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ diam (A : Set ℝ²)) :
    volume (available K (A \ H)) ≤ ((H.card-1 : ℕ) : ℝ≥0∞) * volume P := by
  classical
  apply area_le_of_finite_counts hP (measurable_available _ _)
  intro x S
  let T := S.filter (fun g : L => g +ᵥ x ∈ available K (A \ H))
  let place (g : L) : ℝ² := (g : ℝ²) + x
  let X := T.image place
  have hinj : Function.Injective place := fun a b h => Subtype.ext (add_right_cancel h)
  have he : X.card = T.card := Finset.card_image_of_injective _ hinj
  have hregion {p : ℝ²} (hp : p ∈ X) : p ∈ available K (A \ H) := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hg).2
  have hc := W57.UnusedArea.finite_filling_lt_cover (X := X) hA hmin hHA hcover hAK hK
    (fun _ hp => (hregion hp).1) (by
      intro p hp q hq hpq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      change 1 ≤ dist ((u:ℝ²)+x) ((v:ℝ²)+x)
      rw [dist_add_right]
      exact hL u v (fun h => hpq (congrArg place h))) (by
      intro p hp q hq
      exact Set.mem_iInter.mp (hregion hq).2 ⟨p,hp⟩)
  change T.card ≤ H.card-1
  omega

#print axioms weighted_cell_bound
#print axioms area_le_of_finite_counts
#print axioms optimizer_area_le_cell

noncomputable def triVec : Fin 2 → ℝ² :=
  ![WithLp.toLp 2 ![1,0],WithLp.toLp 2 ![1/2,Real.sqrt 3/2]]

private theorem triVec_independent : LinearIndependent ℝ triVec := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hx := congrArg (fun p : ℝ² => p 0) hc
  have hy := congrArg (fun p : ℝ² => p 1) hc
  change c 0*1+c 1*(1/2)=0 at hx
  change c 0*0+c 1*(Real.sqrt 3/2)=0 at hy
  have h1 : c 1 = 0 := (mul_eq_zero.mp (by linarith only [hy] : c 1*(Real.sqrt 3/2)=0)).resolve_right
    (by positivity)
  fin_cases i
  · change c 0 = 0
    linarith only [hx,h1]
  · exact h1

noncomputable def triBasis : Module.Basis (Fin 2) ℝ ℝ² :=
  basisOfLinearIndependentOfCardEqFinrank triVec_independent (by simp)

private theorem triBasis_apply (i : Fin 2) : triBasis i = triVec i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank triVec_independent (by simp)) i

private theorem tri_cell : volume (ZSpan.fundamentalDomain triBasis) =
    ENNReal.ofReal (Real.sqrt 3/2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hunit : volume (ZSpan.fundamentalDomain e.toBasis) = 1 :=
    (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)).trans
      e.volume_parallelepiped
  have hd : e.toBasis.det (fun i => triBasis i) = Real.sqrt 3/2 := by
    rw [Module.Basis.det_apply,Matrix.det_fin_two]
    simp [e,Module.Basis.toMatrix_apply,triBasis_apply,triVec]
  rw [ZSpan.measure_fundamentalDomain triBasis volume e.toBasis,hunit,mul_one,hd,
    abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3/2)]

private noncomputable abbrev triGroup := (Submodule.span ℤ (Set.range (fun i => triBasis i))).toAddSubgroup

private theorem tri_sep (u v : triGroup) (hne : u ≠ v) : 1 ≤ dist (u:ℝ²) (v:ℝ²) := by
  have hs : (u:ℝ²) - (v:ℝ²) ∈ Submodule.span ℤ (Set.range (fun i => triBasis i)) :=
    (Submodule.span ℤ _).sub_mem u.property v.property
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hs
  rw [Fin.sum_univ_two] at hc
  have hpos : 0 < (c 0)^2 + (c 1)^2 := by
    by_cases ha : c 0 = 0
    · have hb : c 1 ≠ 0 := by
        intro h
        rw [ha,h,zero_smul,zero_smul,zero_add] at hc
        exact hne (Subtype.ext (sub_eq_zero.mp hc.symm))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
  have hq : 1 ≤ (c 0)^2 + (c 0)*(c 1) + (c 1)^2 := by
    have : 0 < (c 0)^2 + (c 0)*(c 1) + (c 1)^2 := by nlinarith only [hpos,sq_nonneg (c 0+c 1)]
    omega
  have he : (u:ℝ²) - (v:ℝ²) =
      WithLp.toLp 2 ![(c 0:ℝ)+(c 1:ℝ)/2,(c 1:ℝ)*Real.sqrt 3/2] := by
    rw [← hc]
    ext i
    fin_cases i <;> simp [triBasis_apply,triVec,PiLp.add_apply,PiLp.smul_apply] <;> ring
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) dist_nonneg).mp
  rw [one_pow,dist_eq_norm,he,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  change 1 ≤ ((c 0:ℝ)+(c 1:ℝ)/2)^2 + ((c 1:ℝ)*Real.sqrt 3/2)^2
  have hq' : (1:ℝ) ≤ (c 0:ℝ)^2+(c 0:ℝ)*(c 1:ℝ)+(c 1:ℝ)^2 := by exact_mod_cast hq
  calc
    _ ≤ _ := hq'
    _ = _ := by linear_combination (-((c 1:ℝ)^2)/4)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

/-- The exact triangular-lattice area bound for the available part of any
diameter-preserving planar container of an actual optimizer. -/
theorem optimizer_triangular_area {A H : Finset ℝ²} {K : Set ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H)
    (hAK : (A : Set ℝ²) ⊆ K)
    (hK : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ diam (A : Set ℝ²)) :
    volume (available K (A \ H)) ≤ ((H.card-1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 3/2) := by
  let coords (c : Fin 2 → ℤ) : ℝ² := ∑ i, c i • triBasis i
  have hc : (triGroup : Set ℝ²).Countable := (Set.countable_range coords).mono (by
    intro x hx
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx)
  letI : Countable triGroup := hc
  rw [← tri_cell]
  exact optimizer_area_le_cell triGroup (ZSpan.isAddFundamentalDomain' triBasis volume) tri_sep
    hA hmin hHA hcover hAK hK

#print axioms optimizer_triangular_area

/-- Available area in the original hull of a global optimizer, with no
geometric input besides the validity of the diameter cover. -/
theorem convexHull_area {A H : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A)
    (hHA : H ⊆ A)
    (hcover : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → p ∈ H ∨ q ∈ H) :
    volume (available (convexHull ℝ (A : Set ℝ²)) (A \ H)) ≤
      ((H.card-1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 3/2) := by
  apply optimizer_triangular_area hA hmin hHA hcover (subset_convexHull ℝ _)
  intro p hp q hq
  have h := dist_le_diam_of_mem (isBounded_convexHull.2 A.finite_toSet.isBounded) hp hq
  rwa [convexHull_diam] at h

#print axioms convexHull_area

end W57.UnusedMeasure
