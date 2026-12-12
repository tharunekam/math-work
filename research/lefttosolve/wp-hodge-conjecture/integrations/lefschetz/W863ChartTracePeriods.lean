import W863TangentTracePeriods
import W863ProjectiveAtlas
import W863ArbitraryHolLift

/-! Candidate: ordinary period comparison needs only real tangent factorization
through an actual immersion chart. Complex-linearity is needed for weight
transport; the verified complex-linear factor also gives the direct all-lifts
comparison below. No native verdict for this module. -/
namespace W863ChartTracePeriods

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas
open W863TangentFactorization W863TangentTracePeriods W863ArbitraryHolLift Set Filter
open scoped Topology ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}
  {form other : AmbientForm (HSpace n) j}

/-- The common intrinsic trace may be tested in registered immersion charts. -/
def SameChartTrace (X : Set (HSpace n)) (d : ℕ)
    (form other : AmbientForm (HSpace n) j) : Prop :=
  ∀ (c : Data d X) (p : HChartSpace d), p ∈ c.U →
    ∀ v : Fin j → HChartSpace d,
      form (c.geom p) (fun i => fderiv ℝ c.geom p (v i)) =
      other (c.geom p) (fun i => fderiv ℝ c.geom p (v i))

/-- A specified chart containing the value suffices for real factorization. -/
theorem factor_in_chart (c : Data d X)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A → HSpace n} {u : A} (hd : DifferentiableAt ℝ G u)
    (inside : ∀ᶠ x in 𝓝 u, G x ∈ X) (hV : G u ∈ c.V) :
    let p := c.coord (G u)
    p ∈ c.U ∧ c.geom p = G u ∧
      ∃ D : A →L[ℝ] HChartSpace d,
        fderiv ℝ G u = (fderiv ℝ c.geom p).comp D := by
  let v := c.coord ∘ G
  have here : ∀ᶠ x in 𝓝 u, G x ∈ X ∩ c.V :=
    inside.and (hd.continuousAt (c.openV.mem_nhds hV))
  have cv : ContinuousAt v u :=
    (c.continuousCoord _ here.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, here⟩)
  have germ : c.geom ∘ v =ᶠ[𝓝 u] G :=
    here.mono fun x hx => (c.section_on hx).2
  obtain ⟨hp, he⟩ := c.section_on here.self_of_nhds
  exact ⟨hp, he, W863TangentFactorization.factor (f := c.geom) (g := G)
    (v := v) (x := u) (c.injective _ hp) cv hd germ⟩

/-- Agreement in the immersion charts determines every real tangent
evaluation, including those of nonimmersive parametrizations. -/
theorem equal_on_param_of_chart (hX : SmoothProj n d X)
    (h : SameChartTrace X d form other)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A → HSpace n} {u : A} (hd : DifferentiableAt ℝ G u)
    (inside : ∀ᶠ x in 𝓝 u, G x ∈ X) (v : Fin j → A) :
    form (G u) (fun i => fderiv ℝ G u (v i)) =
      other (G u) (fun i => fderiv ℝ G u (v i)) := by
  let x : X := ⟨G u, inside.self_of_nhds⟩
  obtain ⟨c, hc⟩ := exists_center hX x
  have hV : G u ∈ c.V := by
    have hb := c.base_mem
    rw [hc] at hb
    exact hb
  let p := c.coord (G u)
  obtain ⟨hp, he, D, hD⟩ := factor_in_chart c hd inside hV
  change p ∈ c.U at hp
  change c.geom p = G u at he
  change fderiv ℝ G u = (fderiv ℝ c.geom p).comp D at hD
  rw [hD, ← he]
  exact h c p hp (fun i => D (v i))

/-- Equality of chart traces implies equality on holomorphic lifts of
every parameter dimension, without any closedness or character hypothesis. -/
theorem equal_on_lift_of_chart (hX : SmoothProj n d X)
    (h : SameChartTrace X d form other)
    {e : ℕ} {U : Set (HChartSpace e)} {g : HChartSpace e → Fin (n+1) → ℂ}
    (hg : HolLiftInto X U g) {u : HChartSpace e} (hu : u ∈ U)
    (v : Fin j → HChartSpace e) :
    form (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) =
      other (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) := by
  let x : X := ⟨projPt (g u), (hg.2.2 u hu).2⟩
  obtain ⟨c,hc⟩ := exists_center hX x
  have hV : projPt (g u) ∈ c.V := by
    have hb := c.base_mem
    rw [hc] at hb
    exact hb
  let p := c.coord (projPt (g u))
  obtain ⟨hp,he,D,hD⟩ := chart_tangent_factor c hg hu hV
  change p ∈ c.U at hp
  change c.geom p = projPt (g u) at he
  let T := fderiv ℝ c.geom p
  let A := fderiv ℝ (fun t => projPt (g t)) u
  have unrot (w : HChartSpace e) : T (D w) = A w :=
    (DFunLike.congr_fun hD w).symm
  have eq := h c p hp (fun i => D (v i))
  change form (c.geom p) (fun i => T (D (v i))) =
    other (c.geom p) (fun i => T (D (v i))) at eq
  simpa only [he, unrot] using eq

/-- The chart and all-lifts trace conditions are equivalent. -/
theorem sameTrace_iff (hX : SmoothProj n d X) :
    SameTrace (d := d) X form other ↔ SameChartTrace X d form other := by
  constructor
  · intro h c p hp
    exact h c.U c.z c.lift p hp
  · intro h U z hz p hp v
    exact equal_on_lift_of_chart hX h hz hp v

/-- The all-lifts trace condition in the registered chart dimension implies
the same trace condition in every holomorphic parameter dimension. -/
theorem sameTrace_any_dimension (hX : SmoothProj n d X)
    (h : SameTrace (d := d) X form other) (e : ℕ) :
    SameTrace (d := e) X form other := by
  intro U z hz p hp v
  exact equal_on_lift_of_chart hX ((sameTrace_iff hX).mp h) hz hp v

/-- Two ambient extensions with identical chart pullbacks have identical
periods on every registered supported smooth rational chain. -/
theorem period_eq_of_chart (hX : SmoothProj n d X)
    (h : SameChartTrace X d form other)
    (c : Chain j (HSpace n)) (inside : ChainIn X c)
    (smooth : IsSmoothChain c) : period form c = period other c :=
  W863TangentTracePeriods.period_eq hX ((sameTrace_iff hX).mpr h) c inside smooth

end W863ChartTracePeriods
