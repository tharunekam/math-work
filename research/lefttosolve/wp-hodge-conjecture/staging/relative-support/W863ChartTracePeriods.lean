import W863TangentTracePeriods
import W863ProjectiveAtlas

/-! Staged: ordinary period comparison needs only real tangent factorization
through an actual immersion chart. Complex-linearity is needed for weight
transport, not equality of two ambient extensions. No native verdict. -/
namespace W863ChartTracePeriods

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas
open W863TangentFactorization W863TangentTracePeriods Set Filter
open scoped Topology ContDiff

variable {n d j : ℕ} {X : Set (HSpace n)}
  {ω η : AmbientForm (HSpace n) j}

/-- The common intrinsic trace may be tested in registered immersion charts. -/
def SameChartTrace (X : Set (HSpace n)) (d : ℕ)
    (ω η : AmbientForm (HSpace n) j) : Prop :=
  ∀ (c : Data d X) (p : HChartSpace d), p ∈ c.U →
    ∀ v : Fin j → HChartSpace d,
      ω (c.geom p) (fun i => fderiv ℝ c.geom p (v i)) =
      η (c.geom p) (fun i => fderiv ℝ c.geom p (v i))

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
  exact ⟨hp, he, factor (c.injective _ hp) cv hd germ⟩

/-- Agreement in the immersion charts determines every real tangent
evaluation, including those of nonimmersive parametrizations. -/
theorem equal_on_param_of_chart (hX : SmoothProj n d X)
    (h : SameChartTrace X d ω η)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A → HSpace n} {u : A} (hd : DifferentiableAt ℝ G u)
    (inside : ∀ᶠ x in 𝓝 u, G x ∈ X) (v : Fin j → A) :
    ω (G u) (fun i => fderiv ℝ G u (v i)) =
      η (G u) (fun i => fderiv ℝ G u (v i)) := by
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

/-- The chart and all-lifts trace conditions are equivalent. No holomorphic
inverse theorem, complex derivative factor, or type-weight hypothesis. -/
theorem sameTrace_iff (hX : SmoothProj n d X) :
    SameTrace (d := d) X ω η ↔ SameChartTrace X d ω η := by
  constructor
  · intro h c p hp
    exact h c.U c.z c.lift p hp
  · intro h U z hz p hp v
    let G := fun t => projPt (z t)
    have hd : DifferentiableAt ℝ G p :=
      ((W863HolomorphicCharts.projected hz p hp).contDiffAt
        (hz.1.mem_nhds hp)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have inside : ∀ᶠ t in 𝓝 p, G t ∈ X :=
      (hz.1.mem_nhds hp).mono fun t ht => (hz.2.2 t ht).2
    exact equal_on_param_of_chart hX h hd inside v

/-- Two ambient extensions with identical chart pullbacks have identical
periods on every registered supported smooth rational chain. -/
theorem period_eq_of_chart (hX : SmoothProj n d X)
    (h : SameChartTrace X d ω η)
    (c : Chain j (HSpace n)) (inside : ChainIn X c)
    (smooth : IsSmoothChain c) : period ω c = period η c :=
  W863TangentTracePeriods.period_eq hX ((sameTrace_iff hX).mpr h) c inside smooth

end W863ChartTracePeriods
