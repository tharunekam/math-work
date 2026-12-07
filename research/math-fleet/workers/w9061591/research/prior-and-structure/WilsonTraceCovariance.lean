import WilsonSelectedPairings
import WilsonNormalizedPairs

namespace W9061591.WilsonUV
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonConstruction WilsonCorrelations MeasureTheory Filter
open scoped Topology

structure TraceSample (vol : ℕ → ℕ) where
  first : Axis
  second : Axis
  distinct : first ≠ second
  site (N : ℕ) : Site (latticeSize N (vol N))

noncomputable def sampleValue (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    {vol : ℕ → ℕ} (t : TraceSample vol) (N : ℕ) : Configuration g (latticeSize N (vol N)) → ℝ :=
  centeredValue g s haar t.first t.second N (vol N) (t.site N)

noncomputable def samplePair (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    {vol : ℕ → ℕ} (N : ℕ) (a b : TraceSample vol) : ℝ :=
  ∫ U, sampleValue g s haar a N U*sampleValue g s haar b N U ∂law g s haar N (vol N)

theorem samplePair_complex (g : GaugeGroup) (s : ℝ) (haar : Measure g.image)
    {vol : ℕ → ℕ} (N : ℕ) (a b : TraceSample vol) :
    (samplePair g s haar N a b : ℂ) =
      ∫ U, (standardizedTrace g s haar a.first a.second).value N (vol N) (a.site N) U *
        (standardizedTrace g s haar b.first b.second).value N (vol N) (b.site N) U
        ∂law g s haar N (vol N) := by
  change ((∫ U, sampleValue g s haar a N U * sampleValue g s haar b N U ∂law g s haar N (vol N) : ℝ) : ℂ) =
    ∫ U, (sampleValue g s haar a N U : ℂ)*(sampleValue g s haar b N U : ℂ) ∂law g s haar N (vol N)
  simp_rw [← Complex.ofReal_mul]
  exact integral_ofReal.symm

private theorem actual_inputs (g : GaugeGroup) (hg : g.IsSimple) (s : ℝ) (hs : 0 < s)
    (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    {vol : ℕ → ℕ} (N : ℕ) :
    (∀ a b : TraceSample vol, Integrable
      (fun U => sampleValue g s haar a N U*sampleValue g s haar b N U) (law g s haar N (vol N))) ∧
    ∀ a : TraceSample vol, ∫ U, (sampleValue g s haar a N U)^2 ∂law g s haar N (vol N) = 1 := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  have : IsProbabilityMeasure (law g s haar N (vol N)) := WilsonNormalization.law_probability _ haar
  have cont (a : TraceSample vol) : Continuous (sampleValue g s haar a N) :=
    Complex.continuous_re.comp ((family_regular g s hs haar hp hh).continuous N (vol N)
      (standardizedTrace g s haar a.first a.second) (a.site N))
  constructor
  · intro a b
    exact ((cont a).mul (cont b)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  · intro a
    exact (normalized_statistics g hg s hs.le haar a.first a.second a.distinct N (vol N) (a.site N)).2.1

theorem trace_covariance_subsequence {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 < s) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {vol : ℕ → ℕ} (t : I → TraceSample vol) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      ∀ i j, Tendsto (fun n => samplePair g s haar (φ n) (t i) (t j)) atTop (𝓝 (entry z i j)) := by
  let Z := fun n i => sampleValue g s haar (t i) n
  have H := fun n => actual_inputs (vol := vol) g hg s hs haar n
  apply joint_limit (fun n i j => samplePair g s haar n (t i) (t j))
  · intro n i j
    exact gram_bound _ (Z n i) (Z n j) ((H n).1 _ _) ((H n).2 _) ((H n).2 _)
  · intro n
    exact corr_gram _ (Z n) (fun i j => (H n).1 _ _) (fun i => (H n).2 _)

theorem trace_separated_increment {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 < s) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    {vol : ℕ → ℕ} (t : I → TraceSample vol) (i j : I) {ε : ℝ}
    (visit : ∃ᶠ n : ℕ in atTop, (∫ U, (sampleValue g s haar (t i) n U-sampleValue g s haar (t j) n U)^2
      ∂law g s haar n (vol n)) ≤ 2-2*ε) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧ ε ≤ entry z i j ∧
      ∀ a b, Tendsto (fun n => samplePair g s haar (φ n) (t a) (t b)) atTop (𝓝 (entry z a b)) := by
  let Z := fun n a => sampleValue g s haar (t a) n
  have H := fun n => actual_inputs (vol := vol) g hg s hs haar n
  exact selected_from_increment (fun n => Configuration g (latticeSize n (vol n)))
    (fun n => law g s haar n (vol n)) Z (fun n a b => (H n).1 (t a) (t b))
    (fun n a => (H n).2 (t a))
    (fun n a b => gram_bound _ _ _ ((H n).1 (t a) (t b)) ((H n).2 (t a)) ((H n).2 (t b))) i j visit

/-- A common limiting covariance can retain a nonzero correlation at sites
whose registered place coordinates have uniformly positive Euclidean separation
along the extracted regulator. -/
theorem separated_place_nonzero {I : Type*} [Countable I] (g : GaugeGroup) (hg : g.IsSimple)
    (s : ℝ) (hs : 0 < s) (haar : Measure g.image) [hp : IsProbabilityMeasure haar] [hh : haar.IsHaarMeasure]
    {vol : ℕ → ℕ} (t : I → TraceSample vol) (i j : I) {ε ρ : ℝ} (ep : 0 < ε) (rp : 0 < ρ)
    (sep : ∀ᶠ n : ℕ in atTop,
      ρ ≤ dist ((family g s haar hp hh).place n (vol n) ((t i).site n))
        ((family g s haar hp hh).place n (vol n) ((t j).site n)))
    (visit : ∃ᶠ n : ℕ in atTop, (∫ U, (sampleValue g s haar (t i) n U-sampleValue g s haar (t j) n U)^2
      ∂law g s haar n (vol n)) ≤ 2-2*ε) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      0 < entry z i j ∧ (∀ᶠ n : ℕ in atTop, 0 < ρ ∧
        ρ ≤ dist ((family g s haar hp hh).place (φ n) (vol (φ n)) ((t i).site (φ n)))
          ((family g s haar hp hh).place (φ n) (vol (φ n)) ((t j).site (φ n)))) ∧
      ∀ a b, Tendsto (fun n => samplePair g s haar (φ n) (t a) (t b)) atTop (𝓝 (entry z a b)) := by
  obtain ⟨φ,z,strict,corr,lower,cv⟩ := trace_separated_increment g hg s hs haar t i j visit
  refine ⟨φ,z,strict,corr,ep.trans_le lower,?_,cv⟩
  exact (strict.tendsto_atTop.eventually sep).mono (fun n hn => ⟨rp,hn⟩)

end W9061591.WilsonUV
