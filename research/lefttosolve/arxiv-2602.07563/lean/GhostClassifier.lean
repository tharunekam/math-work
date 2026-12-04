import GhostPartition
import GhostDisintegration

noncomputable section

open MeasureTheory ProbabilityTheory Set
open WastlundGhostDisintegration WastlundGhostVolume
open scoped BigOperators ENNReal

namespace WastlundGhostClassifier

variable {ι : Type*} [Fintype ι]

/-- The cheap clocks on a board with cutoff B. -/
def cheap (B : ℝ) (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => x i ≤ B

@[simp] theorem mem_cheap (B : ℝ) (x : ι → ℝ) (i : ι) :
    i ∈ cheap B x ↔ x i ≤ B := by
  classical
  simp [cheap]

theorem measurable_cheap (B : ℝ) :
    WastlundGhostPartition.MeasurableClassifier (cheap (ι := ι) B) := by
  classical
  have hf (S : Finset ι) : MeasurableSet {x : ι → ℝ | cheap B x = S} := by
    have he : {x : ι → ℝ | cheap B x = S} =
        {x | ∀ i, (x i ≤ B ↔ i ∈ S)} := by
      ext x
      constructor
      · intro h i
        change cheap B x = S at h
        rw [← mem_cheap B x i, h]
      · intro h
        apply Finset.ext
        intro i
        exact (mem_cheap B x i).trans (h i)
    rw [he]
    simp_rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i ∈ S
    · simpa [h] using (measurableSet_le (measurable_pi_apply i) measurable_const :
          MeasurableSet {x : ι → ℝ | x i ≤ B})
    · simpa [h, not_le] using (measurableSet_lt measurable_const (measurable_pi_apply i) :
          MeasurableSet {x : ι → ℝ | B < x i})
  intro T _
  have he : cheap B ⁻¹' T = ⋃ S : T, {x : ι → ℝ | cheap B x = S.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨cheap B x, hx⟩, rfl⟩
    · intro hx
      obtain ⟨S, hS⟩ := mem_iUnion.mp hx
      change cheap B x = S.val at hS
      change cheap B x ∈ T
      rw [hS]
      exact S.property
  rw [he]
  exact MeasurableSet.iUnion fun S => hf S.val

theorem ae_nonneg {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x ∂law ι h, ∀ i, 0 ≤ x i := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let A := {x : ι → ℝ | ∀ i, 0 < x i}
  have hA : MeasurableSet A := by
    dsimp [A]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm : law ι h A = 1 := by
    simpa [A, law] using
      WastlundExponentialRace.survive (fun _ : ι => h) (fun _ => hh) (le_refl (0 : ℝ))
  have ha : ∀ᵐ x ∂law ι h, x ∈ A := by
    rw [ae_iff]
    change law ι h Aᶜ = 0
    rw [measure_compl hA (measure_ne_top _ _), hm, measure_univ, tsub_self]
  exact ha.mono fun _ hx i => (hx i).le

/-- A large cheap set contains an exact-size witness in the union used by
the finite union bound. This deterministic identity includes r=0. -/
theorem rare_event_eq (B : ℝ) (r : ℕ) :
    {x : ι → ℝ | r ≤ (cheap B x).card} =
      ⋃ S ∈ (Finset.univ : Finset ι).powersetCard r, (S : Set ι).pi fun _ => Iic B := by
  classical
  ext x
  constructor
  · intro hx
    change r ≤ (cheap B x).card at hx
    obtain ⟨S, hsub, hc⟩ := Finset.exists_subset_card_eq hx
    refine mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hc⟩, ?_⟩⟩
    intro i hi
    exact (mem_cheap B x i).mp (hsub hi)
  · intro hx
    obtain ⟨S, hS⟩ := mem_iUnion.mp hx
    obtain ⟨hc, hp⟩ := mem_iUnion.mp hS
    have hsub : S ⊆ cheap B x := fun i hi => (mem_cheap B x i).mpr (hp i hi)
    change r ≤ (cheap B x).card
    rw [← (Finset.mem_powersetCard.mp hc).2]
    exact Finset.card_le_card hsub

/-- On the almost-sure nonnegative board the classifier fiber has exactly
the product-domain description used by the coordinate disintegration. -/
theorem fiber_ae_eq_split [DecidableEq ι] {h : ℝ} (hh : 0 < h) (B : ℝ) (S : Finset ι) :
    {x : ι → ℝ | cheap B x = S} =ᵐ[law ι h]
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)) ⁻¹'
        (cube (↥S) B ×ˢ {v : {i // i ∉ S} → ℝ | ∀ i, B < v i}) := by
  filter_upwards [ae_nonneg (ι := ι) hh] with x hx
  try apply propext
  change cheap B x = S ↔
    ((∀ i : ↥S, 0 ≤ x i) ∧ ∀ i : ↥S, x i ≤ B) ∧
      ∀ i : {i // i ∉ S}, B < x i
  constructor
  · intro he
    refine ⟨⟨fun i => hx i, ?_⟩, ?_⟩
    · intro i
      apply (mem_cheap B x (i : ι)).mp
      rw [he]
      exact i.property
    · intro i
      apply lt_of_not_ge
      intro hle
      have hsub : cheap B x ⊆ S := he.le
      exact i.property (hsub ((mem_cheap B x (i : ι)).mpr hle))
  · rintro ⟨⟨_, hin⟩, hout⟩
    apply Finset.ext
    intro i
    rw [mem_cheap]
    constructor
    · intro hle
      by_contra hi
      exact (not_lt_of_ge hle) (hout ⟨i, hi⟩)
    · intro hi
      exact hin ⟨i, hi⟩

end WastlundGhostClassifier
