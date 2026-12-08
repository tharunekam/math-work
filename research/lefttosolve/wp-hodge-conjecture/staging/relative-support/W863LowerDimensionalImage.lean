import «reductions».«wp-hodge-conjecture.R2»
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Staged candidate, not kernel verified. The same ambient-dimension
Haar-null image theorem used by the canonical incidence argument also
handles a map with one fewer complex coordinate, by zero padding. -/
namespace OMA.R_wp_hodge_conjecture_R2

open Set MeasureTheory

/-- A differentiable image of an open domain with one fewer complex
coordinate has Haar measure zero in the larger coordinate space.
The differentiable map on the larger space ignores the last coordinate;
only its restriction to the null coordinate hyperplane is used. -/
theorem image_null_of_lower_dimensional_chart_w863 {k : ℕ}
    {U : Set (Fin k → ℂ)} {g : (Fin k → ℂ) → (Fin (k + 1) → ℂ)}
    (hU : IsOpen U) (hg : DifferentiableOn ℝ g U) :
    Measure.addHaar (g '' U) = 0 := by
  let π : (Fin (k + 1) → ℂ) → (Fin k → ℂ) := fun z i => z i.castSucc
  let S : Submodule ℝ (Fin (k + 1) → ℂ) :=
    { carrier := {z | z (Fin.last k) = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a (Fin.last k) + b (Fin.last k) = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro a b hb
        change a • b (Fin.last k) = 0
        rw [hb, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have hm : (fun _ : Fin (k + 1) => (1 : ℂ)) ∈ S := by
      rw [he]
      trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from hm)
  let D : Set (Fin (k + 1) → ℂ) := {z | z ∈ S ∧ π z ∈ U}
  have hD : Measure.addHaar D = 0 :=
    measure_mono_null (t := (S : Set (Fin (k + 1) → ℂ)))
      (fun _ hz => hz.1) (Measure.addHaar_submodule Measure.addHaar S hS)
  have hπ : Differentiable ℝ π := by
    change Differentiable ℝ (fun (z : Fin (k + 1) → ℂ) (i : Fin k) => z i.castSucc)
    fun_prop
  have hG : DifferentiableOn ℝ (fun z => g (π z)) D := by
    intro z hz
    exact (((hg _ hz.2).differentiableAt (hU.mem_nhds hz.2)).comp z
      (hπ z)).differentiableWithinAt
  have himage : Measure.addHaar ((fun z => g (π z)) '' D) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      Measure.addHaar _ hD hG
  apply measure_mono_null (t := (fun z => g (π z)) '' D) _ himage
  rintro y ⟨u, hu, rfl⟩
  let z : Fin (k + 1) → ℂ := Fin.lastCases 0 u
  have hz : π z = u := by
    funext i
    simp [π, z]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · change z (Fin.last k) = 0
    simp [z]
  · rw [hz]
    exact hu
  · rw [hz]

/-- A countable family of such charts cannot cover the coefficient space.
This is the target form needed by the jet-incidence smooth divisor route. -/
theorem exists_outside_lower_dimensional_charts_w863 {k : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin k → ℂ))
    (g : ι → (Fin k → ℂ) → (Fin (k + 1) → ℂ))
    (hU : ∀ a, IsOpen (U a)) (hg : ∀ a, DifferentiableOn ℝ (g a) (U a)) :
    ∃ y : Fin (k + 1) → ℂ, ∀ a, y ∉ g a '' U a := by
  let bad : Set (Fin (k + 1) → ℂ) := ⋃ a, g a '' U a
  have hn : Measure.addHaar bad = 0 := by
    apply measure_iUnion_null
    intro a
    exact image_null_of_lower_dimensional_chart_w863 (hU a) (hg a)
  have hne : bad ≠ univ := by
    intro h
    rw [h] at hn
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (k + 1) → ℂ)))) hn
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hne
  exact ⟨y, fun a ha => hy (mem_iUnion.mpr ⟨a, ha⟩)⟩


/-! Product-coordinate adapter for the jet graph. All declarations below
are staged candidates, not kernel-verified. -/

def packJetCoeff {d m : ℕ}
    (a : ℂ × (Fin d → ℂ) × (Fin m → ℂ)) :
    Fin (d + m + 1) → ℂ :=
  Fin.cons a.1 (Fin.append a.2.1 a.2.2)

theorem packJetCoeff_surjective (d m : ℕ) :
    Function.Surjective (packJetCoeff (d := d) (m := m)) := by
  intro y
  refine ⟨(y 0, (fun i => Fin.tail y (Fin.castAdd m i)),
    (fun i => Fin.tail y (Fin.natAdd d i))), ?_⟩
  unfold packJetCoeff
  rw [Fin.append_castAdd_natAdd, Fin.cons_self_tail]

/-- Product chart domains and scalar/tuple/tuple outputs can be transported
to the one-coordinate-deficit avoidance lemma. No measure change formula
is needed: a missing packed coefficient has a preimage by surjectivity. -/
theorem exists_outside_product_charts_w863 {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set ((Fin d → ℂ) × (Fin m → ℂ)))
    (G : ι → ((Fin d → ℂ) × (Fin m → ℂ)) →
      ℂ × (Fin d → ℂ) × (Fin m → ℂ))
    (hU : ∀ a, IsOpen (U a)) (hG : ∀ a, DifferentiableOn ℝ (G a) (U a)) :
    ∃ y : ℂ × (Fin d → ℂ) × (Fin m → ℂ), ∀ a, y ∉ G a '' U a := by
  let split : (Fin (d + m) → ℂ) → (Fin d → ℂ) × (Fin m → ℂ) :=
    fun x => ((fun i => x (Fin.castAdd m i)), (fun i => x (Fin.natAdd d i)))
  have hsplit : Differentiable ℝ split := by
    apply Differentiable.prodMk
    · exact differentiable_pi.mpr (fun i => differentiable_apply (Fin.castAdd m i))
    · exact differentiable_pi.mpr (fun i => differentiable_apply (Fin.natAdd d i))
  have hsurj : Function.Surjective split := by
    rintro ⟨z, b⟩
    refine ⟨Fin.append z b, Prod.ext ?_ ?_⟩
    · exact funext (Fin.append_left z b)
    · exact funext (Fin.append_right z b)
  have hpack (a : ι) :
      DifferentiableOn ℝ (fun x => packJetCoeff (G a (split x))) (split ⁻¹' U a) := by
    have h : DifferentiableOn ℝ (fun x => G a (split x)) (split ⁻¹' U a) :=
      (hG a).comp hsplit.differentiableOn (fun x hx => hx)
    apply differentiableOn_pi.mpr
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [packJetCoeff, Fin.cons_zero] using h.fst
    · refine Fin.addCases (fun l => ?_) (fun r => ?_) i
      · simpa only [packJetCoeff, Fin.cons_succ, Fin.append_left] using
          (differentiableOn_pi.mp h.snd.fst l)
      · simpa only [packJetCoeff, Fin.cons_succ, Fin.append_right] using
          (differentiableOn_pi.mp h.snd.snd r)
  obtain ⟨w, hw⟩ := exists_outside_lower_dimensional_charts_w863
    (fun a => split ⁻¹' U a) (fun a x => packJetCoeff (G a (split x)))
    (fun a => (hU a).preimage hsplit.continuous) hpack
  obtain ⟨y, hy⟩ := packJetCoeff_surjective d m w
  refine ⟨y, ?_⟩
  intro a ha
  obtain ⟨u, hu, he⟩ := ha
  obtain ⟨x, hx⟩ := hsurj u
  apply hw a
  refine ⟨x, ?_, ?_⟩
  · change split x ∈ U a
    rwa [hx]
  · rw [hx, he, hy]

end OMA.R_wp_hodge_conjecture_R2
