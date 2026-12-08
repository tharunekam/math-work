import PositiveModelOfGenuineFourDifferenceRun

open Finset Classical OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators
namespace E138Regularity.PhysicalProbeSampling

noncomputable def actualTemplateTranslate {p : ℕ} [Fact p.Prime]
    (D : Finset (ZMod p)) (s : ZMod p) := D.map (Equiv.addRight s).toEmbedding

noncomputable def physicalTemplateChars {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p)) :=
  (univ : Finset (AddChar (ZMod p) ℂ)).filter (fun χ =>
    (density D)^3/16≤originalSpectrum (OMA.AP4Counting.indicator D) χ)

theorem actual_template_translate_density {p : ℕ} [Fact p.Prime]
    (D : Finset (ZMod p)) (s : ZMod p) : density (actualTemplateTranslate D s)=density D := by
  simp only [density_eq_card,actualTemplateTranslate,Finset.card_map]

theorem actual_template_translate_spectrum {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (s : ZMod p) (χ : AddChar (ZMod p) ℂ) :
    originalSpectrum (OMA.AP4Counting.indicator (actualTemplateTranslate D s)) χ =
      originalSpectrum (OMA.AP4Counting.indicator D) χ := by
  classical
  have belongs (x : ZMod p) : x∈actualTemplateTranslate D s ↔ x+(-s)∈D := by
    constructor
    · intro mem
      obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp mem
      change a+s=x at eq
      rw [←eq]
      simpa using ha
    · intro mem
      refine Finset.mem_map.mpr ⟨x+(-s),mem,?_⟩
      change x+(-s)+s=x
      abel
  have mask : (fun x => (OMA.AP4Counting.indicator (actualTemplateTranslate D s) x : ℂ))=
      (fun x => (OMA.AP4Counting.indicator D (x+(-s)):ℂ)) := by
    funext x
    simp only [OMA.AP4Counting.indicator,belongs]
  simp only [originalSpectrum,mask,fourierCoeff_shift,Complex.normSq_eq_norm_sq,norm_mul,
    χ.norm_apply,one_mul]

theorem physical_template_character_budget {p : ℕ} [Fact p.Prime] (D : Finset (ZMod p))
    (dp : 0<density D) : ((physicalTemplateChars D).card:ℝ)*(density D)^2≤16 := by
  classical
  let z := originalSpectrum (OMA.AP4Counting.indicator D)
  let d := density D
  let K := physicalTemplateChars D
  have total : (∑ χ : AddChar (ZMod p) ℂ,z χ)=d := indicator_fourier_mass D
  have cap : (K.card:ℝ)*(d^3/16)≤d := calc
    _ = ∑ _χ∈K,d^3/16 := by simp
    _ ≤ ∑ χ∈K,z χ := Finset.sum_le_sum (fun χ hχ => (Finset.mem_filter.mp hχ).2)
    _ ≤ ∑ χ : AddChar (ZMod p) ℂ,z χ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ K) (fun _ _ _ => Complex.normSq_nonneg _)
    _ = d := total
  change (K.card:ℝ)*d^2≤16
  apply (mul_le_mul_right₀ dp).mp
  nlinarith only [cap]

/-- A bounded family of physical templates may be translated independently in
every genuine row. Extra points of the original fiber are arbitrary, and the
removed points only pay their normalized additive-energy cost. -/
theorem translated_templates_give_genuine_common_run {n p L : ℕ} [Fact p.Prime] {J : Type*}
    (S V : Finset (Fin n → ZMod p)) (D : J → Finset (ZMod p)) (q : ZMod p)
    (positive : ∀ j, 0<density (D j))
    (covers : ∀ u∈V, ∀ i, ∃ (j : J) (s : ZMod p) (A : Finset (ZMod p)),
      A⊆originalContextDomain S u i ∧ A⊆actualTemplateTranslate (D j) s ∧
      4096*(density (actualTemplateTranslate (D j) s \ A))^3≤(density (D j))^4)
    (periods : ∀ j, ∀ k<L, ∀ χ∈physicalTemplateChars (D j), 3/4≤(χ (k•q)).re) :
    ∀ u∈V, ∀ i, ∀ k<L, ∃ w : FiberQuad (originalContextDomain S u i : Set (ZMod p)), w.input=k•q := by
  classical
  intro u hu i k hk
  obtain ⟨j,s,A,actual,template,holes⟩ := covers u hu i
  have td := actual_template_translate_density (D j) s
  obtain ⟨w,rep⟩ := genuine_period_of_small_hole_density (actualTemplateTranslate (D j) s) A template
    (by rw [td];exact positive j) (by rwa [td]) (k•q) (by
      intro χ hχ
      rw [td,actual_template_translate_spectrum] at hχ
      exact periods j k hk χ (Finset.mem_filter.mpr ⟨mem_univ _,hχ⟩))
  let lifted : FiberQuad (originalContextDomain S u i : Set (ZMod p)) :=
    ⟨⟨w.a,actual w.a.property⟩,⟨w.b,actual w.b.property⟩,
     ⟨w.c,actual w.c.property⟩,⟨w.d,actual w.d.property⟩⟩
  exact ⟨lifted,rep⟩

end E138Regularity.PhysicalProbeSampling
