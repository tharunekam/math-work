import OriginalGraphWeight

open scoped BigOperators
open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def fixedOriginAtoms {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [AddCommGroup V] {m : ℕ} (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (a h : Fin m → G) (S : Finset (Z × V)) : Finset (Z × V) :=
  S.filter (fun k => a ∈ OMA.OriginalRectangleMass.validOriginalOrigins A h k.1 ∧
    OMA.MixedDifferenceFaces.mixed F a (a+h) k.1=k.2)

/-- A positive common-origin marked mass is available on the original
directions, even when the selected chart and retained tuples vary with the
direction. The output is forced by the original mixed difference. -/
theorem anchor_true_original_charts {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [AddCommGroup V] {m : ℕ} (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (B : Finset (Fin m → G)) (S : (Fin m → G) → Finset (Z × V)) :
    ∃ a : Fin m → G, (∑ h ∈ B, ∑ k ∈ S h, originalMarkWeight A F h k) ≤
      ∑ h ∈ B, ((fixedOriginAtoms A F a h (S h)).image Prod.fst).card := by
  classical
  let E (h a : Fin m → G) (k : Z × V) := a ∈ OMA.OriginalRectangleMass.validOriginalOrigins A h k.1 ∧
    OMA.MixedDifferenceFaces.mixed F a (a+h) k.1=k.2
  have weight (h : Fin m → G) (k : Z × V) : originalMarkWeight A F h k=
      𝔼 a : Fin m → G, if E h a k then (1:ℝ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole]
    unfold originalMarkWeight
    congr 2
    ext a
    simp [E]
  have unique (a h : Fin m → G) : Set.InjOn Prod.fst (fixedOriginAtoms A F a h (S h)) := by
    intro x hx y hy eq
    have ox := (mem_filter.mp hx).2.2
    have oy := (mem_filter.mp hy).2.2
    exact Prod.ext eq (ox.symm.trans (by rw [eq,oy]))
  let count (a : Fin m → G) : ℝ := ∑ h ∈ B, (((fixedOriginAtoms A F a h (S h)).image Prod.fst).card:ℝ)
  have row (a h : Fin m → G) : (∑ k ∈ S h, if E h a k then (1:ℝ) else 0)=
      (((fixedOriginAtoms A F a h (S h)).image Prod.fst).card:ℝ) := by
    rw [card_image_of_injOn (unique a h)]
    simp only [fixedOriginAtoms,E,sum_boole]
  have exactMass : (∑ h ∈ B, ∑ k ∈ S h, originalMarkWeight A F h k)=𝔼 a : Fin m → G, count a := by
    simp only [count,expect_sum_comm,←row,weight]
  obtain ⟨a,_,maximum⟩ := exists_max_image univ count univ_nonempty
  refine ⟨a,?_⟩
  rw [exactMass]
  simpa only [Fintype.expect_const] using (expect_le_expect (s:=univ) (fun x hx => maximum x hx))

theorem fixed_original_chart_site {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [AddCommGroup V] {m : ℕ} (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (a h : Fin m → G) (S : Finset (Z × V)) (z : Z)
    (site : z ∈ (fixedOriginAtoms A F a h S).image Prod.fst) :
    (∀ U, (corner a h U,z) ∈ A) ∧ (z,mixed (fun w => F w z) a h) ∈ S := by
  classical
  obtain ⟨⟨y,v⟩,mem,eq⟩ := mem_image.mp site
  change y=z at eq
  subst y
  obtain ⟨inside,valid,output⟩ := mem_filter.mp mem
  constructor
  · intro U
    rw [←masks_are_original_corners]
    exact (mem_filter.mp valid).2 _
  · rw [mixed_eq_original_faces,output]
    exact inside

end E138Regularity.PhysicalProbeSampling
