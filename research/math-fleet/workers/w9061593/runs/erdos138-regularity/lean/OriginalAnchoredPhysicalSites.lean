import AnchorTrueOriginalCharts
import TrueOriginalDictionaryBudget

open scoped BigOperators
open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalAnchoredPhysicalSites {G Z : Type*} [AddCommGroup G] [Fintype Z] {m : ℕ}
    (o : Fin m → G) (B : Finset (Fin m → G)) (U : (Fin m → G) → Finset Z) :
    Finset ((Fin m → G) × Z) :=
  (originalDictionaryPairs B U).image (fun t => (o+t.1,t.2))

theorem original_anchored_physical_sites {G Z : Type*} [AddCommGroup G] [Fintype Z] {m : ℕ}
    (o : Fin m → G) (B : Finset (Fin m → G)) (U : (Fin m → G) → Finset Z)
    (A : Finset ((Fin m → G) × Z))
    (corners : ∀ h ∈ B, ∀ z ∈ U h, ∀ J, (corner o h J,z) ∈ A) :
    let E := originalAnchoredPhysicalSites o B U
    E ⊆ A ∧ E.card=∑ h ∈ B, (U h).card ∧
      ∀ x z, (x,z) ∈ E ↔ x-o ∈ B ∧ z ∈ U (x-o) := by
  classical
  intro E
  have inj : Function.Injective (fun t : (Fin m → G) × Z => (o+t.1,t.2)) := by
    intro x y eq
    exact Prod.ext (add_left_cancel (congrArg Prod.fst eq)) (congrArg Prod.snd eq)
  have univ_corner (h : Fin m → G) : corner o h univ=o+h := by
    funext i
    simp [corner]
  refine ⟨?_,(card_image_of_injective _ inj).trans (card_original_dictionary_pairs B U),?_⟩
  · intro t ht
    obtain ⟨⟨h,z⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hb,hz⟩ := (mem_original_dictionary_pairs B U h z).mp hs
    simpa only [univ_corner] using corners h hb z hz univ
  · intro x z
    constructor
    · rintro hx
      obtain ⟨⟨h,y⟩,hs,eq⟩ := mem_image.mp hx
      have ex : o+h=x := congrArg Prod.fst eq
      have ez : y=z := congrArg Prod.snd eq
      have back : x-o=h := by rw [←ex]; abel
      simpa only [back,←ez] using (mem_original_dictionary_pairs B U h y).mp hs
    · rintro ⟨hx,hz⟩
      exact mem_image.mpr ⟨(x-o,z),(mem_original_dictionary_pairs B U _ _).mpr ⟨hx,hz⟩,
        Prod.ext (by change o+(x-o)=x; abel) rfl⟩

end E138Regularity.PhysicalProbeSampling
