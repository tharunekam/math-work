import FrequencyBudget
import ReflectionCanonicalRare

namespace Erdos132.ReflectionAxisRare
open Finset OMA.S_erdos_132
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Combine frozen axis distances and globally rare marked distances in the
exact canonical spectrum. A family with e exterior sites and at least (e-1)/2
marked labels satisfies n≤4R+2. -/
theorem quarter {A B : Finset Plane} {M : Finset ℝ} (hn : 2≤A.card)
    (sub : B⊆A) (line : Collinear ℝ (B : Set Plane))
    (marked : M⊆rareDistances A)
    (freeze : ∀ p∈B.offDiag, dist p.1 p.2∉M)
    (size : (A \ B).card≤2*M.card+1) :
    A.card ≤ 4*(rareDistances A).card+2 := by
  classical
  let D := fun S : Finset Plane => S.offDiag.image (fun p => dist p.1 p.2)
  have axis_sub : D B ⊆ D A := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hp
    exact mem_image.mpr ⟨p,mem_offDiag.mpr ⟨sub a,sub b,ne⟩,rfl⟩
  have distinct : Disjoint (D B) M := by
    apply Finset.disjoint_left.mpr
    intro d hd hM
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact freeze p hp hM
  have mark_sub : M⊆D A := by
    intro d hd
    exact (mem_filter.mp (marked hd)).1
  have count := card_le_card (Finset.union_subset axis_sub mark_sub)
  rw [Finset.card_union_of_disjoint distinct] at count
  have axis : B.card-1≤(D B).card := by
    have h := CollinearRare.pred_card_le_rare B line
    rw [CollinearRare.rare_eq_realized B line] at h
    exact h
  have freq : (D A).card < (rareDistances A).card + A.card/2 :=
    FrequencyBudget.distinct_lt_rare_add_half A hn
  have hM := card_le_card marked
  have e := Finset.card_sdiff_of_subset sub
  have hb := card_le_card sub
  omega

end Erdos132.ReflectionAxisRare
#print axioms Erdos132.ReflectionAxisRare.quarter
