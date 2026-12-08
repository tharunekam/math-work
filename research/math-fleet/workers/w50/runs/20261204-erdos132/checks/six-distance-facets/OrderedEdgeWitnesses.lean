import ThirteenFrequency

namespace Erdos132.OrderedEdgeWitnesses
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

/-- Each distinct observed increasing pair of label d contributes one to the
original upstream multiplicity, including inside any larger ambient point set. -/
theorem card_le_multiplicity {n : Nat} (A : Finset Plane) (p : Fin n → Plane)
    (distinct : Function.Injective p) (inside : ∀ i,p i∈A)
    (E : Finset (Fin n × Fin n)) (d : ℝ) (forward : ∀ e∈E,e.1<e.2)
    (realized : ∀ e∈E,dist (p e.1) (p e.2)=d) : E.card≤pairMultiplicity A d := by
  classical
  let lift := fun e : Fin n × Fin n => (p e.1,p e.2)
  have injective : Function.Injective lift := by
    intro a b h
    exact Prod.ext (distinct (congrArg Prod.fst h)) (distinct (congrArg Prod.snd h))
  have dis : Disjoint E (E.image Prod.swap) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,mb,eq⟩ := mem_image.mp hb
    have fa := forward a ha
    have fb := forward b mb
    rw [←eq] at fa
    exact (not_lt_of_gt fb) fa
  let good := A.offDiag.filter (fun e => dist e.1 e.2=d)
  have sub : (E∪E.image Prod.swap).image lift ⊆ good := by
    intro e he
    obtain ⟨a,ma,rfl⟩ := mem_image.mp he
    rcases mem_union.mp ma with left|right
    · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨inside _,inside _,
        distinct.ne (ne_of_lt (forward a left))⟩,realized a left⟩
    · obtain ⟨b,mb,rfl⟩ := mem_image.mp right
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨inside _,inside _,
        distinct.ne (ne_of_gt (forward b mb))⟩,
        (dist_comm (p b.2) (p b.1)).trans (realized b mb)⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ injective,card_union_of_disjoint dis,
    card_image_of_injective _ Prod.swap_injective] at h
  have twice : good.card=2*pairMultiplicity A d := (ThirteenFrequency.twice_frequency A d).symm
  omega

end Erdos132.OrderedEdgeWitnesses
#print axioms Erdos132.OrderedEdgeWitnesses.card_le_multiplicity
