import MarkedCoreTransfer

namespace Erdos132.OddOrbitCapacity

open Finset MarkedCoreTransfer
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

noncomputable def occupiedEdges {ι : Type*} (B : Finset ι) (step : ι ≃ ι) : Finset ι :=
  B.filter (fun i => step i∈B)

theorem edge_upper {ι : Type*} (B : Finset ι) (step : ι ≃ ι) :
    (occupiedEdges B step).card≤B.card := Finset.card_filter_le _ _

theorem edge_present {ι : Type*} [Fintype ι] (B : Finset ι) (step : ι ≃ ι)
    (dense : Fintype.card ι<2*B.card) : (occupiedEdges B step).Nonempty := by
  classical
  let C := B.map step.toEmbedding
  have equal : C.card=B.card := by simp [C]
  have total := Finset.card_union_add_card_inter B C
  have bound := Finset.card_le_univ (B∪C)
  have inter : 0<(B∩C).card := by omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp inter
  obtain ⟨yb,yc⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,xb,eq⟩ := Finset.mem_map.mp yc
  exact ⟨x,Finset.mem_filter.mpr ⟨xb,by change step x=y at eq;rwa [eq]⟩⟩

noncomputable def encodedArcs {β : Type*} (A : Finset Plane) (code : ℝ→β) (t : β) :
    Finset (Plane×Plane) := A.offDiag.filter (fun e => code (dist e.1 e.2)=t)

/-- Every mandatory low-capacity residue gives a distinct realized rare
physical distance even when some different real distances have the same code. -/
theorem rare_of_reduced_capacities {β : Type*} (A : Finset Plane) (code : ℝ→β)
    (T : Finset β) (present : T⊆(spectrum A).image code)
    (capacity : ∀t∈T,(encodedArcs A code t).card/2≤A.card) :
    T.card≤(rareDistances A).card := by
  classical
  have incl : T⊆(rareDistances A).image code := by
    intro t ht
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp (present ht)
    have sub : arcs A d⊆encodedArcs A code t := by
      intro e he
      obtain ⟨off,hit⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨off,(congrArg code hit).trans eq⟩
    have count := Finset.card_le_card sub
    have cap := capacity t ht
    have low : pairMultiplicity A d≤A.card := by
      change (arcs A d).card/2≤A.card
      omega
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,low⟩,eq⟩
  exact (Finset.card_le_card incl).trans Finset.card_image_le

#print axioms edge_upper
#print axioms edge_present
#print axioms rare_of_reduced_capacities

end Erdos132.OddOrbitCapacity
