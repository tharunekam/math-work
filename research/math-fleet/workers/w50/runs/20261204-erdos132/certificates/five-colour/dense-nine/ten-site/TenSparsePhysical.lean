import TenRareBudget
import TenSparseCore
import NineSharpRealizedChart

namespace Erdos132.TenSparsePhysical
open Finset Erdos132.PlanarGram Erdos132.RareEdgeDeletion Erdos132.NinePhysicalDeletion
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A ten-point counterexample either contains a six-point four-distance
set or one of its two rare lengths has a perfect matching or a matching
left by removing a degree-two vertex. All graph edges represent the same
physical distance. -/
theorem reduction (A : Finset Plane) (size : A.card=10) (bad : (rareDistances A).card<3) :
    (∃K⊆A,K.card=6 ∧ (NineTenReduction.spectrum K).card≤4) ∨
    ∃d∈rareDistances A,∃E : Edges,Orientation A d E ∧
      ((E.card=5 ∧ ¬Adjacent E ∧ support E=A) ∨
       (E.card=6 ∧ ∃x∈A,(incident E x).card=2 ∧
         (E\incident E x).card=4 ∧ ¬Adjacent (E\incident E x) ∧
         (support (E\incident E x)).card=8)) := by
  obtain ⟨cardD,_,_,_,_,d,rare,tiny⟩ :=
    TenRareBudget.budget NineSharpReduction.compact_nine A size bad
  obtain ⟨E,orient⟩ := oriented A d
  have small := orient.size.le.trans tiny
  have simple (q : Plane×Plane) (hq : q∈E) : q.1≠q.2 := (orient.edge hq).2.2.1
  rcases TenSparseCore.structure_of_small A E size small simple orient.supported with independent|shape
  · obtain ⟨K,sub,num,avoid⟩ := independent
    left
    refine ⟨K,sub,num,?_⟩
    have missing : d∉NineTenReduction.spectrum K := by
      intro has
      obtain ⟨⟨u,v⟩,edge,eq⟩ := mem_image.mp has
      obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp edge
      rcases orient.cover (sub hu) (sub hv) ne eq with hit|back
      · exact (avoid (u,v) hit).elim (fun h => h hu) (fun h => h hv)
      · exact (avoid (v,u) back).elim (fun h => h hv) (fun h => h hu)
    have inc : NineTenReduction.spectrum K⊆(NineTenReduction.spectrum A).erase d := by
      intro t ht
      refine mem_erase.mpr ⟨?_,NineTenReduction.spectrum_mono sub ht⟩
      intro eq
      exact missing (eq ▸ ht)
    have dmem : d∈NineTenReduction.spectrum A := (mem_filter.mp rare).1
    have bound := card_le_card inc
    rw [card_erase_of_mem dmem,cardD] at bound
    exact bound
  · exact Or.inr ⟨d,rare,E,orient,shape⟩

end Erdos132.TenSparsePhysical
#print axioms Erdos132.TenSparsePhysical.reduction
