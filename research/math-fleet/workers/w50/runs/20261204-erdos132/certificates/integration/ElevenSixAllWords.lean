import ElevenSixMatching
import FieldCatalogueEmbedding
import NearPerfectComplete

namespace Erdos132.ElevenSixMaximum
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded core_card)
open OMA.S_erdos_132 (rareDistances)

private theorem upper_of_context {A n x R} (c : ElevenCoreContext A n x R) :
    Erdos132.DiameterIndependentHalf.Upper A (R 4) := by
  intro p hp q hq
  by_cases same : p=q
  · subst q
    rw [dist_self]
    exact c.nonneg 4 (by decide)
  · obtain ⟨k,hk,h⟩ := c.measured p hp q hq same
    rw [h]
    by_cases top : k=4
    · rw [top]
    · exact (c.top k (by omega)).le

private theorem only_diameter_rare {A n x R} (c : ElevenCoreContext A n x R) :
    (rareDistances A).card≤1 := by
  classical
  have sub : rareDistances A⊆{R 4} := by
    intro d hd
    obtain ⟨seen,_,bound⟩ := Finset.mem_filter.mp hd
    obtain ⟨⟨p,q⟩,off,eq⟩ := Finset.mem_image.mp seen
    obtain ⟨pA,qA,pq⟩ := Finset.mem_offDiag.mp off
    change dist p q=d at eq
    obtain ⟨k,hk,h⟩ := c.measured p pA q qA pq
    have ce : d=R k := eq.symm.trans h
    by_cases top : k=4
    · exact Finset.mem_singleton.mpr (top ▸ ce)
    · have big := c.popular k (by omega)
      rw [ce,c.size] at bound
      omega
  simpa only [Finset.card_singleton] using Finset.card_le_card sub

/-- Every maximum six-site root in the canonical eleven-site system is
excluded, independent of its colour word or membership in the root atlas. -/
theorem all_words (w : ℕ) : GlobalRootExcluded 6 w := by
  intro A x R c largest _
  have cap (T : Finset Plane) (sub : T⊆A) (safe : avoids T (R 4)) : T.card≤6 := by
    simpa only [core_card c] using largest.2.2 T sub safe
  have pos : 0<R 4 := (c.positive 0 (by decide)).trans (c.top 0 (by decide))
  have upper := upper_of_context c
  obtain ⟨f,inside,pairs⟩ := five_pairs A (R 4) pos upper c.size c.rare cap
  have two := Erdos132.NearPerfectMatching.matching_covers_all_but_two A 5
    (by rw [c.size]; decide) (by rw [c.size]; decide) (R 4) f inside pairs upper
  have one := only_diameter_rare c
  omega

end Erdos132.ElevenSixMaximum
#print axioms Erdos132.ElevenSixMaximum.all_words
