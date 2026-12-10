import ClassifierPetersenObstruction
import ClassifierPetersenModels

/-!
# Conditional classification by a five-point distant clique

One such clique on either side suffices.  No connectivity or splitting
assumption on the resulting two-sheeted graph is required.
-/

namespace Cage70.Petersen

open Finset Erdos64Cage35 Cage70.PartialHall Cage70.PetersenMates

theorem classify_five {R : Matrix35} {S : GroupLabel}
    (h : ValidInc 35 R) (hs : Five R S) : Supports canonicalB canonicalC R := by
  obtain ⟨c, hc⟩ := chart_exists hs
  obtain ⟨l, v, p, hl, hp, hv⟩ := split_cover h hs hc
  obtain ⟨sign, u, hu, hm⟩ := classify_split h hs hc hl hp hv
  have hf : Mated R p (applyRanks sign u) := hm
  obtain ⟨z, hz⟩ := choose_stars h hs hc hl hp hf
  exact supports_of_table hp hv hz (decodePoint_inj h hs hc hl hp)
    (decodeLine_inj h hs hc hl hp hv hz) (table_for sign u hu)

theorem classify_five_either {R : Matrix35} (h : ValidInc 35 R)
    (hs : (∃ S, Five R S) ∨ (∃ T, Five (fun z x => R x z) T)) :
    Supports canonicalB canonicalC R := by
  rcases hs with ⟨S, hf⟩ | ⟨T, hf⟩
  · exact classify_five h hf
  · exact supports_of_transpose (classify_five h.transpose hf)

end Cage70.Petersen

#print axioms Cage70.Petersen.classify_five
#print axioms Cage70.Petersen.classify_five_either
