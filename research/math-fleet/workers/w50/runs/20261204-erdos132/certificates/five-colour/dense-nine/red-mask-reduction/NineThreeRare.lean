import NineClosedMatchingAll
import NineTwoMatchings

namespace Erdos132.NineThreeRare
open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.NineExteriorGeometry
open Erdos132.NineMatchingSystem Erdos132.NineMatchingBalance Erdos132.NinePhysicalWeights
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Every set of nine distinct points in the Euclidean plane determines
at least three distances of unordered-pair multiplicity at most nine. -/
theorem lower (A : Finset Plane) (size : A.card=9) : 3≤(rareDistances A).card := by
  by_contra! bad
  obtain ⟨p,L,d,inj,palette,real,lengths,counts,ordinary,six⟩ := NineTwoMatchings.necessary A size bad
  obtain ⟨R,B,D,fr,fb,rc,bc,rm,bm,sub,ds,_,cross,j,lo,hi,f,m,mark,few⟩ := six
  obtain ⟨r,present,e,eb,er,points⟩ := NineRootNormalization.six f m mark lo hi few
  have system := NineMatchingSystem.build sub p L inj lengths e 4 3 er eb points R B fr fb rm bm
    (rc.trans ds.symm) (bc.trans ds.symm) cross
  have blue : pairCount d 3=3 := (counts 3).symm.trans (fb.size.symm.trans bc)
  have red : pairCount d 4=3 := (counts 4).symm.trans (fr.size.symm.trans rc)
  have big := NineMatchingTotal.exactly_ten d ordinary blue red
  have regular (a : Fin 5) (h : a.val<3) : pairCount d (e.colour a)=10 :=
    big _ (ordinary_hues e.colour (Or.inl ⟨eb,er⟩) a h)
  have expected : Targets e :=
    ⟨regular 0 (by decide), regular 1 (by decide), regular 2 (by decide), eb.symm ▸ blue, er.symm ▸ red⟩
  exact NineClosedMatching.marked r present real e system expected

end Erdos132.NineThreeRare
#print axioms Erdos132.NineThreeRare.lower
