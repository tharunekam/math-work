import TwelveTriangularDeletion
import TwelveTriangularElevenTable

namespace Erdos132.TwelveTriangular
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)
noncomputable section
open scoped Classical

/-- An eleven-site triangular frame has a realised length with at least
eighteen unordered pairs. This rules it out in a thirteen-capped deletion. -/
theorem triangle_has_heavy_length {B : Finset Plane} (size : B.card=11)
    (five : 5≤(lengths B).card) (tri : TriangularFrame B) :
    ∃ t∈lengths B, 18≤pairMultiplicity B t := by
  classical
  obtain ⟨o,ho,b,hb,c,hc,L,pos,ob,oc,bc,pal⟩ := tri
  obtain ⟨S,sz,good,transfer,i,j,lt,diam,sub⟩ :=
    chart_with_long_pair B ho hb hc pos ob oc bc pal (contains_long_pair five pal)
  have bound := Eleven.short_count (sz.trans size) good i j lt diam sub
  rw [←transfer 3 (by decide)] at bound
  let t := radius L 3
  change 18≤pairMultiplicity B t at bound
  let E := B.offDiag.filter (fun e => dist e.1 e.2=t)
  have many : 18≤E.card/2 := bound
  obtain ⟨e,he⟩ := card_pos.mp (show 0<E.card by omega)
  have edge := mem_filter.mp he
  exact ⟨t,mem_image.mpr ⟨e,edge.1,edge.2⟩,bound⟩

end
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.triangle_has_heavy_length
