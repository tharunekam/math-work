import CompactThirteenCatalog
import TwelveFiveSparseSeven
import SevenNormAll
import ElevenSparseSixComplete

namespace Erdos132.SmallThirteen
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.DirectSixNormalization (cat4 cat5 cat6 normal4_0 normalized5 normalized6)
open Erdos132.SevenNormalization (cat7 normal7)

private theorem levels_mono {A B : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro d hd
  obtain ⟨⟨x,y⟩,edge,eq⟩:=mem_image.mp hd
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp edge
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩

theorem thirteen_needs_six (A : Finset Plane) (order : A.card=13) : 6≤(spectrum A).card := by
  classical
  by_contra tooFew
  have small : (spectrum A).card≤5:=by omega
  obtain ⟨T,subT,size⟩:=exists_subset_card_eq (s:=A) (show 12≤A.card by omega)
  obtain ⟨B,subB,number,few⟩:=Erdos132.EvenDiameterTwelve.sparse_seven T size
    ((card_le_card (levels_mono subT)).trans small)
  have sub : B⊆A:=subB.trans subT
  obtain ⟨pal⟩:=Erdos132.SixPinMeasurements.split_exists_le_five sub small few
  obtain ⟨i,hi,⟨d⟩⟩:=Erdos132.SevenNormalization.seven_points cat4 cat5 cat6 cat7
    normal4_0 normalized5 normalized6 normal7 B number pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨g⟩:=Erdos132.SixPinExcluded.Every.member all_roots (List.mem_range.mpr hi)
  obtain ⟨cloud,pins⟩:=Erdos132.SevenPinGeometry.cloud_from_drawing sub pal d g.geometry.root.width
  exact g.thirteen_impossible cloud order (by rwa [pins])

theorem five_distance_card_le_twelve (A : Finset Plane) (few : (spectrum A).card≤5) : A.card≤12 := by
  by_contra large
  obtain ⟨S,sub,nr⟩:=exists_subset_card_eq (s:=A) (show 13≤A.card by omega)
  have lower:=thirteen_needs_six S nr
  have included:=card_le_card (levels_mono sub)
  omega

end Erdos132.SmallThirteen
#print axioms Erdos132.SmallThirteen.thirteen_needs_six
#print axioms Erdos132.SmallThirteen.five_distance_card_le_twelve
