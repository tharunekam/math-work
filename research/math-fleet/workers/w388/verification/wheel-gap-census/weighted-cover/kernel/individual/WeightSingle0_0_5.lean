prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_5_weights : WheelWeightedCover.Points := [(1,1),(2,2),(4,2),(7,2),(8,2),(11,1),(13,2),(14,2),(16,3),(17,2),(22,3),(23,2),(28,3),(29,2),(31,3),(32,3),(34,4),(37,4),(38,4),(41,3),(43,4),(44,4),(46,4),(49,3),(52,4),(53,3),(56,2),(58,4),(59,3),(62,3),(64,3),(67,2),(71,2),(73,2),(74,2),(76,3),(77,2),(79,2),(83,1),(86,2),(88,2),(91,1),(92,1),(94,2)]
private def case_0_0_5_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,5)]
private def case_0_0_5_bounds : List (Nat × Nat) := [(11,12),(13,10),(17,10),(19,8),(23,8),(29,6),(31,6),(37,6),(41,6),(43,6),(47,5),(53,5),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_0_5_small : WheelWeightedCover.mass case_0_0_5_weights < 128 := by decide
private theorem case_0_0_5_cap11 : WheelWeightedCover.commonBound
    case_0_0_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 11 12 128
    11908171035262901716364 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap13 : WheelWeightedCover.commonBound
    case_0_0_5_weights (13,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 13 10 128
    175306096602870938675086471 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap17 : WheelWeightedCover.commonBound
    case_0_0_5_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 17 10 128
    26247035087197656634784870326944646 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap19 : WheelWeightedCover.commonBound
    case_0_0_5_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 19 8 128
    683254670680929552554501960021829567367 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap23 : WheelWeightedCover.commonBound
    case_0_0_5_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 23 8 128
    92419885580195342538622709601295330706421022855 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap29 : WheelWeightedCover.commonBound
    case_0_0_5_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 29 6 128
    503737463295306929379553285547289664969147758031024471229190 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap31 : WheelWeightedCover.commonBound
    case_0_0_5_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 31 6 128
    1684676823057386194445586658472270523581925997021492239468151558 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap37 : WheelWeightedCover.commonBound
    case_0_0_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 37 6 128
    14476661506776722779682301259225751785116834377833309354816002256740825514630 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap41 : WheelWeightedCover.commonBound
    case_0_0_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 41 6 128
    715146588532021952234580084190001955781116791183789450564419109116095933146300675 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap43 : WheelWeightedCover.commonBound
    case_0_0_5_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 43 6 128
    747928001511126735805065034958796305537528440865607450163672880843162200504599320789638 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap47 : WheelWeightedCover.commonBound
    case_0_0_5_weights (47,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 47 5 128
    34245165873187947499697196261683579065029999643095571008885986480078189351144969081693472443940994 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap53 : WheelWeightedCover.commonBound
    case_0_0_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 53 5 128
    150306779051433316747024917035504950916762613653264252077389953424741006765916860364901884503933685916709716099 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap59 : WheelWeightedCover.commonBound
    case_0_0_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 59 5 128
    661076142632000905332885859570202306565043543356294115688040999638552351091742344243042373784184014737597895284632743608451 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap61 : WheelWeightedCover.commonBound
    case_0_0_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 61 5 128
    64122449146495866404716755430716222130091893107927178092226305000489432055502738213217673795796760699695161242401838607663616 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap67 : WheelWeightedCover.commonBound
    case_0_0_5_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 67 4 128
    2180649261096260919907727053949569226509405253171664113148005958647111712546579413793451251560667925956645903926760033929105110042968194 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap71 : WheelWeightedCover.commonBound
    case_0_0_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 71 4 128
    3048584749317222259719510952446942920026841883101514061175008616390110735802889909976580898531562026862379376924744786884709313702535301759106 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_cap73 : WheelWeightedCover.commonBound
    case_0_0_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_5_weights 73 4 128
    818347655022620216820519683926410740501103431537608080472336903199042065491279374523707433058056937813437868368083573446264960579424721508686998045058 (by decide) case_0_0_5_small (by decide) (by decide)
private theorem case_0_0_5_checked : WheelWeightedCover.valid
    case_0_0_5_weights case_0_0_5_fixed case_0_0_5_bounds := by
  have caps : case_0_0_5_bounds.all (WheelWeightedCover.commonBound case_0_0_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_5_weights case_0_0_5_fixed case_0_0_5_bounds a case_0_0_5_checked
  intro z membership
  simp only [case_0_0_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_0_5

end WheelWeighted73
