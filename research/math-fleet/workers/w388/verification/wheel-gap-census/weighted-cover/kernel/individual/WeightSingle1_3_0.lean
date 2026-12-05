prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_0_weights : WheelWeightedCover.Points := [(2,2),(5,2),(6,2),(9,4),(11,4),(12,5),(15,3),(17,4),(20,4),(24,4),(26,6),(27,7),(29,6),(30,7),(32,7),(36,8),(39,8),(41,5),(44,8),(45,8),(47,8),(50,9),(51,9),(54,9),(57,9),(59,9),(60,9),(62,9),(65,9),(66,8),(69,7),(71,7),(72,6),(74,7),(75,6),(80,5),(81,6),(86,6),(87,5),(89,6),(90,5),(92,5),(95,5)]
private def case_1_3_0_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,0)]
private def case_1_3_0_bounds : List (Nat × Nat) := [(11,30),(13,24),(17,21),(19,22),(23,18),(29,17),(31,15),(37,14),(41,14),(43,13),(47,14),(53,14),(59,13),(61,11),(67,9),(71,9),(73,9)]
private theorem case_1_3_0_small : WheelWeightedCover.mass case_1_3_0_weights < 512 := by decide
private theorem case_1_3_0_cap11 : WheelWeightedCover.commonBound
    case_1_3_0_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 11 30 512
    37186648204310256168714905108 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap13 : WheelWeightedCover.commonBound
    case_1_3_0_weights (13,24) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 13 24 512
    6180459012828052344601984291055639 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap17 : WheelWeightedCover.commonBound
    case_1_3_0_weights (17,21) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 17 21 512
    201491486489916143535207915495500250538056205 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap19 : WheelWeightedCover.commonBound
    case_1_3_0_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 19 22 512
    35293293548695551363251346113429568486990211192846 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap23 : WheelWeightedCover.commonBound
    case_1_3_0_weights (23,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 23 18 512
    3224103990754692297160568242024887164198464554431117569300492 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap29 : WheelWeightedCover.commonBound
    case_1_3_0_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 29 17 512
    108654193223225374640740121882978782614341290733863952111772821564580140687371 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap31 : WheelWeightedCover.commonBound
    case_1_3_0_weights (31,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 31 15 512
    22821332785848727147511938860836729498098851479478551662966233497043835499115712009 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap37 : WheelWeightedCover.commonBound
    case_1_3_0_weights (37,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 37 14 512
    273807750766191597678418724800849929270784071423339053236958013033416932471415392861721081036672007 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap41 : WheelWeightedCover.commonBound
    case_1_3_0_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 41 14 512
    14150886460932148351244349923539525939535599359472419519163964216107261277560823691986851482803663233601765381 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap43 : WheelWeightedCover.commonBound
    case_1_3_0_weights (43,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 43 13 512
    6012305761720506152140481979773827937046014888062893577929204554185709563816604815055454729076832785123875756550 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap47 : WheelWeightedCover.commonBound
    case_1_3_0_weights (47,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 47 14 512
    1075508654003407440225617655810681399945252333443868491259361498643773923649366955194044422038215704955925695811244259805704 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap53 : WheelWeightedCover.commonBound
    case_1_3_0_weights (53,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 53 14 512
    13423257560464560572894559826385434609966944754707842584421494654736256114335785236481962397737798613437156842519144659950918645269263815168 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap59 : WheelWeightedCover.commonBound
    case_1_3_0_weights (59,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 59 13 512
    241340544537093926197601535708065807550049124985533192548619678138583465186010360237983642438698941221884946525867091361444073612078253729086735686281204233 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap61 : WheelWeightedCover.commonBound
    case_1_3_0_weights (61,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 61 11 512
    32455445537287322192463076650704939211817981917549045446511612046493884373101062774354415099299386127476194528153080883952597552744987054653196995388720913918202368 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap67 : WheelWeightedCover.commonBound
    case_1_3_0_weights (67,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 67 9 512
    519829144608603633418295783908119368398537919996465281221700077286699582527069118003150255261217457997089491775763753353830122557859662795433376913375921759476761889722630429474816 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap71 : WheelWeightedCover.commonBound
    case_1_3_0_weights (71,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 71 9 512
    60915154639998529623115125651385305839295743884415757204363130543627960760021004542338187062944871576011037417171945456056086597776966831911237674493461888297692769860709108655808116689927 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_cap73 : WheelWeightedCover.commonBound
    case_1_3_0_weights (73,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_0_weights 73 9 512
    7023877391744524179096613310090724146058431126204901897542424085669064663545719596546857315361280332904091411599586007226750716974117525121683384783562674699513987947561253031602782912310348353024 (by decide) case_1_3_0_small (by decide) (by decide)
private theorem case_1_3_0_checked : WheelWeightedCover.valid
    case_1_3_0_weights case_1_3_0_fixed case_1_3_0_bounds := by
  have caps : case_1_3_0_bounds.all (WheelWeightedCover.commonBound case_1_3_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_0_weights case_1_3_0_fixed case_1_3_0_bounds a case_1_3_0_checked
  intro z membership
  simp only [case_1_3_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_0

end WheelWeighted73
