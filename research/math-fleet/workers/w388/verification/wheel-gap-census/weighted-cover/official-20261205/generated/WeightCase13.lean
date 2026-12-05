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

private def case_1_3_1_weights : WheelWeightedCover.Points := [(2,15),(5,3),(6,15),(9,2),(11,15),(12,19),(14,18),(17,14),(20,22),(21,7),(24,21),(26,26),(27,16),(30,24),(32,28),(35,24),(39,23),(41,28),(42,28),(44,28),(45,27),(47,27),(51,23),(54,24),(56,28),(59,20),(60,28),(62,27),(65,16),(66,21),(69,13),(72,17),(74,23),(75,14),(77,13),(80,19),(81,7),(84,14),(86,15),(87,6),(89,7),(90,15),(95,7)]
private def case_1_3_1_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,1)]
private def case_1_3_1_bounds : List (Nat × Nat) := [(11,81),(13,86),(17,69),(19,58),(23,50),(29,50),(31,45),(37,41),(41,42),(43,42),(47,39),(53,35),(59,31),(61,32),(67,28),(71,28),(73,29)]
private theorem case_1_3_1_small : WheelWeightedCover.mass case_1_3_1_weights < 1024 := by decide
private theorem case_1_3_1_cap11 : WheelWeightedCover.commonBound
    case_1_3_1_weights (11,81) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 11 81 1024
    102780062515006778051094461367373 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap13 : WheelWeightedCover.commonBound
    case_1_3_1_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 13 86 1024
    93101828938027829058270926192924220481 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap17 : WheelWeightedCover.commonBound
    case_1_3_1_weights (17,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 17 69 1024
    20531005527654889187951636063593055719256675635237 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap19 : WheelWeightedCover.commonBound
    case_1_3_1_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 19 58 1024
    64420256266790402235231691455558216367260369125925513223 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap23 : WheelWeightedCover.commonBound
    case_1_3_1_weights (23,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 23 50 1024
    45577265644685245316612791794623607823553787286096561351049465610253 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap29 : WheelWeightedCover.commonBound
    case_1_3_1_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 29 50 1024
    29223581587745021643364510461089660472495437283197058617076875619008841347439232331782 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap31 : WheelWeightedCover.commonBound
    case_1_3_1_weights (31,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 31 45 1024
    48944631671599185733675977341811152478971186271210891300488326178013773627167768431185391643 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap37 : WheelWeightedCover.commonBound
    case_1_3_1_weights (37,41) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 37 41 1024
    94033443343168449379470667076365051664015714276669731787103682994450509533402506370243154129086850485205015 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap41 : WheelWeightedCover.commonBound
    case_1_3_1_weights (41,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 41 42 1024
    18181661739294854616663676857794996233970669523971562158741834524532486799112862309162017737999449948377017729178825420828 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap43 : WheelWeightedCover.commonBound
    case_1_3_1_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 43 42 1024
    75926244409389830273324344135796520984157022996047566421900381519992212491861011607783729169821952551767859629651727102450370575 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap47 : WheelWeightedCover.commonBound
    case_1_3_1_weights (47,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 47 39 1024
    78578121894283825538803225468278633138536815660248387603613379148183023062423864567159114561738530487262255217106221231287082536269782043 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap53 : WheelWeightedCover.commonBound
    case_1_3_1_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 53 35 1024
    77094895597252245130482758995335395386468930214031651141306972998484591553270284834703445773467575918843444451154777601447941392057522529168506285070508032 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap59 : WheelWeightedCover.commonBound
    case_1_3_1_weights (59,31) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 59 31 1024
    105671034274148090187029675482256006999284460851443652706219443209635022730031240467231897888749689478097311743287012188075061014494711209264555552496747291705742793404436 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap61 : WheelWeightedCover.commonBound
    case_1_3_1_weights (61,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 61 32 1024
    116267481154728180766342513739627259895061462350261002756432889066265018709054189082952529235586988959870932402980558240499029541691026188816720427989361526229529173888238659860196352 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap67 : WheelWeightedCover.commonBound
    case_1_3_1_weights (67,28) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 67 28 1024
    100540131421536631833752470234267094419403747095907274558222562515998967845387282181439098999851220827434422147321384965846169419904402164653479921471390370015063145680697594831561185808626991880994816 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap71 : WheelWeightedCover.commonBound
    case_1_3_1_weights (71,28) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 71 28 1024
    66779069163165966962682011206254103683636642697432321484069043835462326193598626719877189380275671134568778049241372176881188378152585424624056674037590809858254599921323212828523319544080131129754181337891840 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_cap73 : WheelWeightedCover.commonBound
    case_1_3_1_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_1_weights 73 29 1024
    93766088539512853241554346489007545731592026538083552696685901219744424921673995135785846752921935373450014324941488873124372268131056827585498307772307148005628857818567939367484704421983231894449976926443322261658624 (by decide) case_1_3_1_small (by decide) (by decide)
private theorem case_1_3_1_checked : WheelWeightedCover.valid
    case_1_3_1_weights case_1_3_1_fixed case_1_3_1_bounds := by
  have caps : case_1_3_1_bounds.all (WheelWeightedCover.commonBound case_1_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_1_weights case_1_3_1_fixed case_1_3_1_bounds a case_1_3_1_checked
  intro z membership
  simp only [case_1_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_1

private def case_1_3_2_weights : WheelWeightedCover.Points := [(5,18),(6,3),(11,19),(12,14),(14,14),(15,15),(17,21),(20,15),(21,19),(24,10),(26,22),(27,29),(29,28),(32,22),(35,32),(36,14),(39,27),(41,32),(42,21),(45,32),(47,32),(50,32),(54,28),(56,22),(57,32),(59,32),(60,26),(62,27),(66,21),(69,25),(71,18),(74,17),(75,25),(77,29),(80,10),(81,15),(84,11),(87,17),(89,25),(90,11),(92,11),(95,18)]
private def case_1_3_2_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,2)]
private def case_1_3_2_bounds : List (Nat × Nat) := [(11,95),(13,86),(17,78),(19,71),(23,61),(29,51),(31,54),(37,49),(41,46),(43,47),(47,46),(53,39),(59,32),(61,39),(67,32),(71,32),(73,32)]
private theorem case_1_3_2_small : WheelWeightedCover.mass case_1_3_2_weights < 1024 := by decide
private theorem case_1_3_2_cap11 : WheelWeightedCover.commonBound
    case_1_3_2_weights (11,95) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 11 95 1024
    109093525298654789028907022644293 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap13 : WheelWeightedCover.commonBound
    case_1_3_2_weights (13,86) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 13 86 1024
    71890029901580756461918723035093871665 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap17 : WheelWeightedCover.commonBound
    case_1_3_2_weights (17,78) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 17 78 1024
    62927370348600126016536029181392291569109994365973 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap19 : WheelWeightedCover.commonBound
    case_1_3_2_weights (19,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 19 71 1024
    72105216247966335466355396881990318709077327885500488754 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap23 : WheelWeightedCover.commonBound
    case_1_3_2_weights (23,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 23 61 1024
    53969356527271523468377451707572647699654398178449205044834870536228 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap29 : WheelWeightedCover.commonBound
    case_1_3_2_weights (29,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 29 51 1024
    62262219757216454598667105156513822490951102847055773200350672592386617038655141740589 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap31 : WheelWeightedCover.commonBound
    case_1_3_2_weights (31,54) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 31 54 1024
    22514901196051771377096917770099392386082335297839361345023511363847312694642885206789347355 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap37 : WheelWeightedCover.commonBound
    case_1_3_2_weights (37,49) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 37 49 1024
    32953028430051098070085822840928117394188511926235327757270083572705364380793478514098986236636342279602201617 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap41 : WheelWeightedCover.commonBound
    case_1_3_2_weights (41,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 41 46 1024
    38827052122077751750659299666607866527437087854778917909288115280171791894520189281811213538471349697393125619929617290272 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap43 : WheelWeightedCover.commonBound
    case_1_3_2_weights (43,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 43 47 1024
    56975091906217576416675557143103714348766578051011581148883902275934795049785535185805689237519911563833000522583197838391395328 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap47 : WheelWeightedCover.commonBound
    case_1_3_2_weights (47,46) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 47 46 1024
    125016291202849201049370402831835083647015398231430342963566315956512638169111938822002825972945698422301823025967119905275744524844419104 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap53 : WheelWeightedCover.commonBound
    case_1_3_2_weights (53,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 53 39 1024
    104748499550231275073153643051180014875746029114822856621925849077657026372708407949015441799138501878801773345450107821466931648059221856892472596131840 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap59 : WheelWeightedCover.commonBound
    case_1_3_2_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 59 32 1024
    123748228010674009937872922185111630780404994050449142616587995659413750276405890519585004609417688424011910546850414154687753785618402456772573422736432211099461261532882976 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap61 : WheelWeightedCover.commonBound
    case_1_3_2_weights (61,39) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 61 39 1024
    108017077276181575961950127139583460897404371763465929603461097480097801614232289263789867712437306733560290708705648322525098045197334698333122118051315228830642193163703044135742464 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap67 : WheelWeightedCover.commonBound
    case_1_3_2_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 67 32 1024
    100465380394457509779039849400132696041944309840000715154662862438990632968075943624971369029528672558065600447560038978329766060231823232572267391648728992205061292009626352816695576767889563383234560 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap71 : WheelWeightedCover.commonBound
    case_1_3_2_weights (71,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 71 32 1024
    128421286759361217973583239341542990648920288884306952894157963764739331049759207726710380545810930827062436446155888965944267492960189151129578190549800270174538236200206768720646052128310221871616832089096210 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_cap73 : WheelWeightedCover.commonBound
    case_1_3_2_weights (73,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_2_weights 73 32 1024
    96954953358626379846683899104485873106414512165925624885225207763326635807334843472406828307049056143946577144393523064775340119502880832994291208213991846159087998477523838271289624843830893724839704970474124493824 (by decide) case_1_3_2_small (by decide) (by decide)
private theorem case_1_3_2_checked : WheelWeightedCover.valid
    case_1_3_2_weights case_1_3_2_fixed case_1_3_2_bounds := by
  have caps : case_1_3_2_bounds.all (WheelWeightedCover.commonBound case_1_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_2_weights case_1_3_2_fixed case_1_3_2_bounds a case_1_3_2_checked
  intro z membership
  simp only [case_1_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_2

private def case_1_3_3_weights : WheelWeightedCover.Points := [(2,4),(5,4),(6,2),(9,2),(11,4),(12,2),(14,4),(15,2),(20,4),(21,3),(26,5),(27,3),(29,5),(30,4),(32,6),(35,6),(36,4),(39,2),(41,6),(42,4),(44,6),(47,6),(50,6),(51,2),(54,2),(56,6),(57,3),(60,1),(62,5),(65,5),(69,2),(71,4),(72,2),(74,4),(75,2),(77,4),(81,2),(84,2),(86,4),(89,3),(90,1),(92,3),(95,3)]
private def case_1_3_3_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,3)]
private def case_1_3_3_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,8),(47,8),(53,7),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_3_3_small : WheelWeightedCover.mass case_1_3_3_weights < 256 := by decide
private theorem case_1_3_3_cap11 : WheelWeightedCover.commonBound
    case_1_3_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 11 17 256
    19418630460347057366240014 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap13 : WheelWeightedCover.commonBound
    case_1_3_3_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 13 15 256
    717090122867160797196078418444 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap17 : WheelWeightedCover.commonBound
    case_1_3_3_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 17 13 256
    2732939733951826158499986973961761590274 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap19 : WheelWeightedCover.commonBound
    case_1_3_3_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 19 11 256
    179106608345601753569097460497078754640071174 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap23 : WheelWeightedCover.commonBound
    case_1_3_3_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 23 10 256
    3751726218100672860019194994986540202591798312830469 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap29 : WheelWeightedCover.commonBound
    case_1_3_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 29 9 256
    189670320141972128663923755720733658778073210179874653313978641941509 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap31 : WheelWeightedCover.commonBound
    case_1_3_3_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 31 8 256
    12409367526650526752338063965839492275888607816758774761392829865243641349 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap37 : WheelWeightedCover.commonBound
    case_1_3_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 37 8 256
    2004864651904737244136255950439041045090883793978205454803340997554141277319046745162244 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap41 : WheelWeightedCover.commonBound
    case_1_3_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 41 8 256
    4288661474550209475807893254067830837216103491934810349339823439425858477640324276024795524891654 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap43 : WheelWeightedCover.commonBound
    case_1_3_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 43 8 256
    564310703746602946842233270163094819023497520086361028759774649751380672431087109652404723343593571844 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap47 : WheelWeightedCover.commonBound
    case_1_3_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 47 8 256
    7100708534190387097231115273880156235451532157566860486567542474506811769181933950217406974530441639840973574 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap53 : WheelWeightedCover.commonBound
    case_1_3_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 53 7 256
    1337605437772503224714711690639575023372608059684052789792850095119293877539184850460047845302843912446690668689612863701504 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap59 : WheelWeightedCover.commonBound
    case_1_3_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 59 7 256
    562573194786158623857133276435853697026126516048940472846229695306948433755461966110241016331728518636823117504193250782786552096551600384 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap61 : WheelWeightedCover.commonBound
    case_1_3_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 61 6 256
    3121749112889187017540221086926442741602295168791487199798137858822561341409875117728436479198962920366662868190251482567449060217093662410278144 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap67 : WheelWeightedCover.commonBound
    case_1_3_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 67 6 256
    17161995173264211004111975563842803522885249760800505207112696848692208626372008415670891667747283668900863975907133647247463200804762700958186193536730660864 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap71 : WheelWeightedCover.commonBound
    case_1_3_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 71 6 256
    29484081461080286987651356168082826274131250557388690607489616927781635617380871533294873456121350708285160545369153410223192394173574084128834481843906618732361024004 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_cap73 : WheelWeightedCover.commonBound
    case_1_3_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_3_weights 73 6 256
    498525369953307787545987381581582535497387899663380672215473954926862897136988912146040529183941468678508514753224307394014519702430699535165907646751457451414397317613487104 (by decide) case_1_3_3_small (by decide) (by decide)
private theorem case_1_3_3_checked : WheelWeightedCover.valid
    case_1_3_3_weights case_1_3_3_fixed case_1_3_3_bounds := by
  have caps : case_1_3_3_bounds.all (WheelWeightedCover.commonBound case_1_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_3_weights case_1_3_3_fixed case_1_3_3_bounds a case_1_3_3_checked
  intro z membership
  simp only [case_1_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_3

private def case_1_3_4_weights : WheelWeightedCover.Points := [(2,2),(5,3),(6,1),(9,2),(12,2),(14,2),(15,3),(17,4),(20,3),(21,3),(24,3),(26,3),(27,4),(29,4),(30,3),(35,5),(36,4),(41,2),(42,4),(44,5),(45,5),(47,5),(50,5),(51,5),(54,3),(56,4),(57,4),(59,5),(62,4),(65,4),(66,3),(69,1),(71,4),(72,2),(75,3),(77,4),(80,3),(84,1),(86,2),(87,2),(89,3),(90,1),(92,2)]
private def case_1_3_4_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,4)]
private def case_1_3_4_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,10),(19,10),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,5),(73,5)]
private theorem case_1_3_4_small : WheelWeightedCover.mass case_1_3_4_weights < 256 := by decide
private theorem case_1_3_4_cap11 : WheelWeightedCover.commonBound
    case_1_3_4_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 11 15 256
    14573316212052260643868172 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap13 : WheelWeightedCover.commonBound
    case_1_3_4_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 13 13 256
    954155626149712079774261512967 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap17 : WheelWeightedCover.commonBound
    case_1_3_4_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 17 10 256
    2049700886256618064913993771767344662537 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap19 : WheelWeightedCover.commonBound
    case_1_3_4_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 19 10 256
    156805524183486604939736132535573317478385412 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap23 : WheelWeightedCover.commonBound
    case_1_3_4_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 23 9 256
    482285355569389834244165175979115832738152464609839107 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap29 : WheelWeightedCover.commonBound
    case_1_3_4_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 29 8 256
    162603828680455824696091697818581770677130255442779154459611783038982 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap31 : WheelWeightedCover.commonBound
    case_1_3_4_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 31 8 256
    8862004809034434549548343950258241890524854028657247430737339979363647492 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap37 : WheelWeightedCover.commonBound
    case_1_3_4_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 37 7 256
    2002921982201965137333695577048127098285374575059093517192942571400792524511793593320192 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap41 : WheelWeightedCover.commonBound
    case_1_3_4_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 41 8 256
    25031102065520166419486234740367374452210935206387951004715099645324081495291375510912518784002 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap43 : WheelWeightedCover.commonBound
    case_1_3_4_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 43 7 256
    561576623588422254864847312051475383864105249305889762779487487547597974132664040993616708634061244162 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap47 : WheelWeightedCover.commonBound
    case_1_3_4_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 47 7 256
    16485704868638747597106671302749881634862390564296567944874673402242001438117712734589498032239642220335071237 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap53 : WheelWeightedCover.commonBound
    case_1_3_4_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 53 7 256
    3318191094111259759814633026933859312171477167104601719149271163437576088884233710774187535418551330993145824971555573203712 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap59 : WheelWeightedCover.commonBound
    case_1_3_4_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 59 6 256
    747190241847923531125577300709598685665574677195592517090820677238533068017655755795470312424423034766923786491700968214291331980701335557 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap61 : WheelWeightedCover.commonBound
    case_1_3_4_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 61 6 256
    60972398563601071192702946471698489007837973048602413382735000129075177636621558291331182832115007151116912257816943959598310197691102103995392 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap67 : WheelWeightedCover.commonBound
    case_1_3_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 67 5 256
    2649811897628763062929447739549786398775848285607965407375002141218855893550528814294749663957903730312854519203513280772155133169648938767722243226396654764032 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap71 : WheelWeightedCover.commonBound
    case_1_3_4_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 71 5 256
    14742043371771043535956635511433164904930622293100006031309963235336610603200225003990246814974893518612587938917545428464884822343113719775513427686244639380355547652 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_cap73 : WheelWeightedCover.commonBound
    case_1_3_4_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_4_weights 73 5 256
    498525355211269698236743929886861878847726530462752407926789378747209204691963897965393999879314827532051325080651719773424775328963230313558929928616289580231445659089436672 (by decide) case_1_3_4_small (by decide) (by decide)
private theorem case_1_3_4_checked : WheelWeightedCover.valid
    case_1_3_4_weights case_1_3_4_fixed case_1_3_4_bounds := by
  have caps : case_1_3_4_bounds.all (WheelWeightedCover.commonBound case_1_3_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_4_weights case_1_3_4_fixed case_1_3_4_bounds a case_1_3_4_checked
  intro z membership
  simp only [case_1_3_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_4

private def case_1_3_5_weights : WheelWeightedCover.Points := [(2,2),(6,1),(9,3),(11,3),(14,3),(15,3),(17,2),(20,3),(21,3),(24,3),(27,4),(29,4),(30,4),(32,4),(35,5),(36,5),(39,4),(41,6),(42,6),(44,5),(45,5),(50,6),(51,6),(56,5),(57,5),(59,6),(60,6),(62,5),(65,5),(66,5),(69,4),(71,4),(72,4),(74,4),(77,3),(80,4),(81,3),(84,2),(86,3),(87,3),(90,3),(92,3),(95,1)]
private def case_1_3_5_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,5)]
private def case_1_3_5_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,7),(73,6)]
private theorem case_1_3_5_small : WheelWeightedCover.mass case_1_3_5_weights < 256 := by decide
private theorem case_1_3_5_cap11 : WheelWeightedCover.commonBound
    case_1_3_5_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 11 18 256
    18204982347716739376220688 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap13 : WheelWeightedCover.commonBound
    case_1_3_5_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 13 16 256
    954463930605023773554339942153 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap17 : WheelWeightedCover.commonBound
    case_1_3_5_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 17 13 256
    2738251352306522953755178331135225236488 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap19 : WheelWeightedCover.commonBound
    case_1_3_5_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 19 12 256
    112464692753560404489270768372988731433093638 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap23 : WheelWeightedCover.commonBound
    case_1_3_5_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 23 12 256
    483032200144456554591056511172101768043614137684984583 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap29 : WheelWeightedCover.commonBound
    case_1_3_5_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 29 10 256
    216628206733406619814174511039149688202666358939168807413231500397063 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap31 : WheelWeightedCover.commonBound
    case_1_3_5_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 31 10 256
    12437189979755540838753018234464460336006434509780784981896268155176813573 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap37 : WheelWeightedCover.commonBound
    case_1_3_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 37 9 256
    2504130557206749642969646303084866938304575117481226222599353475190522315332831295176708 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap41 : WheelWeightedCover.commonBound
    case_1_3_5_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 41 9 256
    6474710706623558042035422479271256761239673926522503166024016954396791512489133377038660311188998 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap43 : WheelWeightedCover.commonBound
    case_1_3_5_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 43 8 256
    844278813239329521282437476879425958540131868099518016153711612652914444225401698630132134806144092163 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap47 : WheelWeightedCover.commonBound
    case_1_3_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 47 8 256
    18834318985449712559061666837135070534524512703390022529980264048672895812654366732601946669841177655975739648 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap53 : WheelWeightedCover.commonBound
    case_1_3_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 53 8 256
    3981829312010024833833296721455410233649873954355805010420582196359939973297764991421372821490385633531077144165982054514688 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap59 : WheelWeightedCover.commonBound
    case_1_3_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 59 7 256
    933987760719858836185193103160919659801166532475845070032572134166952926994662240781412046782858359408468984418079950416236436035662382598 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap61 : WheelWeightedCover.commonBound
    case_1_3_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 61 7 256
    18803658217531745176071425749025378330702231426125069642347775965828796499101072979550576448843693080653864591342122741558970301733289441651459328 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap67 : WheelWeightedCover.commonBound
    case_1_3_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 67 6 256
    4410632497656870110501633129534092993779985940788105067155826644309882395638994065109987252620772599855079077534975518054657191910123207059250536324566700392448 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap71 : WheelWeightedCover.commonBound
    case_1_3_5_weights (71,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 71 7 256
    58968167298469081285644400829574830954669887848992822481483290597164521847259721452839795190888170836648091733173533107370462210169427593379658135388772714293753938948 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_cap73 : WheelWeightedCover.commonBound
    case_1_3_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_5_weights 73 6 256
    993186202383602693055786721613921577059655278404441643647731941106331016732938876365523250851349293424523985968187786431108855737716402393408921664488461663214281852664808448 (by decide) case_1_3_5_small (by decide) (by decide)
private theorem case_1_3_5_checked : WheelWeightedCover.valid
    case_1_3_5_weights case_1_3_5_fixed case_1_3_5_bounds := by
  have caps : case_1_3_5_bounds.all (WheelWeightedCover.commonBound case_1_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_5_weights case_1_3_5_fixed case_1_3_5_bounds a case_1_3_5_checked
  intro z membership
  simp only [case_1_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_5

private def case_1_3_6_weights : WheelWeightedCover.Points := [(2,3),(5,2),(9,2),(11,3),(12,3),(14,3),(15,3),(17,3),(21,3),(24,4),(26,3),(29,5),(30,4),(32,3),(35,5),(36,5),(39,5),(42,6),(44,6),(45,5),(47,6),(50,6),(51,6),(54,4),(56,6),(57,5),(59,5),(60,3),(65,5),(66,4),(71,4),(72,3),(74,4),(75,3),(77,4),(80,4),(81,3),(84,3),(86,3),(87,3),(89,3),(92,3),(95,2)]
private def case_1_3_6_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,6)]
private def case_1_3_6_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,9),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_3_6_small : WheelWeightedCover.mass case_1_3_6_weights < 256 := by decide
private theorem case_1_3_6_cap11 : WheelWeightedCover.commonBound
    case_1_3_6_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 11 18 256
    21826926615492637987246353 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap13 : WheelWeightedCover.commonBound
    case_1_3_6_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 13 16 256
    1034927610639547445365007321613 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap17 : WheelWeightedCover.commonBound
    case_1_3_6_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 17 13 256
    3075875385245712014520488124273499244553 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap19 : WheelWeightedCover.commonBound
    case_1_3_6_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 19 12 256
    201756145618317940287666312310110658449049863 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap23 : WheelWeightedCover.commonBound
    case_1_3_6_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 23 12 256
    482282449670787082672929418981891630081733550773045763 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap29 : WheelWeightedCover.commonBound
    case_1_3_6_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 29 10 256
    216313921796987548227092033088665167075225752497947956792815163869448 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap31 : WheelWeightedCover.commonBound
    case_1_3_6_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 31 9 256
    12423278543198741171374173467550245358890477138108611018827847536078029568 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap37 : WheelWeightedCover.commonBound
    case_1_3_6_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 37 9 256
    2502187887735563467711725840993445481755501175432780708084224202680488953305033467233028 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap41 : WheelWeightedCover.commonBound
    case_1_3_6_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 41 9 256
    6483054406479970098989401049936500741449481906121824513801273989113675880135661747929345882981888 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap43 : WheelWeightedCover.commonBound
    case_1_3_6_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 43 9 256
    841544758177050115450615640395517699952262812632238183186307538915602676537081714278027244625637935363 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap47 : WheelWeightedCover.commonBound
    case_1_3_6_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 47 9 256
    18843385888837319725496448771024284808499128759233252635076379004603554868179195830632358213710261473406812678 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap53 : WheelWeightedCover.commonBound
    case_1_3_6_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 53 8 256
    3981829312933509363235423495132128539592336966917138549278609015761921937932201524307812295770461041468015680547859491652608 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap59 : WheelWeightedCover.commonBound
    case_1_3_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 59 7 256
    934714643806869549008781103707964012611649059152099723008181140655758116424284786919172626826850869824558287802171208638511385662017700613 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap61 : WheelWeightedCover.commonBound
    case_1_3_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 61 6 256
    9426218237035979724283512519055000404618959347117897822466417165040293088324179836651645562643313183923128443900885477085978588624048070989119488 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap67 : WheelWeightedCover.commonBound
    case_1_3_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 67 6 256
    3531938396137208124576424997107101093797643516924135252092798567648784434275243902008067807219077481924472661159820129009215658572841362930754480744860945154048 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap71 : WheelWeightedCover.commonBound
    case_1_3_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 71 6 256
    3531938396137208124576424997107101093797643516924135252092798567648784434275243902008067807165157583781911166039406413610552574749839074671685670547145388917508 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap73 : WheelWeightedCover.commonBound
    case_1_3_6_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 73 6 256
    745855741942334392464599052157998133874690081734435752384363327665395287260452810719919672194213065614562643051663689552384468341044215545311717353583739368968185550553351168 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_checked : WheelWeightedCover.valid
    case_1_3_6_weights case_1_3_6_fixed case_1_3_6_bounds := by
  have caps : case_1_3_6_bounds.all (WheelWeightedCover.commonBound case_1_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_6_weights case_1_3_6_fixed case_1_3_6_bounds a case_1_3_6_checked
  intro z membership
  simp only [case_1_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_6

end WheelWeighted73
