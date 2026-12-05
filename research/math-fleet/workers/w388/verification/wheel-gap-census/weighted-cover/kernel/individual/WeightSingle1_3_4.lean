prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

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

end WheelWeighted73
