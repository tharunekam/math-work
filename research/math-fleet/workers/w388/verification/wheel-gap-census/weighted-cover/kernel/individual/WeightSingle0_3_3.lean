prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_3_weights : WheelWeightedCover.Points := [(1,1),(2,1),(4,1),(5,1),(7,1),(11,1),(14,1),(16,1),(19,1),(20,1),(22,1),(25,1),(26,2),(29,2),(32,2),(34,2),(35,2),(37,1),(40,2),(41,2),(44,2),(46,2),(47,2),(49,2),(50,2),(55,2),(56,2),(61,2),(62,2),(64,2),(65,2),(67,1),(70,1),(71,1),(74,1),(76,1),(77,1),(79,1),(82,1),(85,1),(86,1),(89,1),(91,1),(92,1)]
private def case_0_3_3_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,3)]
private def case_0_3_3_bounds : List (Nat × Nat) := [(11,7),(13,6),(17,4),(19,5),(23,4),(29,4),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,3),(61,3),(67,2),(71,2),(73,2)]
private theorem case_0_3_3_small : WheelWeightedCover.mass case_0_3_3_weights < 64 := by decide
private theorem case_0_3_3_cap11 : WheelWeightedCover.commonBound
    case_0_3_3_weights (11,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 11 7 64
    5838103559703650759 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap13 : WheelWeightedCover.commonBound
    case_0_3_3_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 13 6 64
    19336908991301451792773 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap17 : WheelWeightedCover.commonBound
    case_0_3_3_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 17 4 64
    321943009581753969063397961987 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap19 : WheelWeightedCover.commonBound
    case_0_3_3_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 19 5 64
    989088134552416654713396189475010 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap23 : WheelWeightedCover.commonBound
    case_0_3_3_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 23 4 64
    11146969593820056292211464013908670427395 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap29 : WheelWeightedCover.commonBound
    case_0_3_3_weights (29,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 29 4 64
    392049263768156372150788416128728068927578365239362 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap31 : WheelWeightedCover.commonBound
    case_0_3_3_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 31 4 64
    4669328384119008315381613380169570213285374118270611650 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap37 : WheelWeightedCover.commonBound
    case_0_3_3_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 37 3 64
    3368556431062525332849780343136710473502492035761048108277702722 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap41 : WheelWeightedCover.commonBound
    case_0_3_3_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 41 3 64
    3534132338990751505319217919459778379248921509044602089428690018107134019 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap43 : WheelWeightedCover.commonBound
    case_0_3_3_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 43 3 64
    7466723309587506854057991476941792842740854838541199014699054911794031890625 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap47 : WheelWeightedCover.commonBound
    case_0_3_3_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 47 3 64
    244819684909538322091798462682159968102630737281067349541488658270659042008594133058 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap53 : WheelWeightedCover.commonBound
    case_0_3_3_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 53 3 64
    4137745111173459976189151031632020340430430694650087559666493048789275968645553801872814144 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap59 : WheelWeightedCover.commonBound
    case_0_3_3_weights (59,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 59 3 64
    284342594225929295279598749501451890077697918024112963180415846133007644308831381578298866505072783424 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap61 : WheelWeightedCover.commonBound
    case_0_3_3_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 61 3 64
    284342594225929295279598749501451890077697510110580245870101038868485422695270659358230353350834524354 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap67 : WheelWeightedCover.commonBound
    case_0_3_3_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 67 2 64
    5122280345405571260231325479426530361543183372291205061752112438180488547672838056539958131280571484451184338392059969 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap71 : WheelWeightedCover.commonBound
    case_0_3_3_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 71 2 64
    2707695582286650954346974985610243670611173261788050563375177849833504721674907886088037785039134357957124322399511167300276289 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_cap73 : WheelWeightedCover.commonBound
    case_0_3_3_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_3_weights 73 2 64
    175999551464837579677997861494552975135388490472776586511530151638247336459526509326086438080168807528429869121171163880131661952 (by decide) case_0_3_3_small (by decide) (by decide)
private theorem case_0_3_3_checked : WheelWeightedCover.valid
    case_0_3_3_weights case_0_3_3_fixed case_0_3_3_bounds := by
  have caps : case_0_3_3_bounds.all (WheelWeightedCover.commonBound case_0_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_3_weights case_0_3_3_fixed case_0_3_3_bounds a case_0_3_3_checked
  intro z membership
  simp only [case_0_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_3

end WheelWeighted73
