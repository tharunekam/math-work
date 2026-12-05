prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_5_weights : WheelWeightedCover.Points := [(1,5),(2,2),(7,6),(8,3),(10,3),(11,5),(13,6),(16,5),(17,6),(20,3),(22,6),(23,8),(25,8),(28,6),(31,10),(32,5),(35,7),(37,10),(38,7),(41,10),(43,10),(46,10),(50,9),(52,9),(53,10),(55,10),(56,9),(58,8),(62,7),(65,9),(67,7),(70,5),(71,9),(73,8),(76,2),(77,6),(80,4),(83,5),(85,6),(86,4),(88,3),(91,5),(92,1),(95,4)]
private def case_0_4_5_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,5)]
private def case_0_4_5_bounds : List (Nat × Nat) := [(11,30),(13,29),(17,25),(19,22),(23,19),(29,17),(31,17),(37,15),(41,14),(43,15),(47,13),(53,12),(59,10),(61,12),(67,10),(71,10),(73,10)]
private theorem case_0_4_5_small : WheelWeightedCover.mass case_0_4_5_weights < 512 := by decide
private theorem case_0_4_5_cap11 : WheelWeightedCover.commonBound
    case_0_4_5_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 11 30 512
    35965675590850153554878151198 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap13 : WheelWeightedCover.commonBound
    case_0_4_5_weights (13,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 13 29 512
    6831395112873891026198280581423133 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap17 : WheelWeightedCover.commonBound
    case_0_4_5_weights (17,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 17 25 512
    468752827941520435812819109978852383076397580 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap19 : WheelWeightedCover.commonBound
    case_0_4_5_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 19 22 512
    111257281112340234529273790172342903341267745778701 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap23 : WheelWeightedCover.commonBound
    case_0_4_5_weights (23,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 23 19 512
    4424592044149156746036417074470072717137683590818354317497363 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap29 : WheelWeightedCover.commonBound
    case_0_4_5_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 29 17 512
    72582354192965136866031338369129970119343726298870169771989751781105899409416 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap31 : WheelWeightedCover.commonBound
    case_0_4_5_weights (31,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 31 17 512
    1915707859537574348083764272478632507737336907663766635785644885714559803189629969 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap37 : WheelWeightedCover.commonBound
    case_0_4_5_weights (37,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 37 15 512
    273874762370350386306707931320342452521823488907286554368491410232342541312392326231512516075198474 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap41 : WheelWeightedCover.commonBound
    case_0_4_5_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 41 14 512
    18410876966415035060471181727643287099193613844851760853383795728995699049761188247948786788261295821952010 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap43 : WheelWeightedCover.commonBound
    case_0_4_5_weights (43,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 43 15 512
    3705974361711656146774277710356097561118847319144525383377902967403219906256672344377779429040828658478887048841742 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap47 : WheelWeightedCover.commonBound
    case_0_4_5_weights (47,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 47 13 512
    423159262127120914192482964451424864817293948666546961678973719780068043023821707857685298602688213013075539871222057514045952 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap53 : WheelWeightedCover.commonBound
    case_0_4_5_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 53 12 512
    6859336945696987682705712806671083122470142382426636632438223528369608518096601731583254364654001327137826344919212836363616549091937281378826 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap59 : WheelWeightedCover.commonBound
    case_0_4_5_weights (59,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 59 10 512
    109837234953275766496708869751017324611463664732788072451472620206811091935163668177690555643328731801566636306119997795532325242639231993432692047991647242752 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap61 : WheelWeightedCover.commonBound
    case_0_4_5_weights (61,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 61 12 512
    109837234953275766496708869751017324611463664732788072451472483504162017091727608492700407048792312943261286909439204438286321411929927386078823317032762087424 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap67 : WheelWeightedCover.commonBound
    case_0_4_5_weights (67,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 67 10 512
    1139698496592499936498330218234530534908064685514013618664236976867219511172213611610719003121734880322427030420932081956187967506174530275559265489298997058163607479898631309831 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap71 : WheelWeightedCover.commonBound
    case_0_4_5_weights (71,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 71 10 512
    22277542310607386646853543907589792431753476307781506106293193879680529227039544709932430811005807998022586117234191571187623963063942229833416655046539901265223833187981423922594627902245385 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_cap73 : WheelWeightedCover.commonBound
    case_0_4_5_weights (73,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_5_weights 73 10 512
    20553260321610485870532125769558900754451281758926301193712659524426418781666087783986540081739177107001912979198409024469286794788005852693488732515867406820934629054051787058523845708470553096 (by decide) case_0_4_5_small (by decide) (by decide)
private theorem case_0_4_5_checked : WheelWeightedCover.valid
    case_0_4_5_weights case_0_4_5_fixed case_0_4_5_bounds := by
  have caps : case_0_4_5_bounds.all (WheelWeightedCover.commonBound case_0_4_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_5_weights case_0_4_5_fixed case_0_4_5_bounds a case_0_4_5_checked
  intro z membership
  simp only [case_0_4_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_5

end WheelWeighted73
