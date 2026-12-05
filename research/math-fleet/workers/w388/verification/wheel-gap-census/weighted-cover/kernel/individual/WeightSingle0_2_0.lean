prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_0_weights : WheelWeightedCover.Points := [(1,4),(4,1),(5,5),(8,3),(10,4),(11,6),(13,5),(16,4),(19,6),(20,2),(23,8),(25,9),(26,5),(29,7),(31,9),(34,7),(38,8),(40,9),(41,10),(43,10),(44,9),(46,9),(50,10),(53,10),(55,10),(58,7),(59,10),(61,7),(64,5),(65,10),(68,6),(71,8),(73,8),(74,6),(76,3),(79,6),(80,5),(83,6),(85,5),(86,3),(88,3),(89,6),(94,2),(95,5)]
private def case_0_2_0_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,0)]
private def case_0_2_0_bounds : List (Nat × Nat) := [(11,30),(13,29),(17,25),(19,22),(23,19),(29,17),(31,17),(37,15),(41,14),(43,15),(47,13),(53,12),(59,10),(61,12),(67,10),(71,10),(73,10)]
private theorem case_0_2_0_small : WheelWeightedCover.mass case_0_2_0_weights < 512 := by decide
private theorem case_0_2_0_cap11 : WheelWeightedCover.commonBound
    case_0_2_0_weights (11,30) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 11 30 512
    33494640697166431746930520604 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap13 : WheelWeightedCover.commonBound
    case_0_2_0_weights (13,29) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 13 29 512
    7155272413620311330569662943214100 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap17 : WheelWeightedCover.commonBound
    case_0_2_0_weights (17,25) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 17 25 512
    312473387646824400430437226689174956341726738 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap19 : WheelWeightedCover.commonBound
    case_0_2_0_weights (19,22) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 19 22 512
    11874969153392798567212242817599727508800465017366 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap23 : WheelWeightedCover.commonBound
    case_0_2_0_weights (23,19) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 23 19 512
    2417496447718310042370719001641662892869113054382075092404241 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap29 : WheelWeightedCover.commonBound
    case_0_2_0_weights (29,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 29 17 512
    21782105529221899905922066349708286426837469307406076075924402401427351937550 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap31 : WheelWeightedCover.commonBound
    case_0_2_0_weights (31,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 31 17 512
    13305973112467689241962564443501378341455006032080397327699372010572223768320019465 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap37 : WheelWeightedCover.commonBound
    case_0_2_0_weights (37,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 37 15 512
    273408296152428341695907157922931125980267771900348005690909552465157739186797657398106006129219590 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap41 : WheelWeightedCover.commonBound
    case_0_2_0_weights (41,14) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 41 14 512
    21159943656830162886065724105349953237286549232465661295921516011751956959863576638310692346222789992131335178 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap43 : WheelWeightedCover.commonBound
    case_0_2_0_weights (43,15) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 43 15 512
    3090341500327621848918862350330888232133455742922282963491515704295357403148113657785671515162820026911295210789389 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap47 : WheelWeightedCover.commonBound
    case_0_2_0_weights (47,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 47 13 512
    380769693694609703725046864515937966249674421783499180942908353679283514414184668366960710725468659684020995915504735905387010 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap53 : WheelWeightedCover.commonBound
    case_0_2_0_weights (53,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 53 12 512
    29073548972205045315666945160430801408130704117447751738091323581066616172141929237522563043735994692908929968778909859418593298181785610 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap59 : WheelWeightedCover.commonBound
    case_0_2_0_weights (59,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 59 10 512
    96107168264767003163007914105522717342249734592062889970987569132980406858517454746148876406571864013108115650763067054201216799319207815912759870234948274186 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap61 : WheelWeightedCover.commonBound
    case_0_2_0_weights (61,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 61 12 512
    70391635208002210484577672096698989262181267208059510282170293220181132902204061682000702659988904763163016751078840400176798314169371258034130598732068389128199 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap67 : WheelWeightedCover.commonBound
    case_0_2_0_weights (67,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 67 10 512
    1267568307562560093083424880896696709516957508028451137318435625906035047219061700139653386893289921851209191665007896408581624751161054438096999257383226222358325721134427804672 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap71 : WheelWeightedCover.commonBound
    case_0_2_0_weights (71,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 71 10 512
    101978495888387590510961028741498857343978588120547637282744411852913109399318677824980900574577409741716673076355222420783644843992806688059601714455291203943557244130467555553008683016 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_cap73 : WheelWeightedCover.commonBound
    case_0_2_0_weights (73,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_0_weights 73 10 512
    18249762572467276762952276933762194041071771372972827842864407354341512521747818945342329070250386173691978980011050705597977239142175771745531820812716872385593752716569393978967690208585192456 (by decide) case_0_2_0_small (by decide) (by decide)
private theorem case_0_2_0_checked : WheelWeightedCover.valid
    case_0_2_0_weights case_0_2_0_fixed case_0_2_0_bounds := by
  have caps : case_0_2_0_bounds.all (WheelWeightedCover.commonBound case_0_2_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_0_weights case_0_2_0_fixed case_0_2_0_bounds a case_0_2_0_checked
  intro z membership
  simp only [case_0_2_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_0

end WheelWeighted73
