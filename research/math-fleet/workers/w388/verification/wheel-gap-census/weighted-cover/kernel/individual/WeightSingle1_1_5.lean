prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_1_5_weights : WheelWeightedCover.Points := [(2,13),(3,8),(8,16),(9,2),(14,16),(15,14),(17,9),(18,15),(20,19),(23,16),(24,12),(27,9),(29,19),(30,25),(32,26),(35,15),(38,29),(39,16),(42,24),(44,29),(45,29),(48,28),(50,29),(53,29),(57,26),(59,25),(60,29),(62,29),(63,23),(65,29),(69,19),(72,22),(74,21),(77,22),(78,26),(80,25),(83,9),(84,11),(87,13),(90,16),(92,18),(93,10),(95,10)]
private def case_1_1_5_fixed : List (Nat × Nat) := [(3,1),(5,1),(7,5)]
private def case_1_1_5_bounds : List (Nat × Nat) := [(11,85),(13,79),(17,75),(19,65),(23,54),(29,50),(31,49),(37,45),(41,41),(43,42),(47,47),(53,34),(59,37),(61,36),(67,32),(71,29),(73,29)]
private theorem case_1_1_5_small : WheelWeightedCover.mass case_1_1_5_weights < 1024 := by decide
private theorem case_1_1_5_cap11 : WheelWeightedCover.commonBound
    case_1_1_5_weights (11,85) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 11 85 1024
    86291951236389165941576750406707 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap13 : WheelWeightedCover.commonBound
    case_1_1_5_weights (13,79) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 13 79 1024
    89141409609454673757591130431484403783 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap17 : WheelWeightedCover.commonBound
    case_1_1_5_weights (17,75) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 17 75 1024
    58530102411446047408275062986589585238209330201609 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap19 : WheelWeightedCover.commonBound
    case_1_1_5_weights (19,65) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 19 65 1024
    23047344542423175548204072552238794653788595272479204417 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap23 : WheelWeightedCover.commonBound
    case_1_1_5_weights (23,54) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 23 54 1024
    48938981654327385645894311177963022630865911185516596035896367667253 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap29 : WheelWeightedCover.commonBound
    case_1_1_5_weights (29,50) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 29 50 1024
    50526485831942970236280381800561982866049616183597622846733740207840896809010179655712 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap31 : WheelWeightedCover.commonBound
    case_1_1_5_weights (31,49) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 31 49 1024
    87688112710320593360927291648146674894672014554203173589386077705892019019766765818995590183 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap37 : WheelWeightedCover.commonBound
    case_1_1_5_weights (37,45) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 37 45 1024
    84859448887752113509793655678025970232427171626313739820672118291479781369961596414287803609356500061942805 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap41 : WheelWeightedCover.commonBound
    case_1_1_5_weights (41,41) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 41 41 1024
    103462342974870141563380345223419899126034761032466493965800606366687069909053836931791037222830041446516058155661689856 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap43 : WheelWeightedCover.commonBound
    case_1_1_5_weights (43,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 43 42 1024
    65013555699251402596023387052451641407614376486585949719399399570055379452971296934945040586400814098911120421215341307066624000 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap47 : WheelWeightedCover.commonBound
    case_1_1_5_weights (47,47) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 47 47 1024
    29908042208942568529540307951175524436704778653324444034932599934304779931801937985755911971534956477772466394187438905024234002634968700928 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap53 : WheelWeightedCover.commonBound
    case_1_1_5_weights (53,34) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 53 34 1024
    94928415037947607473794289481058177328723334583725411213510890509343272859055000231250979936916499133879094492497041376693630939414444875907306391339037 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap59 : WheelWeightedCover.commonBound
    case_1_1_5_weights (59,37) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 59 37 1024
    100477975598550645477831696872317669822310665361261506368214854595602867456815616318399018776923442191606798074391230711428292876683930484739345365100298959572606122753815577 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap61 : WheelWeightedCover.commonBound
    case_1_1_5_weights (61,36) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 61 36 1024
    120437258130470155012561655357485017740717000357933191830764369157019436806495413288112601052991385422220656890048490448550562814271900064613766116893406475932740641806308642614440960 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap67 : WheelWeightedCover.commonBound
    case_1_1_5_weights (67,32) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 67 32 1024
    135486339183783780201045507272709317208828718312707428735857144618956196157042339574291574915979944518526085589628599214571800479710415682593206833649024415048340807182650683513100615261832152612864 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap71 : WheelWeightedCover.commonBound
    case_1_1_5_weights (71,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 71 29 1024
    97600177860896322899319338247703432856351279877404437439472216372393973288803073012719214399412358541041640499467145359561649419336672558268442552204685510591746980185038506544315290990708214768767043028146176 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_cap73 : WheelWeightedCover.commonBound
    case_1_1_5_weights (73,29) :=
  WheelWeightedCover.commonBound_of_packed case_1_1_5_weights 73 29 1024
    121344349885843898432928343462799441751081921256223751641144364156228591895726721331633593055483003331755626199171030977433380771767361530367500993620895340328530971550345011690913468195023683720714770080216554763473920 (by decide) case_1_1_5_small (by decide) (by decide)
private theorem case_1_1_5_checked : WheelWeightedCover.valid
    case_1_1_5_weights case_1_1_5_fixed case_1_1_5_bounds := by
  have caps : case_1_1_5_bounds.all (WheelWeightedCover.commonBound case_1_1_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_1_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_1_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_1_5_weights case_1_1_5_fixed case_1_1_5_bounds a case_1_1_5_checked
  intro z membership
  simp only [case_1_1_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_1_5

end WheelWeighted73
