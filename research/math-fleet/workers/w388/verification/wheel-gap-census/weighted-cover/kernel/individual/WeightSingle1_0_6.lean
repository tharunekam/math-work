prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_0_6_weights : WheelWeightedCover.Points := [(2,22),(3,6),(8,26),(9,18),(11,19),(12,18),(14,26),(17,20),(18,27),(21,15),(23,29),(24,36),(26,35),(29,30),(32,42),(33,18),(36,33),(38,42),(39,27),(42,40),(44,42),(47,42),(51,36),(53,33),(54,42),(56,42),(57,36),(59,34),(63,29),(66,33),(68,24),(71,24),(72,32),(74,36),(77,15),(78,23),(81,16),(84,22),(86,33),(87,16),(89,15),(92,24),(93,4)]
private def case_1_0_6_fixed : List (Nat × Nat) := [(3,1),(5,0),(7,6)]
private def case_1_0_6_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_1_0_6_small : WheelWeightedCover.mass case_1_0_6_weights < 2048 := by decide
private theorem case_1_0_6_cap11 : WheelWeightedCover.commonBound
    case_1_0_6_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 11 127 2048
    149357157200610478637567664848107647 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap13 : WheelWeightedCover.commonBound
    case_1_0_6_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 13 116 2048
    604604751319757115712961947882756981891157 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap17 : WheelWeightedCover.commonBound
    case_1_0_6_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 17 104 2048
    3834747050476497367807383395106695335854516790221725776 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap19 : WheelWeightedCover.commonBound
    case_1_0_6_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 19 94 2048
    27737930414971633154081036722380340150610075938408032070881358 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap23 : WheelWeightedCover.commonBound
    case_1_0_6_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 23 83 2048
    169814098902375809977920016506417992403962305947753572254993186746685100085 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap29 : WheelWeightedCover.commonBound
    case_1_0_6_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 29 69 2048
    35992905014256036043353921792078776747032738531999174550733951136357728147388199179134655598638 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap31 : WheelWeightedCover.commonBound
    case_1_0_6_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 31 71 2048
    52526074934520511317750055448590375186716229057904261888967342034345489871297017461350547862436591620 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap37 : WheelWeightedCover.commonBound
    case_1_0_6_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 37 64 2048
    5328413025773913988025258913568900925650242167064546338074872773107628051918344129682451523764959401438782600038492229668 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap41 : WheelWeightedCover.commonBound
    case_1_0_6_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 41 61 2048
    45464879747651057781671924878022698672251781999425947843812774255470461006070017169222157192484166305479345107192595276461668929978368 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap43 : WheelWeightedCover.commonBound
    case_1_0_6_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 43 62 2048
    476468950007315260915198626220124167927609913549476297081010561813889174568145945429788507136907573387920451305057204613480449983800389259297 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap47 : WheelWeightedCover.commonBound
    case_1_0_6_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 47 60 2048
    840445136393015206429413829172307412392958464927802298121615844394072759129457355111141760583872065961643361337160226659574669946201544071246754869149738 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap53 : WheelWeightedCover.commonBound
    case_1_0_6_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 53 51 2048
    271725294587168997455251870497159341020177360467329659894259728951257480284899488388389876087717084780847866686628743407275116982638296183486775683749595331549120935579681 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap59 : WheelWeightedCover.commonBound
    case_1_0_6_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 59 42 2048
    20061209464531733657575131379819120867360654524478035802641062934220236609348572103815712487767791547870155053803363803487648695185177502744175636440919999901433727916778556798833623478304802 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap61 : WheelWeightedCover.commonBound
    case_1_0_6_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 61 51 2048
    79422986332776638897839172887162051202862189214837455749558385992653516331005265292712669065048183379439710575254058398656166961410526080692108202143688606363468302024434596499222314823790610087936 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap67 : WheelWeightedCover.commonBound
    case_1_0_6_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 67 42 2048
    11649057580863146715109706769814709483303261876349393312947361154540406154797202999205654951381782317395637541330563059464012443231922060304474410151853074329734212738198058302190911189261614199444425771533956558580924416 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap71 : WheelWeightedCover.commonBound
    case_1_0_6_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 71 42 2048
    35534330778254715304117620149589488212007594656946033403662387304036515090784043736050619036632882853427391798190285010513886033625666827917143050612090574261600218019812387221924014953435254660073866115825652201237423616753688 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_cap73 : WheelWeightedCover.commonBound
    case_1_0_6_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_0_6_weights 73 42 2048
    833807041587108376373081499114728977965628325623753807131511999247000542940213808642137550494883319488639761198789483993575209473784747846506918251801842195353923497469086560051246084102445283338425290611125707602828728888044966036618944512 (by decide) case_1_0_6_small (by decide) (by decide)
private theorem case_1_0_6_checked : WheelWeightedCover.valid
    case_1_0_6_weights case_1_0_6_fixed case_1_0_6_bounds := by
  have caps : case_1_0_6_bounds.all (WheelWeightedCover.commonBound case_1_0_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_0_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_0_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_0_6_weights case_1_0_6_fixed case_1_0_6_bounds a case_1_0_6_checked
  intro z membership
  simp only [case_1_0_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_0_6

end WheelWeighted73
