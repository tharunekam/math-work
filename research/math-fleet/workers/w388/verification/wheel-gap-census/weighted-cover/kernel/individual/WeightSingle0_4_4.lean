prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_4_4_weights : WheelWeightedCover.Points := [(1,4),(2,24),(5,15),(7,16),(8,33),(10,22),(13,16),(16,23),(17,15),(20,36),(22,32),(23,24),(26,24),(28,33),(31,29),(35,34),(37,36),(38,42),(40,42),(41,33),(43,36),(47,42),(50,42),(52,40),(55,27),(56,42),(58,33),(61,18),(62,42),(65,30),(68,35),(70,36),(71,29),(73,15),(76,27),(77,20),(80,26),(82,18),(83,19),(85,18),(86,26),(91,6),(92,22)]
private def case_0_4_4_fixed : List (Nat × Nat) := [(3,0),(5,4),(7,4)]
private def case_0_4_4_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_0_4_4_small : WheelWeightedCover.mass case_0_4_4_weights < 2048 := by decide
private theorem case_0_4_4_cap11 : WheelWeightedCover.commonBound
    case_0_4_4_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 11 127 2048
    149336251178715580785492149114384463 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap13 : WheelWeightedCover.commonBound
    case_0_4_4_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 13 116 2048
    337839360148493911908589431579379197157492 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap17 : WheelWeightedCover.commonBound
    case_0_4_4_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 17 104 2048
    6226653486779191457455826344421633796427201636875845700 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap19 : WheelWeightedCover.commonBound
    case_0_4_4_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 19 94 2048
    31343539562771492554694147908507831435347839363557304830191685 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap23 : WheelWeightedCover.commonBound
    case_0_4_4_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 23 83 2048
    515919464259744068304070427637544009222521098984098444794953409978161074222 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap29 : WheelWeightedCover.commonBound
    case_0_4_4_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 29 69 2048
    30782675498403844868878304105316718199129111685096233777944550580566517067790203537951035498529 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap31 : WheelWeightedCover.commonBound
    case_0_4_4_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 31 71 2048
    87496454169713927672008541019232734175651154531068065370699070072263466866804018397483398306444877895 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap37 : WheelWeightedCover.commonBound
    case_0_4_4_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 37 64 2048
    2423539713681340786743074766220314810061520315518514454731495713161890290335175390123444520421132292425836371001775058980 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap41 : WheelWeightedCover.commonBound
    case_0_4_4_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 41 61 2048
    119283051353368921862551539854731066843740221548774874619538324861402855548993416925263326913738885006973108867020062665444025356564531 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap43 : WheelWeightedCover.commonBound
    case_0_4_4_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 43 62 2048
    214545520499702311522297370375368317561914328405857714010299271771182911323999943428747772826824740764645811156811024908999087111167172157502 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap47 : WheelWeightedCover.commonBound
    case_0_4_4_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 47 60 2048
    2250756608781399651967373204148736966488311325860425356686295297238851532603123681097112676279955198623977095010692279571733411778269444805977530441770 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap53 : WheelWeightedCover.commonBound
    case_0_4_4_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 53 51 2048
    618326158474188933742382185925358579734065272895225524908930625852451556900035732834867191738503460357464545237463331291201764366065443287442442420159594170412132409658056704 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap59 : WheelWeightedCover.commonBound
    case_0_4_4_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 59 42 2048
    37640146520559689537680860042561106462626042700771135153764345477503813285510183598523832707857764125340790424976168384700271649221876924766011613668633207257158503196844998201016538663001006080 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap61 : WheelWeightedCover.commonBound
    case_0_4_4_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 61 51 2048
    37640146520559689537680860042561106462626042700771135153764345477503813285510183598110434267884677875681423913014190824110176324065094572108277951645648954192428289987177483297183313837424734226 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap67 : WheelWeightedCover.commonBound
    case_0_4_4_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 67 42 2048
    5170923997501054146056407933053744965940521044098266770319831917212898575058805108507452423297986672395898192194410698535144754882855224162457252528537418961495942843521027993893503694489287782495133875201009824905216 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap71 : WheelWeightedCover.commonBound
    case_0_4_4_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 71 42 2048
    223562657112184155244864770255557697175697182244961668733940241716418210991570991478966435082909121508472719334107050660338099649051979160130476410682877781765179872453409185530281289253890153040412849274985505967112847636866103517213 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_cap73 : WheelWeightedCover.commonBound
    case_0_4_4_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_0_4_4_weights 73 42 2048
    369052180808807004460717623885315364744443594496624342183816254811489290938788755123333088263686795595249941925590141850104108027569320204506766915767666198660289139539845377855559859112914723875866916663716952124989746934001427074261007 (by decide) case_0_4_4_small (by decide) (by decide)
private theorem case_0_4_4_checked : WheelWeightedCover.valid
    case_0_4_4_weights case_0_4_4_fixed case_0_4_4_bounds := by
  have caps : case_0_4_4_bounds.all (WheelWeightedCover.commonBound case_0_4_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_4_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_4_4 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_4_4_weights case_0_4_4_fixed case_0_4_4_bounds a case_0_4_4_checked
  intro z membership
  simp only [case_0_4_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_4_4

end WheelWeighted73
