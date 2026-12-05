prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_3_6_weights : WheelWeightedCover.Points := [(1,2),(2,1),(4,1),(5,2),(7,2),(11,3),(14,1),(16,2),(17,3),(19,3),(22,2),(25,3),(26,2),(29,4),(31,4),(32,3),(35,4),(37,3),(40,4),(44,3),(46,4),(47,4),(49,4),(50,4),(52,3),(56,4),(59,3),(61,4),(64,3),(65,4),(67,4),(70,2),(71,3),(74,2),(77,3),(79,3),(80,2),(82,1),(85,3),(89,2),(91,2),(92,1),(94,1),(95,2)]
private def case_0_3_6_fixed : List (Nat × Nat) := [(3,0),(5,3),(7,6)]
private def case_0_3_6_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,10),(19,8),(23,8),(29,7),(31,7),(37,7),(41,6),(43,6),(47,6),(53,6),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_0_3_6_small : WheelWeightedCover.mass case_0_3_6_weights < 128 := by decide
private theorem case_0_3_6_cap11 : WheelWeightedCover.commonBound
    case_0_3_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 11 12 128
    8329504391405842400779 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap13 : WheelWeightedCover.commonBound
    case_0_3_6_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 13 12 128
    175903540095901595758347659 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap17 : WheelWeightedCover.commonBound
    case_0_3_6_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 17 10 128
    52210108971806026842008006976177286 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap19 : WheelWeightedCover.commonBound
    case_0_3_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 19 8 128
    683924233274862895783366755836441526917 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap23 : WheelWeightedCover.commonBound
    case_0_3_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 23 8 128
    92595558140589352098917622198854527300613047301 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap29 : WheelWeightedCover.commonBound
    case_0_3_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 29 7 128
    5504868037253256271929986970795216235881576927920004383364 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap31 : WheelWeightedCover.commonBound
    case_0_3_6_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 31 7 128
    8304958695484400693057677795732193982691624184134774096312500996 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap37 : WheelWeightedCover.commonBound
    case_0_3_6_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 37 7 128
    227488543065535952145544325412011922152433660708799924671201549976088887557 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap41 : WheelWeightedCover.commonBound
    case_0_3_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 41 6 128
    7801388284589402171114114203563179208302749155525415920811979095462651873491878428929 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap43 : WheelWeightedCover.commonBound
    case_0_3_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 43 6 128
    95493847248002280791491814509906609829022446008597913302982461932340846672617339317404288 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap47 : WheelWeightedCover.commonBound
    case_0_3_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 47 6 128
    34245149639321943195099799431010061037623704420356932701021121190897061452845101710342568292729349 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap53 : WheelWeightedCover.commonBound
    case_0_3_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 53 6 128
    112739289643848383721124551824542266023727312141765014756099135407154000444970998120260638609165857825511981312 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap59 : WheelWeightedCover.commonBound
    case_0_3_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 59 5 128
    40347654457847236357222120783607706309651018590437960965484609918668541132237226196441920119330168892267144360184856835 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap61 : WheelWeightedCover.commonBound
    case_0_3_6_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 61 5 128
    63461413351518323346620226793266803431233159215575057822396335518868431081719117317317124780555764548807885388574264381161732 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap67 : WheelWeightedCover.commonBound
    case_0_3_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 67 4 128
    374321944398635857106660709174876047490460419275618571892091315220204545401751273733126003456505661159613278335004346465065302335044993284 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap71 : WheelWeightedCover.commonBound
    case_0_3_6_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 71 4 128
    6393347128586611370190473900905154743125945958899068728756951046995789404627261917762864768628073969369328332346552519808514056997184855028199866627 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_cap73 : WheelWeightedCover.commonBound
    case_0_3_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_3_6_weights 73 4 128
    1233914825089639812625136610211254836824366713225048364784991214083045963056380219998989149390842132149785662441559966216550021532218582989336322523648 (by decide) case_0_3_6_small (by decide) (by decide)
private theorem case_0_3_6_checked : WheelWeightedCover.valid
    case_0_3_6_weights case_0_3_6_fixed case_0_3_6_bounds := by
  have caps : case_0_3_6_bounds.all (WheelWeightedCover.commonBound case_0_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_3_6_weights case_0_3_6_fixed case_0_3_6_bounds a case_0_3_6_checked
  intro z membership
  simp only [case_0_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_3_6

end WheelWeighted73
