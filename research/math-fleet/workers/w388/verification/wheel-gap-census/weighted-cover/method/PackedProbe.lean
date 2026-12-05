prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_0_0_weights : WheelWeightedCover.Points := [(1,2),(2,1),(4,2),(8,1),(11,2),(13,2),(16,2),(17,2),(19,2),(22,3),(23,2),(26,2),(29,3),(31,3),(32,3),(34,3),(37,4),(38,3),(41,3),(43,4),(44,4),(46,4),(47,3),(52,4),(53,4),(58,4),(59,3),(61,3),(62,3),(64,3),(67,3),(68,3),(71,2),(73,3),(74,2),(76,3),(79,2),(82,2),(83,2),(86,2),(88,2),(89,2),(92,1),(94,2)]
private def case_0_0_0_fixed : List (Nat × Nat) := [(3,0),(5,0),(7,0)]
private def case_0_0_0_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_0_0_0_small : WheelWeightedCover.mass case_0_0_0_weights < 128 := by decide
private theorem case_0_0_0_cap11 : WheelWeightedCover.commonBound
    case_0_0_0_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 11 12 128
    11917466469189298619915 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap13 : WheelWeightedCover.commonBound
    case_0_0_0_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 13 12 128
    117727490481976301188138120 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap17 : WheelWeightedCover.commonBound
    case_0_0_0_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 17 8 128
    26165912895467409025975366369526792 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap19 : WheelWeightedCover.commonBound
    case_0_0_0_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 19 8 128
    513113446026767727039339836178971034376 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap23 : WheelWeightedCover.commonBound
    case_0_0_0_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 23 7 128
    138273027079590491506393487508356681787510964871 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap29 : WheelWeightedCover.commonBound
    case_0_0_0_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 29 7 128
    200879613540145414983369059430844513175614786511074215691143 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap31 : WheelWeightedCover.commonBound
    case_0_0_0_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 31 7 128
    6620890775577322985544192021322173390033368297866445530092077958 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap37 : WheelWeightedCover.commonBound
    case_0_0_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 37 6 128
    21713225372976322206357488184244935684180321331357827997880267246898964923014 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap41 : WheelWeightedCover.commonBound
    case_0_0_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 41 6 128
    596561014700170697361043093185820365908071544170439703951792338688927505619960325 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap43 : WheelWeightedCover.commonBound
    case_0_0_0_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 43 6 128
    749900906033692787745636573991751301546875921481621777898511279700369416525873556800262 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap47 : WheelWeightedCover.commonBound
    case_0_0_0_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 47 6 128
    34244644455635380013148051998542198519037240691235245689847053976839362580987512205856921106792709 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap53 : WheelWeightedCover.commonBound
    case_0_0_0_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 53 5 128
    150306725300840380566898381543211842889587790113588200860579782641342019819818062450255064644369412356309008644 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap59 : WheelWeightedCover.commonBound
    case_0_0_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 59 5 128
    661055968809638166515299390216208562761507730210451228246132835591461349187251549870763284365085043904707146284861122216195 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap61 : WheelWeightedCover.commonBound
    case_0_0_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 61 5 128
    64122428972673503665899168961362228386288357294781335204811351846796686984927194520536753770456088249888064254797812563198595 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap67 : WheelWeightedCover.commonBound
    case_0_0_0_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 67 5 128
    2180650300847396195039477033116070693696440048091763843266075804689539491521180785897783894288910181266920881201580203372236939919901315 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap71 : WheelWeightedCover.commonBound
    case_0_0_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 71 4 128
    589900729217900785976633562192775548899619268506666530212122116398409233851282311338834715542029518782451986633520907679795108959765998367473922 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_cap73 : WheelWeightedCover.commonBound
    case_0_0_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_0_0_weights 73 4 128
    818348241874764685404083400840461980829709411130034704037353054146149847510402490003128861916191581311394625351232203559994793414018955353954078179843 (by decide) case_0_0_0_small (by decide) (by decide)
private theorem case_0_0_0_checked : WheelWeightedCover.valid
    case_0_0_0_weights case_0_0_0_fixed case_0_0_0_bounds := by
  have caps : case_0_0_0_bounds.all (WheelWeightedCover.commonBound case_0_0_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_0_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_0_0 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 0) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_0_0_weights case_0_0_0_fixed case_0_0_0_bounds a case_0_0_0_checked
  intro z membership
  simp only [case_0_0_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption

#print axioms case_0_0_0
end WheelWeighted73
