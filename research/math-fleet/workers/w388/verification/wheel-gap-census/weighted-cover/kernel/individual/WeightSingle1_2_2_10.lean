prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_2_2_10_weights : WheelWeightedCover.Points := [(3,1),(5,1),(6,1),(8,1),(11,1),(14,1),(15,1),(18,1),(20,2),(24,1),(26,2),(29,2),(33,1),(35,2),(36,2),(38,2),(39,1),(41,2),(45,2),(48,2),(50,2),(53,2),(56,2),(59,2),(60,2),(66,1),(68,2),(69,1),(71,2),(74,1),(75,1),(78,1),(80,2),(81,1),(83,1),(84,1),(89,1)]
private def case_1_2_2_10_fixed : List (Nat × Nat) := [(3,1),(5,2),(7,2),(11,10)]
private def case_1_2_2_10_bounds : List (Nat × Nat) := [(13,6),(17,5),(19,5),(23,4),(29,3),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,2),(61,3),(67,2),(71,2),(73,2)]
private theorem case_1_2_2_10_small : WheelWeightedCover.mass case_1_2_2_10_weights < 64 := by decide
private theorem case_1_2_2_10_cap13 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 13 6 64
    9817217550550602109188 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap17 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (17,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 17 5 64
    320684819957762598677194752258 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap19 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 19 5 64
    1313448269669469045669443329601730 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap23 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 23 4 64
    21783389368563120817669388709885754753089 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap29 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (29,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 29 3 64
    11967539165087419398704960580077395787641287618690 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap31 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 31 4 64
    96535291713498017872456217832614586753710898968530944 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap37 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 37 3 64
    213967422677017138445235561457411868338040730953660973883897155777 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap41 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 41 3 64
    1850537693161993635766218989972580520204438210334155913751592384357208130 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap43 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 43 3 64
    341030398260590199789575343340430675315936586354773769088425416678206611456 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap47 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 47 3 64
    3794282643318855478456960490579741076738039994701133658558864385300051207016677504 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap53 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 53 3 64
    4075066602936067152134473547496615217318595115332136531791162968265586028543230207777832962 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap59 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 59 2 64
    279969160769818553377657549734043092983447311957273678154470878526383252648802615486920807573480538242 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap61 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 61 3 64
    4770477401228509513969060839885890570899948160917336693115741542499745803884069415447642482151492445387620352 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap67 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 67 2 64
    161390617385202264254723457764157302985492502622726417712833546476905843774132815306575350519727765406112717750766145664 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap71 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 71 2 64
    43629855330773792733090665053620652785977694568145183199204533321657259127440322957272349946820362215745616856927637137260546 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_cap73 : WheelWeightedCover.commonBound
    case_1_2_2_10_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_1_2_2_10_weights 73 2 64
    346627341620432631240034863682939083582340612116545217079509152110149320734830643202954073112963943185063844194499775398242684992 (by decide) case_1_2_2_10_small (by decide) (by decide)
private theorem case_1_2_2_10_checked : WheelWeightedCover.valid
    case_1_2_2_10_weights case_1_2_2_10_fixed case_1_2_2_10_bounds := by
  have caps : case_1_2_2_10_bounds.all (WheelWeightedCover.commonBound case_1_2_2_10_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_2_2_10_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_2_2_10 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 2) (h11 : a 11 % 11 = 10) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_2_2_10_weights case_1_2_2_10_fixed case_1_2_2_10_bounds a case_1_2_2_10_checked
  intro z membership
  simp only [case_1_2_2_10_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_1_2_2_10

end WheelWeighted73
