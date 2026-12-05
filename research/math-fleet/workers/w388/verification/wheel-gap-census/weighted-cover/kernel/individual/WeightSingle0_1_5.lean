prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_1_5_weights : WheelWeightedCover.Points := [(2,2),(4,1),(7,2),(8,2),(10,2),(13,2),(14,2),(17,2),(20,3),(22,2),(23,3),(25,2),(28,3),(29,3),(32,3),(34,3),(35,3),(37,3),(38,4),(43,4),(44,4),(49,3),(50,4),(52,4),(53,4),(55,3),(58,3),(59,4),(62,3),(64,3),(65,3),(67,3),(70,2),(73,2),(74,3),(77,2),(79,2),(80,2),(83,2),(85,2),(88,1),(92,2),(94,1),(95,2)]
private def case_0_1_5_fixed : List (Nat × Nat) := [(3,0),(5,1),(7,5)]
private def case_0_1_5_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,8),(19,8),(23,7),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,5),(59,5),(61,5),(67,5),(71,4),(73,4)]
private theorem case_0_1_5_small : WheelWeightedCover.mass case_0_1_5_weights < 128 := by decide
private theorem case_0_1_5_cap11 : WheelWeightedCover.commonBound
    case_0_1_5_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 11 12 128
    14260132610931658212492 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap13 : WheelWeightedCover.commonBound
    case_0_1_5_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 13 12 128
    213842995741384712390870281 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap17 : WheelWeightedCover.commonBound
    case_0_1_5_weights (17,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 17 8 128
    36672193603985399532834140478112647 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap19 : WheelWeightedCover.commonBound
    case_0_1_5_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 19 8 128
    345635910854726559668080517496115921926 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap23 : WheelWeightedCover.commonBound
    case_0_1_5_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 23 7 128
    46930568286442883280957811362431627849881436421 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap29 : WheelWeightedCover.commonBound
    case_0_1_5_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 29 7 128
    302888741757971467979623240607302964302091786169460109378182 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap31 : WheelWeightedCover.commonBound
    case_0_1_5_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 31 7 128
    3330281023239042250305738074899274424086637787289403859434324483 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap37 : WheelWeightedCover.commonBound
    case_0_1_5_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 37 6 128
    14644960590812995588990209021159393418501747649471915694726427774251385782790 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap41 : WheelWeightedCover.commonBound
    case_0_1_5_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 41 6 128
    31068421692406878627640390403228880334542845671491880602846828195866568879098659072 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap43 : WheelWeightedCover.commonBound
    case_0_1_5_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 43 6 128
    63661260077167868576683780224430268138189627348057816674257148653665533010077699220226564 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap47 : WheelWeightedCover.commonBound
    case_0_1_5_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 47 6 128
    135601411121296402215862590074751225201565502071312095047920299517593477557672894685151263539457 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap53 : WheelWeightedCover.commonBound
    case_0_1_5_weights (53,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 53 5 128
    150315953045863101240559288500613075431188915218488108614040367324713571373271095698994526078273629670007193604 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap59 : WheelWeightedCover.commonBound
    case_0_1_5_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 59 5 128
    495792213024113204371940859602930001164318971860788791631177744905270183713647909576450678691682750080623763257571477061636 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap61 : WheelWeightedCover.commonBound
    case_0_1_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 61 5 128
    85110956218175933870217100287797623099200118391274255189778566559411543573674274041755328470980495257738015734682268408512896 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap67 : WheelWeightedCover.commonBound
    case_0_1_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 67 5 128
    281286719390630295397919749350408810763164769158070907486523589520230177741455629287275968909821745087404993149774052943283409873174298627 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap71 : WheelWeightedCover.commonBound
    case_0_1_5_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 71 4 128
    6393345604202291811201886609900891423356993493364086230508958627142487486851243204513887424813962406200810766274595522728869748605731555024492888064 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_cap73 : WheelWeightedCover.commonBound
    case_0_1_5_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_0_1_5_weights 73 4 128
    6393345604202291811201886609900891423356993493364086230508958627142487486851243204513887424813961655034462720172904946116761710963804736670016766338 (by decide) case_0_1_5_small (by decide) (by decide)
private theorem case_0_1_5_checked : WheelWeightedCover.valid
    case_0_1_5_weights case_0_1_5_fixed case_0_1_5_bounds := by
  have caps : case_0_1_5_bounds.all (WheelWeightedCover.commonBound case_0_1_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_1_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_1_5 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_1_5_weights case_0_1_5_fixed case_0_1_5_bounds a case_0_1_5_checked
  intro z membership
  simp only [case_0_1_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_1_5

end WheelWeighted73
