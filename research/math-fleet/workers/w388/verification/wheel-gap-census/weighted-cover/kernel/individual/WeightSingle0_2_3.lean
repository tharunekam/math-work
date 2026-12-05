prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_0_2_3_weights : WheelWeightedCover.Points := [(1,2),(4,3),(5,2),(8,2),(11,2),(13,3),(14,3),(16,3),(19,3),(20,3),(23,3),(25,4),(26,3),(28,4),(29,3),(34,5),(35,4),(40,2),(41,4),(43,4),(44,5),(46,5),(49,5),(50,5),(53,3),(55,5),(56,4),(58,5),(61,4),(64,4),(65,3),(68,2),(70,4),(71,2),(74,3),(76,4),(79,3),(83,2),(85,3),(86,2),(88,3),(89,2),(91,2),(95,1)]
private def case_0_2_3_fixed : List (Nat × Nat) := [(3,0),(5,2),(7,3)]
private def case_0_2_3_bounds : List (Nat × Nat) := [(11,17),(13,13),(17,10),(19,10),(23,9),(29,8),(31,8),(37,8),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_0_2_3_small : WheelWeightedCover.mass case_0_2_3_weights < 256 := by decide
private theorem case_0_2_3_cap11 : WheelWeightedCover.commonBound
    case_0_2_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 11 17 256
    13355129551297388511039503 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap13 : WheelWeightedCover.commonBound
    case_0_2_3_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 13 13 256
    637861955538655418421772553483 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap17 : WheelWeightedCover.commonBound
    case_0_2_3_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 17 10 256
    2731594827732643341047174772704338905098 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap19 : WheelWeightedCover.commonBound
    case_0_2_3_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 19 10 256
    89902274376569641553568913412162938038520328 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap23 : WheelWeightedCover.commonBound
    case_0_2_3_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 23 9 256
    385007812386665143634815606274388918791756601348195848 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap29 : WheelWeightedCover.commonBound
    case_0_2_3_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 29 8 256
    162500166714231515037899667827989186659239120549678261281391051408648 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap31 : WheelWeightedCover.commonBound
    case_0_2_3_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 31 8 256
    7102005570301356847185545584136339611205923221435367925137305454904672768 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap37 : WheelWeightedCover.commonBound
    case_0_2_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 37 8 256
    7823913993428739166292604967016284969491609830660265404795471467930175225651007848963 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap41 : WheelWeightedCover.commonBound
    case_0_2_3_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 41 8 256
    4272071849584263602940119530443663691784330264823133147654705230304224989966926883310247614874628 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap43 : WheelWeightedCover.commonBound
    case_0_2_3_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 43 7 256
    422147933831266484822668632440990547417734132302878492802387617758814600792120344674101676916649166598 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap47 : WheelWeightedCover.commonBound
    case_0_2_3_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 47 7 256
    3006198867539217823380174829010479602373366447648454533993018074164590496749596912709881288918948708233804841728 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap53 : WheelWeightedCover.commonBound
    case_0_2_3_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 53 7 256
    12961683961372108401079978433001633829733832863023268022625927555520926998860000004562266588189930515557228468928971604483 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap59 : WheelWeightedCover.commonBound
    case_0_2_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 59 6 256
    238173434728280451126210300863368347213548878665169875589548927381046736050668094864894174380661769321969623750920901885884553144180001735168 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap61 : WheelWeightedCover.commonBound
    case_0_2_3_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 61 6 256
    238173434728280451126210300863368347213548878665169875092233279290036151523621669365018759011717021589218982110380187844181516824917586215428 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap67 : WheelWeightedCover.commonBound
    case_0_2_3_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 67 5 256
    10350827725112355714568158071830119899932573573952239399240398558202853650098849666314848001220989581690282933290768293719418646558215359915709786660949459968 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap71 : WheelWeightedCover.commonBound
    case_0_2_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 71 6 256
    15095964871489656542518730629453440482875102065811922816144584819724395911168863452084085917818514177746077581006629946455770262640967380481200376940022618468698736820738 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_cap73 : WheelWeightedCover.commonBound
    case_0_2_3_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_0_2_3_weights 73 5 256
    1947364726380118828890194676095447112632338766919029422144762210545483967055949075720180969208779803158977885596751441529180971212981362281120039270572411021449997391496448 (by decide) case_0_2_3_small (by decide) (by decide)
private theorem case_0_2_3_checked : WheelWeightedCover.valid
    case_0_2_3_weights case_0_2_3_fixed case_0_2_3_bounds := by
  have caps : case_0_2_3_bounds.all (WheelWeightedCover.commonBound case_0_2_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_0_2_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_0_2_3 (a : Nat → Nat) (h3 : a 3 % 3 = 0) (h5 : a 5 % 5 = 2) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_0_2_3_weights case_0_2_3_fixed case_0_2_3_bounds a case_0_2_3_checked
  intro z membership
  simp only [case_0_2_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_0_2_3

end WheelWeighted73
