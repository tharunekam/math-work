prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_3_6_weights : WheelWeightedCover.Points := [(2,3),(5,2),(9,2),(11,3),(12,3),(14,3),(15,3),(17,3),(21,3),(24,4),(26,3),(29,5),(30,4),(32,3),(35,5),(36,5),(39,5),(42,6),(44,6),(45,5),(47,6),(50,6),(51,6),(54,4),(56,6),(57,5),(59,5),(60,3),(65,5),(66,4),(71,4),(72,3),(74,4),(75,3),(77,4),(80,4),(81,3),(84,3),(86,3),(87,3),(89,3),(92,3),(95,2)]
private def case_1_3_6_fixed : List (Nat × Nat) := [(3,1),(5,3),(7,6)]
private def case_1_3_6_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,9),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_3_6_small : WheelWeightedCover.mass case_1_3_6_weights < 256 := by decide
private theorem case_1_3_6_cap11 : WheelWeightedCover.commonBound
    case_1_3_6_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 11 18 256
    21826926615492637987246353 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap13 : WheelWeightedCover.commonBound
    case_1_3_6_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 13 16 256
    1034927610639547445365007321613 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap17 : WheelWeightedCover.commonBound
    case_1_3_6_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 17 13 256
    3075875385245712014520488124273499244553 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap19 : WheelWeightedCover.commonBound
    case_1_3_6_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 19 12 256
    201756145618317940287666312310110658449049863 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap23 : WheelWeightedCover.commonBound
    case_1_3_6_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 23 12 256
    482282449670787082672929418981891630081733550773045763 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap29 : WheelWeightedCover.commonBound
    case_1_3_6_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 29 10 256
    216313921796987548227092033088665167075225752497947956792815163869448 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap31 : WheelWeightedCover.commonBound
    case_1_3_6_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 31 9 256
    12423278543198741171374173467550245358890477138108611018827847536078029568 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap37 : WheelWeightedCover.commonBound
    case_1_3_6_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 37 9 256
    2502187887735563467711725840993445481755501175432780708084224202680488953305033467233028 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap41 : WheelWeightedCover.commonBound
    case_1_3_6_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 41 9 256
    6483054406479970098989401049936500741449481906121824513801273989113675880135661747929345882981888 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap43 : WheelWeightedCover.commonBound
    case_1_3_6_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 43 9 256
    841544758177050115450615640395517699952262812632238183186307538915602676537081714278027244625637935363 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap47 : WheelWeightedCover.commonBound
    case_1_3_6_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 47 9 256
    18843385888837319725496448771024284808499128759233252635076379004603554868179195830632358213710261473406812678 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap53 : WheelWeightedCover.commonBound
    case_1_3_6_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 53 8 256
    3981829312933509363235423495132128539592336966917138549278609015761921937932201524307812295770461041468015680547859491652608 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap59 : WheelWeightedCover.commonBound
    case_1_3_6_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 59 7 256
    934714643806869549008781103707964012611649059152099723008181140655758116424284786919172626826850869824558287802171208638511385662017700613 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap61 : WheelWeightedCover.commonBound
    case_1_3_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 61 6 256
    9426218237035979724283512519055000404618959347117897822466417165040293088324179836651645562643313183923128443900885477085978588624048070989119488 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap67 : WheelWeightedCover.commonBound
    case_1_3_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 67 6 256
    3531938396137208124576424997107101093797643516924135252092798567648784434275243902008067807219077481924472661159820129009215658572841362930754480744860945154048 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap71 : WheelWeightedCover.commonBound
    case_1_3_6_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 71 6 256
    3531938396137208124576424997107101093797643516924135252092798567648784434275243902008067807165157583781911166039406413610552574749839074671685670547145388917508 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_cap73 : WheelWeightedCover.commonBound
    case_1_3_6_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_3_6_weights 73 6 256
    745855741942334392464599052157998133874690081734435752384363327665395287260452810719919672194213065614562643051663689552384468341044215545311717353583739368968185550553351168 (by decide) case_1_3_6_small (by decide) (by decide)
private theorem case_1_3_6_checked : WheelWeightedCover.valid
    case_1_3_6_weights case_1_3_6_fixed case_1_3_6_bounds := by
  have caps : case_1_3_6_bounds.all (WheelWeightedCover.commonBound case_1_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 3) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_3_6_weights case_1_3_6_fixed case_1_3_6_bounds a case_1_3_6_checked
  intro z membership
  simp only [case_1_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_3_6

end WheelWeighted73
