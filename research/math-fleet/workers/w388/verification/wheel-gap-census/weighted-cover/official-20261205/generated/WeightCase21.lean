prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_2_1_0_weights : WheelWeightedCover.Points := [(3,22),(4,6),(9,26),(10,18),(12,19),(13,18),(15,26),(18,20),(19,27),(22,15),(24,29),(25,36),(27,35),(30,30),(33,42),(34,18),(37,33),(39,42),(40,27),(43,40),(45,42),(48,42),(52,36),(54,33),(55,42),(57,42),(58,36),(60,34),(64,29),(67,33),(69,24),(72,24),(73,32),(75,36),(78,15),(79,23),(82,16),(85,22),(87,33),(88,16),(90,15),(93,24),(94,4)]
private def case_2_1_0_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,0)]
private def case_2_1_0_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_2_1_0_small : WheelWeightedCover.mass case_2_1_0_weights < 2048 := by decide
private theorem case_2_1_0_cap11 : WheelWeightedCover.commonBound
    case_2_1_0_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 11 127 2048
    161018916319609481862953744445208691 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap13 : WheelWeightedCover.commonBound
    case_2_1_0_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 13 116 2048
    539172184412988624913705131902235331176559 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap17 : WheelWeightedCover.commonBound
    case_2_1_0_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 17 104 2048
    7184790142515654474784414168929027702106080794051248168 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap19 : WheelWeightedCover.commonBound
    case_2_1_0_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 19 94 2048
    37374262280296245211526409206344206545048157501144395638009925 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap23 : WheelWeightedCover.commonBound
    case_2_1_0_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 23 83 2048
    403006840117072564067238779080324883504848584077623859853294433471696054296 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap29 : WheelWeightedCover.commonBound
    case_2_1_0_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 29 69 2048
    21916729924963974160582967327786824129742492229788916730196457394046706418932943075582666698821 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap31 : WheelWeightedCover.commonBound
    case_2_1_0_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 31 71 2048
    65653841363405071994884091427763032555853243324750673405639640077553439768566382563802345232998080536 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap37 : WheelWeightedCover.commonBound
    case_2_1_0_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 37 64 2048
    5166391745873964769127672448386938563018689237550782180634317296726694929631571474038748415334654161371766465946674339873 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap41 : WheelWeightedCover.commonBound
    case_2_1_0_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 41 61 2048
    76717013351684346550654740525906483505555366847629468097816180081675261916460976814523438845836201844096013928364350701068960133021712 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap43 : WheelWeightedCover.commonBound
    case_2_1_0_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 43 62 2048
    261987641234082047577652188449825369308183366523971778423080711916361134386139952611205409045469311015168297317585393580469167045608044824616 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap47 : WheelWeightedCover.commonBound
    case_2_1_0_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 47 60 2048
    5032224300242714021964322374537276263420111136312754204453384522675214847714650236978415510406352345121526170633929689528427049891601304769846899239899140 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap53 : WheelWeightedCover.commonBound
    case_2_1_0_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 53 51 2048
    556493403314522106788355830778182330409323234237091143463443924892175319623474152219422466227644589631176430974215666498099439580443230583780916600319171239012599676067186688 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap59 : WheelWeightedCover.commonBound
    case_2_1_0_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 59 42 2048
    41085356983360990530713869065869559536354620466131017323808896889283044575945875668614579174948437090038077550189289069542704527739243525620071703431004159798136274773562484324011260883568234496 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap61 : WheelWeightedCover.commonBound
    case_2_1_0_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 61 51 2048
    162658276009526556462774626072907880863461763511987109375095574512954401445898783319475546245218679561092527258120311600447829936968757413257437597990274265832383082546042053630407300759123169460092928 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap67 : WheelWeightedCover.commonBound
    case_2_1_0_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 67 42 2048
    2440703058318607965635828832212842475441430576390816132570714326133266815168358455862187171616120516915489942690311871816035732778014471499457375520168302306983637616289390367189426478251881807224348919444004667425 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap71 : WheelWeightedCover.commonBound
    case_2_1_0_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 71 42 2048
    72774309433865656942832886066359271858191553857425476410700569198666782905925721571431667787024144083819298402693703701532438596865365663574308967653561496087757246504575769030500382624635401543831277805210935708134243567111553024 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_cap73 : WheelWeightedCover.commonBound
    case_2_1_0_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_0_weights 73 42 2048
    625126353155260647628851762322950804548680364575307943894574646263579060244069789611059990403139882544173823201953664694495778856606129073149430293480324284474982461101548018403939048383549946479951040798479063280405265122116352457645752352 (by decide) case_2_1_0_small (by decide) (by decide)
private theorem case_2_1_0_checked : WheelWeightedCover.valid
    case_2_1_0_weights case_2_1_0_fixed case_2_1_0_bounds := by
  have caps : case_2_1_0_bounds.all (WheelWeightedCover.commonBound case_2_1_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_0_weights case_2_1_0_fixed case_2_1_0_bounds a case_2_1_0_checked
  intro z membership
  simp only [case_2_1_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_0

private def case_2_1_1_weights : WheelWeightedCover.Points := [(3,2),(4,4),(7,4),(9,3),(10,4),(12,3),(13,4),(18,4),(19,4),(24,5),(25,4),(27,4),(28,6),(30,5),(33,5),(34,6),(37,6),(39,6),(40,6),(42,6),(45,6),(48,6),(49,6),(52,6),(54,5),(55,5),(58,4),(60,4),(63,4),(67,4),(69,4),(70,4),(72,4),(73,4),(75,2),(79,3),(82,3),(84,2),(87,2),(88,2),(90,2),(93,2),(94,2)]
private def case_2_1_1_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,1)]
private def case_2_1_1_bounds : List (Nat × Nat) := [(11,20),(13,17),(17,15),(19,14),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_1_1_small : WheelWeightedCover.mass case_2_1_1_weights < 256 := by decide
private theorem case_2_1_1_cap11 : WheelWeightedCover.commonBound
    case_2_1_1_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 11 20 256
    13350481981449294696026892 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap13 : WheelWeightedCover.commonBound
    case_2_1_1_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 13 17 256
    717712714942400808966429936912 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap17 : WheelWeightedCover.commonBound
    case_2_1_1_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 17 15 256
    3751128317877694966525703411044411117062 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap19 : WheelWeightedCover.commonBound
    case_2_1_1_weights (19,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 19 14 256
    312823294682196127534873625291037327336278532 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap23 : WheelWeightedCover.commonBound
    case_2_1_1_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 23 12 256
    576930762982215477108039646319604241245601268383877892 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap29 : WheelWeightedCover.commonBound
    case_2_1_1_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 29 10 256
    162183823315359712542556031728748984062198806542408623229136787474182 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap31 : WheelWeightedCover.commonBound
    case_2_1_1_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 31 10 256
    8862058832183211257379042762125944610522022781695290655869050276234462722 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap37 : WheelWeightedCover.commonBound
    case_2_1_1_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 37 9 256
    1997109419758368886941851139297189417629847649034742145989771194852522664290436103143942 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap41 : WheelWeightedCover.commonBound
    case_2_1_1_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 41 10 256
    12866082953295272862272429542569964238459774251890917891604228945281482949712554701032197189666307 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap43 : WheelWeightedCover.commonBound
    case_2_1_1_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 43 9 256
    841010794695343222482730969935093580728626601400886694579665038139320189902870908704627175572480983552 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap47 : WheelWeightedCover.commonBound
    case_2_1_1_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 47 9 256
    1216545130389692403375055817435099664145704358778620314989603333798349416371793725397556066866990449032134264322 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap53 : WheelWeightedCover.commonBound
    case_2_1_1_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 53 8 256
    1015382028819715416921685196130657157504894193780083870180007140194514160908346832157974116801676712582629606289610080677856512 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap59 : WheelWeightedCover.commonBound
    case_2_1_1_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 59 8 256
    190536424793270815879179138243458888834246229279123659943042550382226968356166660514371972808098199691938088196245228524960704167353629279232 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap61 : WheelWeightedCover.commonBound
    case_2_1_1_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 61 7 256
    12487184737688762196342268098310908681883226816889163727096566980596500239517998091125355143664424941441338753839100569384867049213870782051254272 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap67 : WheelWeightedCover.commonBound
    case_2_1_1_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 67 6 256
    209497011392537817369606336939234444052773772829982963416094374654719543506882277148743359892916395852375371381757718972996234235914383718185876528037892 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap71 : WheelWeightedCover.commonBound
    case_2_1_1_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 71 6 256
    15154818761956761110731280568926536171890970488908636308355302874557912465567863523175470201481950357930028819047873459589516931394196729576248842987612830874867633226752 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_cap73 : WheelWeightedCover.commonBound
    case_2_1_1_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_1_weights 73 6 256
    989336760711180093003120815359157686676697287375336268292560579674463458338593036544788779715173661908748615732883605181634381604265325326394206445865902447534777804947324932 (by decide) case_2_1_1_small (by decide) (by decide)
private theorem case_2_1_1_checked : WheelWeightedCover.valid
    case_2_1_1_weights case_2_1_1_fixed case_2_1_1_bounds := by
  have caps : case_2_1_1_bounds.all (WheelWeightedCover.commonBound case_2_1_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_1_weights case_2_1_1_fixed case_2_1_1_bounds a case_2_1_1_checked
  intro z membership
  simp only [case_2_1_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_1

private def case_2_1_2_weights : WheelWeightedCover.Points := [(3,3),(4,2),(7,2),(10,2),(12,2),(13,3),(15,3),(18,3),(19,3),(22,3),(24,4),(25,3),(27,4),(28,3),(33,5),(34,4),(39,3),(40,4),(42,5),(43,5),(45,5),(48,5),(49,5),(52,4),(54,5),(55,4),(57,5),(60,4),(63,4),(64,3),(67,2),(69,4),(70,2),(73,4),(75,4),(78,3),(82,2),(84,2),(85,2),(87,3),(88,2),(90,1),(94,1)]
private def case_2_1_2_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,2)]
private def case_2_1_2_bounds : List (Nat × Nat) := [(11,16),(13,13),(17,11),(19,10),(23,10),(29,8),(31,9),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_2_1_2_small : WheelWeightedCover.mass case_2_1_2_weights < 256 := by decide
private theorem case_2_1_2_cap11 : WheelWeightedCover.commonBound
    case_2_1_2_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 11 16 256
    18190796582537611375874062 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap13 : WheelWeightedCover.commonBound
    case_2_1_2_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 13 13 256
    715545110910648373668855220237 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap17 : WheelWeightedCover.commonBound
    case_2_1_2_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 17 11 256
    3073211594505048646725519400921467456262 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap19 : WheelWeightedCover.commonBound
    case_2_1_2_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 19 10 256
    178757482629895302004905305412728922334233352 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap23 : WheelWeightedCover.commonBound
    case_2_1_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 23 10 256
    767377568489914238526415238878517509075092744331396612 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap29 : WheelWeightedCover.commonBound
    case_2_1_2_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 29 8 256
    216313928237317774840096231753049551612491935023879381495991561880067 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap31 : WheelWeightedCover.commonBound
    case_2_1_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 31 9 256
    27715249312322524449117043537984214475262875950397933687043837032662272 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap37 : WheelWeightedCover.commonBound
    case_2_1_2_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 37 7 256
    1989323507803183399633897323075435767764986679789952933284589006964029035545614006551552 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap41 : WheelWeightedCover.commonBound
    case_2_1_2_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 41 8 256
    8568979623705144914404219309371045028078088429072720026382068239540871973155385829649620798997762 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap43 : WheelWeightedCover.commonBound
    case_2_1_2_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 43 7 256
    980990535731821332910181430894707972452323468633141825478565916773385589299058054716562134687822578437 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap47 : WheelWeightedCover.commonBound
    case_2_1_2_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 47 7 256
    11742928630393249507396246484119943362352041992100401017262389575238638903101025330936583228640592830163911937 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap53 : WheelWeightedCover.commonBound
    case_2_1_2_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 53 7 256
    676921362672792539436559857128278028381726020127454648108801748367337779569864791056446448582176562320280486093325469669917952 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap59 : WheelWeightedCover.commonBound
    case_2_1_2_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 59 6 256
    930364979407514742539769291388864296761765751401828020346409505013119141313660289381161081585452804253761655849131016090186156134889423872 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap61 : WheelWeightedCover.commonBound
    case_2_1_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 61 6 256
    12486995131628948333041131458941956611858689332425636005264646242271742065194054822287618907587763955897874401927111434104129611806612595795034112 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap67 : WheelWeightedCover.commonBound
    case_2_1_2_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 67 5 256
    40432920801220139510031867468255636187121919164582625612123250983988090895432639392260552203775529655494371145768204655062834431465118940817754584374312962 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap71 : WheelWeightedCover.commonBound
    case_2_1_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 71 6 256
    7606893462422339175352322953497840283720073477507786690556618716633755586756417085225781644979679324266956371651461374659969768307373781074858913411510833096442215923712 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_cap73 : WheelWeightedCover.commonBound
    case_2_1_2_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_2_weights 73 5 256
    7606893462422339175352322953497840283720073477507786690556618716633755586756417085225781644979679324266956371651436855105454624163449901318402595952792705765180518432772 (by decide) case_2_1_2_small (by decide) (by decide)
private theorem case_2_1_2_checked : WheelWeightedCover.valid
    case_2_1_2_weights case_2_1_2_fixed case_2_1_2_bounds := by
  have caps : case_2_1_2_bounds.all (WheelWeightedCover.commonBound case_2_1_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_2_weights case_2_1_2_fixed case_2_1_2_bounds a case_2_1_2_checked
  intro z membership
  simp only [case_2_1_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_2

private def case_2_1_3_weights : WheelWeightedCover.Points := [(4,1),(7,3),(9,3),(12,3),(13,3),(15,1),(18,3),(19,3),(22,4),(25,4),(27,4),(28,4),(30,4),(33,5),(34,5),(37,4),(39,6),(40,6),(42,5),(43,5),(48,6),(49,6),(54,5),(55,5),(57,6),(58,6),(60,4),(63,5),(64,5),(67,4),(69,4),(70,4),(72,4),(75,4),(78,3),(79,3),(82,1),(84,3),(85,3),(88,3),(90,3),(93,1)]
private def case_2_1_3_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,3)]
private def case_2_1_3_bounds : List (Nat × Nat) := [(11,17),(13,15),(17,13),(19,12),(23,11),(29,10),(31,10),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_1_3_small : WheelWeightedCover.mass case_2_1_3_weights < 256 := by decide
private theorem case_2_1_3_cap11 : WheelWeightedCover.commonBound
    case_2_1_3_weights (11,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 11 17 256
    12169816212338402743226129 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap13 : WheelWeightedCover.commonBound
    case_2_1_3_weights (13,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 13 15 256
    1191223580395881389638261083404 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap17 : WheelWeightedCover.commonBound
    case_2_1_3_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 17 13 256
    4092729589124681174801673534010003228424 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap19 : WheelWeightedCover.commonBound
    case_2_1_3_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 19 12 256
    245832585645223125702364725452757688012835849 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap23 : WheelWeightedCover.commonBound
    case_2_1_3_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 23 11 256
    385750266637021590829162385401998792782458673944986884 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap29 : WheelWeightedCover.commonBound
    case_2_1_3_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 29 10 256
    270339958191020824991462484489791421984417664400187019680465228662534 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap31 : WheelWeightedCover.commonBound
    case_2_1_3_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 31 10 256
    7095185020959130902021682672854037455620563894647270767383390319509374209 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap37 : WheelWeightedCover.commonBound
    case_2_1_3_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 37 9 256
    7808885568860294665681168646298656406534546965623474888500743875577151441931610752004 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap41 : WheelWeightedCover.commonBound
    case_2_1_3_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 41 9 256
    12866083080610028971265000067251753589749805613928021819885834160498563677908410506819368628258049 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap43 : WheelWeightedCover.commonBound
    case_2_1_3_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 43 8 256
    1121525683461111159974770908983312529638205645513858283956610448942023428633381457173805543682941845509 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap47 : WheelWeightedCover.commonBound
    case_2_1_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 47 8 256
    601227188579001841155877670814448583825715947346411335484941449609402143149263451055383070198885748512131515904 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap53 : WheelWeightedCover.commonBound
    case_2_1_3_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 53 8 256
    60757893554840466824848887961660922754667266149221079980039880641059147574182895625216623048326441439258665600139199744 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap59 : WheelWeightedCover.commonBound
    case_2_1_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 59 7 256
    286921054344661639039175807938009312907443716829300989415714619164513919830323928407349341020822928694147617101413007931798674888975901000704 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap61 : WheelWeightedCover.commonBound
    case_2_1_3_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 61 7 256
    12487281122318313587165428094980603232307300014376713904426043545532215544092830502224686792971457897758933141495370305503167621595752171259101184 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap67 : WheelWeightedCover.commonBound
    case_2_1_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 67 6 256
    67300910910831957969789493753940866664554763698952712086153184432482554399612208600382920729683963304000658713507565015965208511527281086017782667370823684 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap71 : WheelWeightedCover.commonBound
    case_2_1_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 71 6 256
    15154818761956828202145180008346688591778387490540856810345228997287035202657921351010326306808273592107609646054184396609616791421709850280037750208599885982819963372544 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_cap73 : WheelWeightedCover.commonBound
    case_2_1_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_3_weights 73 6 256
    989336760711180093070212229258597106829117174792337900513062569600586187461330126602616614571278988231982793313710611541706290227088973518476514087800082440526503073630388224 (by decide) case_2_1_3_small (by decide) (by decide)
private theorem case_2_1_3_checked : WheelWeightedCover.valid
    case_2_1_3_weights case_2_1_3_fixed case_2_1_3_bounds := by
  have caps : case_2_1_3_bounds.all (WheelWeightedCover.commonBound case_2_1_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_3 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_3_weights case_2_1_3_fixed case_2_1_3_bounds a case_2_1_3_checked
  intro z membership
  simp only [case_2_1_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_3

private def case_2_1_4_weights : WheelWeightedCover.Points := [(3,1),(7,1),(9,2),(10,3),(12,2),(13,2),(15,2),(19,3),(22,4),(24,4),(27,2),(28,4),(30,2),(33,3),(34,4),(37,4),(40,5),(42,4),(43,5),(45,4),(48,5),(49,5),(52,5),(54,5),(55,5),(57,4),(58,3),(63,4),(64,5),(69,3),(70,4),(72,3),(73,4),(75,3),(78,3),(79,3),(82,3),(84,3),(85,2),(87,2),(90,2),(93,2),(94,3)]
private def case_2_1_4_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,4)]
private def case_2_1_4_bounds : List (Nat × Nat) := [(11,16),(13,13),(17,11),(19,10),(23,10),(29,8),(31,9),(37,7),(41,8),(43,7),(47,7),(53,7),(59,6),(61,6),(67,5),(71,6),(73,5)]
private theorem case_2_1_4_small : WheelWeightedCover.mass case_2_1_4_weights < 256 := by decide
private theorem case_2_1_4_cap11 : WheelWeightedCover.commonBound
    case_2_1_4_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 11 16 256
    18200296512461522949049612 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap13 : WheelWeightedCover.commonBound
    case_2_1_4_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 13 13 256
    716780642469241356355764029962 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap17 : WheelWeightedCover.commonBound
    case_2_1_4_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 17 11 256
    2051040518891462932311954562836662388742 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap19 : WheelWeightedCover.commonBound
    case_2_1_4_weights (19,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 19 10 256
    223620312543227865631154700995430542417068807 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap23 : WheelWeightedCover.commonBound
    case_2_1_4_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 23 10 256
    767003406899269815949606511387529856240906958931495427 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap29 : WheelWeightedCover.commonBound
    case_2_1_4_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 29 8 256
    216104121591746906860195676140454346370317864089187007739591990968837 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap31 : WheelWeightedCover.commonBound
    case_2_1_4_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 31 9 256
    3533856417447005005428481495947673217026765784460006464221405514113222402 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap37 : WheelWeightedCover.commonBound
    case_2_1_4_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 37 7 256
    1995151514364068497636299455218573863684184200633947300678003018305233902011335793705732 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap41 : WheelWeightedCover.commonBound
    case_2_1_4_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 41 8 256
    10680033848534707322890287347208973717676171329169014401932029596933696315236615438884585553265667 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap43 : WheelWeightedCover.commonBound
    case_2_1_4_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 43 7 256
    841555421327052276473140239769827961202269715865665193909419411116777458389026264810699142771115295237 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap47 : WheelWeightedCover.commonBound
    case_2_1_4_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 47 7 256
    1211848224122660207024822429727570712688486937363412964648594955272154566392890886665169800954994971260794242307 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap53 : WheelWeightedCover.commonBound
    case_2_1_4_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 53 7 256
    846151690683096178419707454326796093613315206224146185766880646117411666922218849182527410786153512981286397527070812376728832 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap59 : WheelWeightedCover.commonBound
    case_2_1_4_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 59 6 256
    143646605011512454925723024129749438336281767144718309912022412034085056155610572732131190290301354024015594280668964856423467665658889633792 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap61 : WheelWeightedCover.commonBound
    case_2_1_4_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 61 6 256
    143646605011512454925723024129749438336281767144718309906179317415691456220362367526991750290236584471390408983614981044216240484557791690752 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap67 : WheelWeightedCover.commonBound
    case_2_1_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 67 5 256
    67248536648618482224155980644081122706162823943347059316911882584476878892565889838251584491878033637173588230791330982962027959980063018399251562563305472 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap71 : WheelWeightedCover.commonBound
    case_2_1_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 71 6 256
    15140075821452110095224447660181255995713761633340223037598802215622816969604212879583783764161149010432175201049324696319302317124241976576644025641225062652363428594432 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_cap73 : WheelWeightedCover.commonBound
    case_2_1_4_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_4_weights 73 5 256
    742006344495135054291602787506601751361389761065268859965226767080907298136565205723828786967493296117803446453249467269000191845909413360990171206421489555600911265180090372 (by decide) case_2_1_4_small (by decide) (by decide)
private theorem case_2_1_4_checked : WheelWeightedCover.valid
    case_2_1_4_weights case_2_1_4_fixed case_2_1_4_bounds := by
  have caps : case_2_1_4_bounds.all (WheelWeightedCover.commonBound case_2_1_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_4_weights case_2_1_4_fixed case_2_1_4_bounds a case_2_1_4_checked
  intro z membership
  simp only [case_2_1_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_4

private def case_2_1_5_weights : WheelWeightedCover.Points := [(3,2),(4,2),(7,2),(9,2),(10,2),(13,2),(15,3),(18,3),(22,2),(24,4),(25,4),(27,4),(28,4),(30,4),(34,4),(37,4),(39,4),(42,5),(43,5),(45,6),(48,6),(49,6),(52,6),(55,6),(57,6),(58,6),(60,6),(63,6),(64,5),(67,5),(69,6),(70,4),(72,4),(73,5),(78,4),(79,4),(84,4),(85,3),(87,4),(88,3),(90,4),(93,4),(94,2)]
private def case_2_1_5_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,5)]
private def case_2_1_5_bounds : List (Nat × Nat) := [(11,20),(13,17),(17,15),(19,14),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_1_5_small : WheelWeightedCover.mass case_2_1_5_weights < 256 := by decide
private theorem case_2_1_5_cap11 : WheelWeightedCover.commonBound
    case_2_1_5_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 11 20 256
    13355203914461795490992907 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap13 : WheelWeightedCover.commonBound
    case_2_1_5_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 13 17 256
    1034312267397435938192703358992 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap17 : WheelWeightedCover.commonBound
    case_2_1_5_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 17 15 256
    3074535731617881188718103892166917492487 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap19 : WheelWeightedCover.commonBound
    case_2_1_5_weights (19,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 19 14 256
    201579545731481149511661259916355346861656582 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap23 : WheelWeightedCover.commonBound
    case_2_1_5_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 23 12 256
    769622423653601658039108483836702215478446628644064262 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap29 : WheelWeightedCover.commonBound
    case_2_1_5_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 29 10 256
    270340772927587497891261537125706147254416287449004022981983232984842 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap31 : WheelWeightedCover.commonBound
    case_2_1_5_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 31 10 256
    7109015473605838195228878893410856909923192466498817057451398824093616132 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap37 : WheelWeightedCover.commonBound
    case_2_1_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 37 9 256
    2494417331085144970245376568694236655273786122635317899767745142798955949408183212310532 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap41 : WheelWeightedCover.commonBound
    case_2_1_5_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 41 10 256
    33506186256768149172204348768716095817132128038953515974449658886393687112626467706367491245312 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap43 : WheelWeightedCover.commonBound
    case_2_1_5_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 43 9 256
    1122059655188993809555372710961562291940639224381976513837837197039314117222307321389371201585125327877 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap47 : WheelWeightedCover.commonBound
    case_2_1_5_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 47 9 256
    2418999183481860345725859774494312488519667437678298179948118185393167156808292389469990005623765359647699371522 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap53 : WheelWeightedCover.commonBound
    case_2_1_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 53 8 256
    1015382028819715416921864235717424360186575799403814642873840912291633918478580363303269281353476018207437546728420137528328192 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap59 : WheelWeightedCover.commonBound
    case_2_1_5_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 59 8 256
    286921057128423027318441988776599235184509523582558712166515992076701210828382793967087194536655416298000159361450523169120595874964817577472 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap61 : WheelWeightedCover.commonBound
    case_2_1_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 61 7 256
    18730778222953081811316901820747774433726773365513409463867104358112068150446118578150371182826031118676505637681321052739725402385792836993155072 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap67 : WheelWeightedCover.commonBound
    case_2_1_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 67 6 256
    67353285166801793340344473013241581976757401173108874473921612653813153352874903073650221750310139737087188968665185765685320956921617620474699604533051397 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap71 : WheelWeightedCover.commonBound
    case_2_1_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 71 6 256
    15184303068346436273493642263872955381767028181775528368925223920207870540446710378090595950495231623724378992694860559341996179544631962425456831995184161215953815012352 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_cap73 : WheelWeightedCover.commonBound
    case_2_1_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_5_weights 73 6 256
    989336790195486482678283577720852633095907163433029135184621149595509108296667915391643694840922675190014410083057252168542575052490619207535612926073290893033172007305347077 (by decide) case_2_1_5_small (by decide) (by decide)
private theorem case_2_1_5_checked : WheelWeightedCover.valid
    case_2_1_5_weights case_2_1_5_fixed case_2_1_5_bounds := by
  have caps : case_2_1_5_bounds.all (WheelWeightedCover.commonBound case_2_1_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_5_weights case_2_1_5_fixed case_2_1_5_bounds a case_2_1_5_checked
  intro z membership
  simp only [case_2_1_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_5

private def case_2_1_6_weights : WheelWeightedCover.Points := [(3,4),(4,24),(7,15),(9,16),(10,33),(12,22),(15,16),(18,23),(19,15),(22,36),(24,32),(25,24),(28,24),(30,33),(33,29),(37,34),(39,36),(40,42),(42,42),(43,33),(45,36),(49,42),(52,42),(54,40),(57,27),(58,42),(60,33),(63,18),(64,42),(67,30),(70,35),(72,36),(73,29),(75,15),(78,27),(79,20),(82,26),(84,18),(85,19),(87,18),(88,26),(93,6),(94,22)]
private def case_2_1_6_fixed : List (Nat × Nat) := [(3,2),(5,1),(7,6)]
private def case_2_1_6_bounds : List (Nat × Nat) := [(11,127),(13,116),(17,104),(19,94),(23,83),(29,69),(31,71),(37,64),(41,61),(43,62),(47,60),(53,51),(59,42),(61,51),(67,42),(71,42),(73,42)]
private theorem case_2_1_6_small : WheelWeightedCover.mass case_2_1_6_weights < 2048 := by decide
private theorem case_2_1_6_cap11 : WheelWeightedCover.commonBound
    case_2_1_6_weights (11,127) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 11 127 2048
    161034131847889435092439634679142491 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap13 : WheelWeightedCover.commonBound
    case_2_1_6_weights (13,116) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 13 116 2048
    479341033548969093980327903269883708829801 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap17 : WheelWeightedCover.commonBound
    case_2_1_6_weights (17,104) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 17 104 2048
    7377847932027512390759199114475969438111839373028886547 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap19 : WheelWeightedCover.commonBound
    case_2_1_6_weights (19,94) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 19 94 2048
    37764227607982236930447191627526019467520862261855981884567594 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap23 : WheelWeightedCover.commonBound
    case_2_1_6_weights (23,83) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 23 83 2048
    508955536524588341243079501766096147662121909182627868937345160339542657024 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap29 : WheelWeightedCover.commonBound
    case_2_1_6_weights (29,69) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 29 69 2048
    26600381909308466264371021585290204952098875640387549063251850571258964123173354213688654026812 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap31 : WheelWeightedCover.commonBound
    case_2_1_6_weights (31,71) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 31 71 2048
    72214530230182158079075431202025082482041385115264151578229255722456691830358090668422775608000462854 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap37 : WheelWeightedCover.commonBound
    case_2_1_6_weights (37,64) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 37 64 2048
    4683164849681116023772637011009658896095518814942598086870763231240473227914742389356848934923549445126929444956335536162 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap41 : WheelWeightedCover.commonBound
    case_2_1_6_weights (41,61) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 41 61 2048
    119296899817830628021192460443428118906552846887374308236376276917617741411632642630043493502676454307341006881063865063782505940865050 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap43 : WheelWeightedCover.commonBound
    case_2_1_6_weights (43,62) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 43 62 2048
    726524849299642164879538650889079410439743835128981986196011199092766391289304385074459160573270272185274612263981060257389852072169632206881 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap47 : WheelWeightedCover.commonBound
    case_2_1_6_weights (47,60) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 47 60 2048
    1260664558671327745247700916948379744316609604640577333367854009982061431634996451824580662221196315559197348440491175797002455632260185201490941754474518 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap53 : WheelWeightedCover.commonBound
    case_2_1_6_weights (53,51) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 53 51 2048
    649242303942481153657148499473030130015214012937530341528678782967778979882872397896185632146361031292815610407049015755665513393474863689241323839162923049987232482413592576 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap59 : WheelWeightedCover.commonBound
    case_2_1_6_weights (59,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 59 42 2048
    47920663825938450771798534192763007276221865197993663165963267392273545303833339712564581158416461820575325679095694868444434523220996740749589164600397731660859694120384679175843077003371677696 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap61 : WheelWeightedCover.commonBound
    case_2_1_6_weights (61,51) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 61 51 2048
    157874217111769588066652981999954219080618261404015175259974409293676154078668505106288986891525775952682099044051072630328608996731522424172038645699151991165118746406378466903309161961565912463048704 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap67 : WheelWeightedCover.commonBound
    case_2_1_6_weights (67,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 67 42 2048
    3535551032451820111107512735085793134325421318251025460668240727789442022556130015605072315240309764086964476788764866054233155647719176389874864402489765069764361992901683803067234610352013472493647119430402965534 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap71 : WheelWeightedCover.commonBound
    case_2_1_6_weights (71,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 71 42 2048
    217352532943787678127271789793771333755203097121961716736812822031466685665786493431286423737843748641916720989575155619977806776684825800786373814036336689465131665663222530548686399637230505069971359754216210023851927918077590708224 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_cap73 : WheelWeightedCover.commonBound
    case_2_1_6_weights (73,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_1_6_weights 73 42 2048
    937689746976262451080157285341966671494815394278771707017440491592139768034790175844194834533986059979473160593922539012858732710417312399251897731232837011568820681280250157651976985193824274324228286768975505900741979575382563731219152925 (by decide) case_2_1_6_small (by decide) (by decide)
private theorem case_2_1_6_checked : WheelWeightedCover.valid
    case_2_1_6_weights case_2_1_6_fixed case_2_1_6_bounds := by
  have caps : case_2_1_6_bounds.all (WheelWeightedCover.commonBound case_2_1_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_1_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_1_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 1) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_1_6_weights case_2_1_6_fixed case_2_1_6_bounds a case_2_1_6_checked
  intro z membership
  simp only [case_2_1_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_1_6

end WheelWeighted73
