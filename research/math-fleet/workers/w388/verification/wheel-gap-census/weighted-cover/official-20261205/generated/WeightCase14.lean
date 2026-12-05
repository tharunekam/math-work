prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_1_4_0_weights : WheelWeightedCover.Points := [(2,3),(3,2),(5,2),(6,4),(8,3),(12,4),(15,2),(17,3),(18,5),(20,4),(23,3),(26,4),(27,3),(30,6),(32,5),(33,4),(36,6),(38,5),(41,6),(45,5),(47,5),(48,6),(50,6),(51,5),(53,5),(57,6),(60,5),(62,6),(65,4),(66,5),(68,6),(71,1),(72,4),(75,3),(78,4),(80,5),(81,3),(83,2),(86,4),(90,3),(92,4),(93,2),(95,2)]
private def case_1_4_0_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,0)]
private def case_1_4_0_bounds : List (Nat × Nat) := [(11,19),(13,18),(17,14),(19,13),(23,12),(29,10),(31,10),(37,10),(41,9),(43,8),(47,9),(53,8),(59,8),(61,7),(67,6),(71,6),(73,6)]
private theorem case_1_4_0_small : WheelWeightedCover.mass case_1_4_0_weights < 256 := by decide
private theorem case_1_4_0_cap11 : WheelWeightedCover.commonBound
    case_1_4_0_weights (11,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 11 19 256
    10956168243823272896106505 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap13 : WheelWeightedCover.commonBound
    case_1_4_0_weights (13,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 13 18 256
    1348757462114837349091884798220 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap17 : WheelWeightedCover.commonBound
    case_1_4_0_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 17 14 256
    3421485068789161976917333458775733831950 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap19 : WheelWeightedCover.commonBound
    case_1_4_0_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 19 13 256
    179365572526211980205224129870209633596408845 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap23 : WheelWeightedCover.commonBound
    case_1_4_0_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 23 12 256
    1054726294199387819204790944095761457725085933902628615 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap29 : WheelWeightedCover.commonBound
    case_1_4_0_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 29 10 256
    269917052296479067545949186851840723184981118605911273298531489154560 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap31 : WheelWeightedCover.commonBound
    case_1_4_0_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 31 10 256
    17703060579408459148110501845691409030048535064050960828556113746663638280 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap37 : WheelWeightedCover.commonBound
    case_1_4_0_weights (37,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 37 10 256
    2991717801730767363959297087789862579150709606858353446352359042025186231375960844994560 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap41 : WheelWeightedCover.commonBound
    case_1_4_0_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 41 9 256
    6449843079679123668001947996691719656756808128648399884991372561560925176836583399860720059482630 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap43 : WheelWeightedCover.commonBound
    case_1_4_0_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 43 8 256
    3285148322626530130355814397899551482897085092036463218782660954128523570290310456082594680241913860 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap47 : WheelWeightedCover.commonBound
    case_1_4_0_weights (47,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 47 9 256
    1223590793136195645889960308550936031340231230462470636379635083506799512030247106346846544135248823529645475845 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap53 : WheelWeightedCover.commonBound
    case_1_4_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 53 8 256
    3320773580401383800900914123425449937737180985521230797786071691296395849975332552765440133844566590661548609035694980136965 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap59 : WheelWeightedCover.commonBound
    case_1_4_0_weights (59,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 59 8 256
    1116424280734670324510530431204339473537522571675154170299112230076798673280262632592459276489231713598579852239773576084883834010129859840 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap61 : WheelWeightedCover.commonBound
    case_1_4_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 61 7 256
    15608743868004241891578310659496262733082464250847427429448960450647930134746206865708988507751291941560060787187758347044758396091125042319132160 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap67 : WheelWeightedCover.commonBound
    case_1_4_0_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 67 6 256
    4407200099031388523723301518507092160107986641035975922561645684280782435737780829710457029564095478924325662844976330404393100048132393876104849683170224965120 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap71 : WheelWeightedCover.commonBound
    case_1_4_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 71 6 256
    345520986621016513588373080691801913853352846672228233398060589622273406978006006221332035149808328003870348411036764731957706723426506706727915026891994092831704065 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_cap73 : WheelWeightedCover.commonBound
    case_1_4_0_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_0_weights 73 6 256
    990287740618693437449200435639694837668402042090626815078144766582512369833973265765405658907949695752689629611942768758531601716524344558214180266086263576583163862743121920 (by decide) case_1_4_0_small (by decide) (by decide)
private theorem case_1_4_0_checked : WheelWeightedCover.valid
    case_1_4_0_weights case_1_4_0_fixed case_1_4_0_bounds := by
  have caps : case_1_4_0_bounds.all (WheelWeightedCover.commonBound case_1_4_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_0 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_0_weights case_1_4_0_fixed case_1_4_0_bounds a case_1_4_0_checked
  intro z membership
  simp only [case_1_4_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_0

private def case_1_4_1_weights : WheelWeightedCover.Points := [(2,3),(3,5),(5,5),(6,3),(11,6),(12,3),(17,9),(18,6),(20,4),(21,7),(23,9),(26,6),(27,9),(30,5),(32,9),(33,10),(35,11),(38,8),(41,11),(42,8),(45,11),(47,11),(48,11),(51,10),(53,11),(56,10),(60,8),(62,8),(63,11),(65,11),(66,9),(68,7),(72,6),(75,8),(77,8),(80,7),(81,10),(83,8),(86,4),(87,7),(90,2),(93,5),(95,6)]
private def case_1_4_1_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,1)]
private def case_1_4_1_bounds : List (Nat × Nat) := [(11,35),(13,31),(17,26),(19,25),(23,24),(29,19),(31,20),(37,17),(41,16),(43,18),(47,17),(53,16),(59,14),(61,14),(67,11),(71,11),(73,11)]
private theorem case_1_4_1_small : WheelWeightedCover.mass case_1_4_1_weights < 512 := by decide
private theorem case_1_4_1_cap11 : WheelWeightedCover.commonBound
    case_1_4_1_weights (11,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 11 35 512
    42174713924141759647652266529 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap13 : WheelWeightedCover.commonBound
    case_1_4_1_weights (13,31) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 13 31 512
    10070881212273704029274484083538449 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap17 : WheelWeightedCover.commonBound
    case_1_4_1_weights (17,26) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 17 26 512
    224141787582258919965973634616561519090215450 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap19 : WheelWeightedCover.commonBound
    case_1_4_1_weights (19,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 19 25 512
    140464254975025366917721640954567208738065838774286 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap23 : WheelWeightedCover.commonBound
    case_1_4_1_weights (23,24) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 23 24 512
    7238302918070327591669935783970614105619515376014343859085321 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap29 : WheelWeightedCover.commonBound
    case_1_4_1_weights (29,19) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 29 19 512
    29216749137609183038593648609988707405618516655620271747909517480910463437319 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap31 : WheelWeightedCover.commonBound
    case_1_4_1_weights (31,20) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 31 20 512
    9515345326556397977309915764983451489162570521551469134666159517286945281738024973 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap37 : WheelWeightedCover.commonBound
    case_1_4_1_weights (37,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 37 17 512
    1134745663610671887306639713485569956689767167819459541150571162459453845654640814092597567692800 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap41 : WheelWeightedCover.commonBound
    case_1_4_1_weights (41,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 41 16 512
    23517606480468084601446766202263000459135931892914333385360712280584732457304310637816616206664962813182353419 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap43 : WheelWeightedCover.commonBound
    case_1_4_1_weights (43,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 43 18 512
    4938496554877538429152857495678915333488610574607557829141084166659228388905954524449155846724341047311211402104324 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap47 : WheelWeightedCover.commonBound
    case_1_4_1_weights (47,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 47 17 512
    212446862605336736855076682096415539326055568941247916065333456333598690874859027543141137600045676820295510716613350140944907 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap53 : WheelWeightedCover.commonBound
    case_1_4_1_weights (53,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 53 16 512
    14885657195809772870556478653010990565786856907004745729570589087804707191260332709423366272236279159568833031974471085829245636063804522507 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap59 : WheelWeightedCover.commonBound
    case_1_4_1_weights (59,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 59 14 512
    523742501555801841543795479414982611795225458938153668252294553776755896218004628140238520786164327290335601081667919811023945918003170380299580664975360 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap61 : WheelWeightedCover.commonBound
    case_1_4_1_weights (61,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 61 14 512
    28793048285600199351543248290734079376181044168927491910782989332763000444998658057277569142401597626070470989812047884807946083778667411866520808776590765434867712 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap67 : WheelWeightedCover.commonBound
    case_1_4_1_weights (67,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 67 11 512
    584918597016273207318057698290743500572110538094169011112510488057606042906059597299291569944758603047153914498178377924109447460516247362273424234012566090510413941541111677586944 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap71 : WheelWeightedCover.commonBound
    case_1_4_1_weights (71,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 71 11 512
    118975495309552846379675076325451263265329430481393244965686599467378455014873808433169699798981304748434256915411542907526513168500633551817907757682300536113720695720791864446475308032 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_cap73 : WheelWeightedCover.commonBound
    case_1_4_1_weights (73,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_1_weights 73 11 512
    7007908788786667351142392432735322551361450250399117483851032952458973256299906920687955886616652169858975892253475266544629393358927312585547545774887592091377793560324105733285452119102769070080 (by decide) case_1_4_1_small (by decide) (by decide)
private theorem case_1_4_1_checked : WheelWeightedCover.valid
    case_1_4_1_weights case_1_4_1_fixed case_1_4_1_bounds := by
  have caps : case_1_4_1_bounds.all (WheelWeightedCover.commonBound case_1_4_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_1 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_1_weights case_1_4_1_fixed case_1_4_1_bounds a case_1_4_1_checked
  intro z membership
  simp only [case_1_4_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_1

private def case_1_4_2_weights : WheelWeightedCover.Points := [(3,2),(5,2),(6,3),(8,3),(11,3),(12,4),(15,3),(17,3),(18,4),(20,4),(21,3),(26,4),(27,4),(32,4),(33,4),(35,5),(36,5),(38,6),(41,5),(42,6),(45,5),(47,5),(48,6),(50,6),(53,5),(56,5),(57,5),(60,3),(62,5),(63,5),(66,4),(68,5),(71,3),(75,3),(77,3),(78,3),(80,4),(81,2),(83,2),(87,2),(90,3),(92,3),(95,2)]
private def case_1_4_2_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,2)]
private def case_1_4_2_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,13),(23,12),(29,10),(31,9),(37,9),(41,9),(43,9),(47,8),(53,8),(59,7),(61,6),(67,6),(71,6),(73,6)]
private theorem case_1_4_2_small : WheelWeightedCover.mass case_1_4_2_weights < 256 := by decide
private theorem case_1_4_2_cap11 : WheelWeightedCover.commonBound
    case_1_4_2_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 11 18 256
    10965575577490327289860366 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap13 : WheelWeightedCover.commonBound
    case_1_4_2_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 13 16 256
    1271999168050982614189250187271 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap17 : WheelWeightedCover.commonBound
    case_1_4_2_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 17 13 256
    3420134929946607321044930544710118541576 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap19 : WheelWeightedCover.commonBound
    case_1_4_2_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 19 13 256
    268308573614585787066170610657081301517338381 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap23 : WheelWeightedCover.commonBound
    case_1_4_2_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 23 12 256
    960066306069170884394951801611360183977378749711189251 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap29 : WheelWeightedCover.commonBound
    case_1_4_2_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 29 10 256
    135749192710638558413347238491958893692001117195289139776729945145346 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap31 : WheelWeightedCover.commonBound
    case_1_4_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 31 9 256
    5321327738178326627023635559784474829410611970955526122510318197503559941 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap37 : WheelWeightedCover.commonBound
    case_1_4_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 37 9 256
    2496352411197671954205433961834228727044027434866124225724305637825118892886649871534336 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap41 : WheelWeightedCover.commonBound
    case_1_4_2_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 41 9 256
    4305544810664380178632664161981055183352135678090123556081700257525938407445369876021013672626181 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap43 : WheelWeightedCover.commonBound
    case_1_4_2_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 43 9 256
    842642613957979551829987333068221490762038319885760932783519293347508076163786784196898080612327686656 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap47 : WheelWeightedCover.commonBound
    case_1_4_2_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 47 8 256
    18788449012580904250004081935740137911585658143571493645703493744370949172265233042216633788925253814402942981 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap53 : WheelWeightedCover.commonBound
    case_1_4_2_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 53 8 256
    15493736450140806142176936446945040308275816872622865163100193552848870279847306206658849182350880642317394008223678201861 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap59 : WheelWeightedCover.commonBound
    case_1_4_2_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 59 7 256
    933987760936469689702806204181455576677575891955511109119244067756998790490217588141724792071939407795233809511108034176112878995225182976 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap61 : WheelWeightedCover.commonBound
    case_1_4_2_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 61 6 256
    9365246584935737630614481392185703098701371105570805408087585366735535796173677434524983554345489750271397621149826820768435276573782512171812096 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap67 : WheelWeightedCover.commonBound
    case_1_4_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 67 6 256
    3514776664881064735976212080301601468189899971775535393814711767285244197705696980870894426053292224626059404563758895172301575712268958205227250382398224860416 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap71 : WheelWeightedCover.commonBound
    case_1_4_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 71 6 256
    287933997627429449564610440703983140569128805471294440053842171358924890407172929397399474805075014229921421705182339081103731658063562828528817851546836477975461891 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_cap73 : WheelWeightedCover.commonBound
    case_1_4_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_2_weights 73 6 256
    2898403430196941385950963482809431212207336066408631720287366492430810715642060725575074722335916738546861941945035784052331626089012857383582417267087219167168596099137536 (by decide) case_1_4_2_small (by decide) (by decide)
private theorem case_1_4_2_checked : WheelWeightedCover.valid
    case_1_4_2_weights case_1_4_2_fixed case_1_4_2_bounds := by
  have caps : case_1_4_2_bounds.all (WheelWeightedCover.commonBound case_1_4_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_2 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_2_weights case_1_4_2_fixed case_1_4_2_bounds a case_1_4_2_checked
  intro z membership
  simp only [case_1_4_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_2

private def case_1_4_3_weights : WheelWeightedCover.Points := [(5,2),(6,2),(8,1),(11,2),(12,2),(15,2),(18,2),(20,2),(21,3),(23,3),(26,3),(27,3),(30,3),(32,3),(33,4),(35,4),(36,3),(41,4),(42,3),(47,4),(48,4),(50,4),(51,4),(53,4),(56,4),(57,4),(60,2),(62,3),(63,3),(65,4),(68,3),(71,3),(72,2),(75,2),(77,3),(78,2),(81,2),(83,3),(86,1),(90,1),(92,2),(93,1),(95,2)]
private def case_1_4_3_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,3)]
private def case_1_4_3_bounds : List (Nat × Nat) := [(11,13),(13,11),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_1_4_3_small : WheelWeightedCover.mass case_1_4_3_weights < 128 := by decide
private theorem case_1_4_3_cap11 : WheelWeightedCover.commonBound
    case_1_4_3_weights (11,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 11 13 128
    11917395546360248468873 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap13 : WheelWeightedCover.commonBound
    case_1_4_3_weights (13,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 13 11 128
    194801233777384010943677577 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap17 : WheelWeightedCover.commonBound
    case_1_4_3_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 17 9 128
    41865451103536193850257256279556999 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap19 : WheelWeightedCover.commonBound
    case_1_4_3_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 19 8 128
    683254670685901258816442993408907231878 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap23 : WheelWeightedCover.commonBound
    case_1_4_3_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 23 8 128
    69224377425736726834773472520849904198182093445 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap29 : WheelWeightedCover.commonBound
    case_1_4_3_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 29 7 128
    507679137978630444964739460114275022953509863838016132383104 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap31 : WheelWeightedCover.commonBound
    case_1_4_3_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 31 7 128
    8253336625956911104785846344414891820784810524967403717795087108 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap37 : WheelWeightedCover.commonBound
    case_1_4_3_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 37 6 128
    22051590388742164471834889068795151657465283731275830597015758472607675973888 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap41 : WheelWeightedCover.commonBound
    case_1_4_3_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 41 6 128
    3885339680773973135519302042297239049398810370191879399589596313954165332363960124164 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap43 : WheelWeightedCover.commonBound
    case_1_4_3_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 43 6 128
    96486536107339536113822512963343772349964609537224008175214781751623158601889929234481153 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap47 : WheelWeightedCover.commonBound
    case_1_4_3_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 47 6 128
    8677451503981372919344926397054326234759227142126110235517974588477841242603606207716631540400900 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap53 : WheelWeightedCover.commonBound
    case_1_4_3_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 53 6 128
    1183445850161563894168400125229444697231850605573754777518728603155309431377941980155290896106120328274509828 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap59 : WheelWeightedCover.commonBound
    case_1_4_3_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 59 6 128
    5204847429759369409958615447833300598872007153411017376711503509278939739760170875816265314582374115464893071450452263168 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap61 : WheelWeightedCover.commonBound
    case_1_4_3_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 61 4 128
    5415375701177146281983500162019908191574890034850530685820902168298924300500156975459496915059243660984248290230334059123360128 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap67 : WheelWeightedCover.commonBound
    case_1_4_3_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 67 4 128
    372158595215512099748041445461270035725375963281852463955206968274987932503898912856786984208558712517467447969238174218606337355457495424 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap71 : WheelWeightedCover.commonBound
    case_1_4_3_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 71 5 128
    585328225342843758896149228627664143597897877125645372638555885136725476016638557671269377630838833626877601654979254845484421607731187620512003 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_cap73 : WheelWeightedCover.commonBound
    case_1_4_3_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_3_weights 73 4 128
    105976021515965818384520775330942751180677929838542099685166930680668216795326814730984426910320524717850523667749783053873573028091006585706463923044352 (by decide) case_1_4_3_small (by decide) (by decide)
private theorem case_1_4_3_checked : WheelWeightedCover.valid
    case_1_4_3_weights case_1_4_3_fixed case_1_4_3_bounds := by
  have caps : case_1_4_3_bounds.all (WheelWeightedCover.commonBound case_1_4_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_3 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_3_weights case_1_4_3_fixed case_1_4_3_bounds a case_1_4_3_checked
  intro z membership
  simp only [case_1_4_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_3

private def case_1_4_4_weights : WheelWeightedCover.Points := [(2,1),(3,3),(5,2),(6,2),(8,2),(12,2),(15,3),(17,3),(20,2),(21,4),(23,2),(26,3),(27,4),(30,4),(33,5),(35,4),(36,5),(38,3),(41,5),(42,5),(45,5),(47,5),(48,5),(50,5),(51,4),(56,4),(57,5),(62,4),(63,5),(65,4),(66,3),(68,3),(71,3),(72,3),(75,3),(77,3),(78,3),(80,2),(83,3),(86,2),(87,3),(90,2),(92,2),(93,2)]
private def case_1_4_4_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,4)]
private def case_1_4_4_bounds : List (Nat × Nat) := [(11,16),(13,14),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,7),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_1_4_4_small : WheelWeightedCover.mass case_1_4_4_weights < 256 := by decide
private theorem case_1_4_4_cap11 : WheelWeightedCover.commonBound
    case_1_4_4_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 11 16 256
    13355148142440337197961227 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap13 : WheelWeightedCover.commonBound
    case_1_4_4_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 13 14 256
    1112306107168317650931968444682 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap17 : WheelWeightedCover.commonBound
    case_1_4_4_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 17 10 256
    3414833635100709442502022086152675722762 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap19 : WheelWeightedCover.commonBound
    case_1_4_4_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 19 11 256
    156978388970606120721743310536081997400900872 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap23 : WheelWeightedCover.commonBound
    case_1_4_4_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 23 10 256
    768499996016266741558758136232653847794465864891827972 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap29 : WheelWeightedCover.commonBound
    case_1_4_4_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 29 9 256
    189563363952684677655543490386495877045857539327840026554539456922627 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap31 : WheelWeightedCover.commonBound
    case_1_4_4_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 31 8 256
    10601136733115077237206302036002675044225989371952105084382253968838231302 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap37 : WheelWeightedCover.commonBound
    case_1_4_4_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 37 8 256
    2500237778160832335048139740043272548793983329580916088558353342571530699801799562429952 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap41 : WheelWeightedCover.commonBound
    case_1_4_4_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 41 8 256
    16785562375621208780513521836017338093908500628312168470807209875061852140888907839275152771077 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap43 : WheelWeightedCover.commonBound
    case_1_4_4_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 43 7 256
    702660703395685200033789175279987508407272805942752169707085764309686227251326866118649541680343417602 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap47 : WheelWeightedCover.commonBound
    case_1_4_4_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 47 8 256
    1218893672834111915047205942359672119766116341409007291989587319731804482643037572478928918739346236974758429957 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap53 : WheelWeightedCover.commonBound
    case_1_4_4_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 53 7 256
    2657135322331042096965283089251360216753678059096038785823780562812184970096197361486230023628014654070757704846718655332352 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap59 : WheelWeightedCover.commonBound
    case_1_4_4_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 59 7 256
    933260921995561904600654100370294787393160469821007953622587342810492178122013129044863247101954221376203210494083333761507928108618022912 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap61 : WheelWeightedCover.commonBound
    case_1_4_4_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 61 6 256
    933260921995561904600654100370294787393160469821007953607351188124481360899255131497051997897071916251437285520940050990028425465925338112 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap67 : WheelWeightedCover.commonBound
    case_1_4_4_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 67 5 256
    2649812159500011633649332037925886514185434645341210377769605411749572966459839748550076714063353593925435268563664931812248398154576544731790047770082822652672 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap71 : WheelWeightedCover.commonBound
    case_1_4_4_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 71 6 256
    172760939522618241111558328027179629267110554777438939921446783593706312670751594059999712423103472267324922199999093575267635221537247955573033362344979547239285507 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_cap73 : WheelWeightedCover.commonBound
    case_1_4_4_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_4_weights 73 5 256
    744889607734337485462647318088698888640797872068025900768621034638727098270019084500102942568665289325368334257396966850743905178740569425480540328547351912317930363544666112 (by decide) case_1_4_4_small (by decide) (by decide)
private theorem case_1_4_4_checked : WheelWeightedCover.valid
    case_1_4_4_weights case_1_4_4_fixed case_1_4_4_bounds := by
  have caps : case_1_4_4_bounds.all (WheelWeightedCover.commonBound case_1_4_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_4 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_4_weights case_1_4_4_fixed case_1_4_4_bounds a case_1_4_4_checked
  intro z membership
  simp only [case_1_4_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_4

private def case_1_4_5_weights : WheelWeightedCover.Points := [(2,1),(3,1),(6,2),(8,2),(11,2),(15,2),(17,2),(18,3),(20,3),(21,3),(23,2),(27,3),(30,4),(32,3),(35,4),(36,4),(38,2),(41,4),(42,4),(45,4),(48,5),(50,5),(51,5),(53,4),(56,5),(57,4),(60,4),(62,5),(63,4),(65,4),(66,4),(71,3),(72,3),(77,3),(78,3),(80,3),(81,2),(83,2),(86,3),(87,2),(90,3),(92,2),(93,2),(95,2)]
private def case_1_4_5_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,5)]
private def case_1_4_5_bounds : List (Nat × Nat) := [(11,15),(13,13),(17,11),(19,9),(23,9),(29,8),(31,8),(37,7),(41,8),(43,7),(47,7),(53,6),(59,6),(61,5),(67,5),(71,5),(73,5)]
private theorem case_1_4_5_small : WheelWeightedCover.mass case_1_4_5_weights < 256 := by decide
private theorem case_1_4_5_cap11 : WheelWeightedCover.commonBound
    case_1_4_5_weights (11,15) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 11 15 256
    14573482305372757848493577 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap13 : WheelWeightedCover.commonBound
    case_1_4_5_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 13 13 256
    1033383798145314919059083234567 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap17 : WheelWeightedCover.commonBound
    case_1_4_5_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 17 11 256
    1716080195482522004596510247788378524167 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap19 : WheelWeightedCover.commonBound
    case_1_4_5_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 19 9 256
    179104913564268993854903665263725684820739592 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap23 : WheelWeightedCover.commonBound
    case_1_4_5_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 23 9 256
    385379028116292388503234663625268233564211609518801412 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap29 : WheelWeightedCover.commonBound
    case_1_4_5_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 29 8 256
    189562128242486280480135675882903389737230964968131011723360695813122 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap31 : WheelWeightedCover.commonBound
    case_1_4_5_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 31 8 256
    10628770571491116694601556903963166296738964584369842086683354157107316487 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap37 : WheelWeightedCover.commonBound
    case_1_4_5_weights (37,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 37 7 256
    2002914393883190805195865527432557913508269965411004065019595397950806704917104677683712 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap41 : WheelWeightedCover.commonBound
    case_1_4_5_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 41 8 256
    4297070740503539926875166824112695707017063980908853120640706671641920095259001910664124973516292 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap43 : WheelWeightedCover.commonBound
    case_1_4_5_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 43 7 256
    562127708374060156029261571265795154782351145457417590423866512811656320526827924845126101786660504067 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap47 : WheelWeightedCover.commonBound
    case_1_4_5_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 47 7 256
    1216545165946720969920945182444232898119211992020782201315068077474937403621600399137195289761238133484891997952 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap53 : WheelWeightedCover.commonBound
    case_1_4_5_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 53 6 256
    3318191290351717913851425388569750816397530968553936039805937260680815987335326780852499559527646273610270354987993972932612 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap59 : WheelWeightedCover.commonBound
    case_1_4_5_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 59 6 256
    747917047473474664449095478758321403504255879928766962900535873026166729747428858193569425943366359103029068929403738099948647333025088512 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap61 : WheelWeightedCover.commonBound
    case_1_4_5_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 61 5 256
    12486994949181016399001053368268143981315796074915764532202596092505485990358252624519102311464546440536085830599920693689294993697564122763560192 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap67 : WheelWeightedCover.commonBound
    case_1_4_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 67 5 256
    3528506207827079350816270206967497491954828489350431882369433407430077509545077320219408986151435342506062439538942358248962220406290489393146001311347691814912 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap71 : WheelWeightedCover.commonBound
    case_1_4_5_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 71 5 256
    3528506207827079350816270206967497491954828489350431882369433407430077509545077320219408986097514623218087246820726941643749634206512216143318360347804979757827 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_cap73 : WheelWeightedCover.commonBound
    case_1_4_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_5_weights 73 5 256
    744889607561580074446236904056491376883825210298407300819671445149162684109720201906860893585985796311250959504695250183979723493952383069703505074194068523593524483746496512 (by decide) case_1_4_5_small (by decide) (by decide)
private theorem case_1_4_5_checked : WheelWeightedCover.valid
    case_1_4_5_weights case_1_4_5_fixed case_1_4_5_bounds := by
  have caps : case_1_4_5_bounds.all (WheelWeightedCover.commonBound case_1_4_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_5 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_5_weights case_1_4_5_fixed case_1_4_5_bounds a case_1_4_5_checked
  intro z membership
  simp only [case_1_4_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_5

private def case_1_4_6_weights : WheelWeightedCover.Points := [(2,6),(3,10),(5,9),(8,3),(11,9),(12,4),(15,13),(17,16),(18,9),(21,12),(23,14),(26,10),(30,11),(32,15),(33,17),(35,17),(36,11),(38,13),(42,15),(45,17),(47,17),(50,16),(51,17),(53,17),(56,12),(57,17),(60,11),(63,14),(65,17),(66,13),(68,9),(71,13),(72,7),(75,11),(77,13),(78,6),(80,9),(81,14),(86,4),(87,8),(92,5),(93,7),(95,7)]
private def case_1_4_6_fixed : List (Nat × Nat) := [(3,1),(5,4),(7,6)]
private def case_1_4_6_bounds : List (Nat × Nat) := [(11,53),(13,48),(17,42),(19,38),(23,35),(29,28),(31,30),(37,25),(41,25),(43,27),(47,26),(53,22),(59,22),(61,22),(67,17),(71,17),(73,17)]
private theorem case_1_4_6_small : WheelWeightedCover.mass case_1_4_6_weights < 512 := by decide
private theorem case_1_4_6_cap11 : WheelWeightedCover.commonBound
    case_1_4_6_weights (11,53) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 11 53 512
    64486653601220776209580059188 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap13 : WheelWeightedCover.commonBound
    case_1_4_6_weights (13,48) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 13 48 512
    15277135835160385284065185120405025 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap17 : WheelWeightedCover.commonBound
    case_1_4_6_weights (17,42) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 17 42 512
    737711846600396537168338707368581286559497258 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap19 : WheelWeightedCover.commonBound
    case_1_4_6_weights (19,38) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 19 38 512
    187460913181300693206711000922345264743323575261733 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap23 : WheelWeightedCover.commonBound
    case_1_4_6_weights (23,35) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 23 35 512
    10454532958609289696686034342476688195441311205982680434618387 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap29 : WheelWeightedCover.commonBound
    case_1_4_6_weights (29,28) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 29 28 512
    152147010513846181703020885963080635969540819132566006213476053892706739688968 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap31 : WheelWeightedCover.commonBound
    case_1_4_6_weights (31,30) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 31 30 512
    30394960257185019461361394773499166794354228131689015881552498192751908065740601863 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap37 : WheelWeightedCover.commonBound
    case_1_4_6_weights (37,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 37 25 512
    377537407749123228539494640232057896234980705408657543767428226524855623690045548318479444168159232 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap41 : WheelWeightedCover.commonBound
    case_1_4_6_weights (41,25) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 41 25 512
    32920995706457469716381202425773372644413269352916601204458085647099697414348891420767260578286163927913471488 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap43 : WheelWeightedCover.commonBound
    case_1_4_6_weights (43,27) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 43 27 512
    9234845202522006357055945414782431739678711887034392554890188478079242154784933461062429113757441618289985551339524 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap47 : WheelWeightedCover.commonBound
    case_1_4_6_weights (47,26) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 47 26 512
    297970977941439419986660899383399380500785497661032295283262980874338950163473001023262278498227409617559334106141393025502737 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap53 : WheelWeightedCover.commonBound
    case_1_4_6_weights (53,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 53 22 512
    25352134703799014940854782366405721925041453151760713235140935011246005073832534004710873450096299623348137459406298599795932499504554049553 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap59 : WheelWeightedCover.commonBound
    case_1_4_6_weights (59,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 59 22 512
    456493960621398101646115569651490502339612568367528875665296750573057421738173810437264289136770947181976735389408162134078191625410410744924311473356281344 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap61 : WheelWeightedCover.commonBound
    case_1_4_6_weights (61,22) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 61 22 512
    39590441848474088790130840513752210009543836980669434738815524704041690733673711701871113358424872093649675333796303697945336322966374349244510900875424196262363136 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap67 : WheelWeightedCover.commonBound
    case_1_4_6_weights (67,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 67 17 512
    845023120506314301432939412946176717203287290462154779696328128253242858621257423657711492288664793891042463639250817532746766690186567793339747252059978100047173287357975384035840 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap71 : WheelWeightedCover.commonBound
    case_1_4_6_weights (71,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 71 17 512
    152968586954349430736902836426523910847640021192675656036219608129844478482784067166302458363878322937434017883843398984151524148638312218169403103904262309651161970789571740481871154701 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_cap73 : WheelWeightedCover.commonBound
    case_1_4_6_weights (73,17) :=
  WheelWeightedCover.commonBound_of_packed case_1_4_6_weights 73 17 512
    8205549450946486687680496563588876784246995381134175056339353399478065996354650758113668258320594920865766516705543559432117034424808063342903377144750352561241873389990571435464296933882935377920 (by decide) case_1_4_6_small (by decide) (by decide)
private theorem case_1_4_6_checked : WheelWeightedCover.valid
    case_1_4_6_weights case_1_4_6_fixed case_1_4_6_bounds := by
  have caps : case_1_4_6_bounds.all (WheelWeightedCover.commonBound case_1_4_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_1_4_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_1_4_6 (a : Nat → Nat) (h3 : a 3 % 3 = 1) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_1_4_6_weights case_1_4_6_fixed case_1_4_6_bounds a case_1_4_6_checked
  intro z membership
  simp only [case_1_4_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_1_4_6

end WheelWeighted73
