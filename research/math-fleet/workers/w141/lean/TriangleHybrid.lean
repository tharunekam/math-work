import TriangleFreeCase
import TriangleNine
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! The triangle-free-root proof and finite certificate for graphs containing a triangle. -/

namespace W141.Hybrid

open SimpleGraph

private def cardRow0 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(11,15),(11,16),(11,17),(12,18),(12,19)], 6, [1376540562470,1410900300838,1445260039206,1550486737958,1584846476326], [(32930,461133,0),(65698,461133,0),(131234,461133,0),(262306,461133,0),(524450,461133,0),(98338,3253647444301,0),(163874,3253647444301,0),(294946,3253647444301,0),(557090,3253647444301,0),(196642,3322366921037,0),(327714,3322366921037,0),(589858,3322366921037,0),(393250,3391086397773,0),(655394,3391086397773,0),(786466,1204557,0),(98434,3253664549325,0),(163970,3253664549325,0),(295042,3253664549325,0),(557186,3253664549325,0),(196738,3322384026061,0),(327810,3322384026061,0),(589954,3322384026061,0),(393346,3391103502797,0),(655490,3391103502797,0),(786562,3461953358285,0),(229378,1072077,0),(360450,1072077,0),(622594,1072077,0),(425986,1137613,0),(688130,1137613,0),(819202,1270925,0),(458754,1137677,0),(720898,1137677,0),(851970,1270925,0),(917506,1270925,0)]⟩

private def cardRow1 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15),(15,16),(15,17),(15,18)], 6, [1283527409702,1376540529702,1410900268070,1445260006438,1550596805670,1584956544038,1665745944614,1700105682982,1734465421350], [(4226,3047489014221,0)]⟩

private def cardRow2 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583895407,1584943633775], [(2048,2,0)]⟩

private def cardRow3 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(8,12),(11,15),(11,16),(11,17),(12,18)], 13, [1284465757325,1306924253325,1341283991693,1387443260557,1411177873549,1445537611917,1731142356109], [(49168,4,720214411954966713479523),(81936,4,720214411954965673292131),(147472,4,720214411954931347108195),(98320,1072091,0),(163856,1137627,0),(196624,1137691,0),(114704,1072091,0),(180240,1137627,0),(213008,1137691,0),(229392,1072091,0)]⟩

private def cardRow4 : QuotientRow :=
  ⟨18, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,15),(11,16),(11,17)], 12, [430188,462956,502892,535660,568428], [(40,0,0),(72,0,775628046757751184265412970528),(136,0,775628046757751184231086786592),(264,0,775628046757747697821482583104),(520,0,775628046757747697820442395712),(1032,0,775628046757747697786116211776),(104,395609,0),(168,461145,0),(296,6,0),(552,6,22960502872239943042925168672),(1064,6,22960502872238818242529953824),(200,461209,0),(328,6,22960502872239977126745442336),(584,6,22960502872239943041884981280),(1096,6,22960502872238818241489766432),(392,6,22960502872239977092419258400),(648,6,22960502872239943007558797344),(1160,6,22960502872238818207163582496),(776,594457,0),(1288,659993,0),(1544,660057,0),(232,395609,0),(360,395609,0),(616,395609,0),(1128,395609,0),(424,461145,0),(680,461145,0),(1192,461145,0),(808,594457,0),(1320,659993,0),(1576,660057,0),(456,461209,0),(712,461209,0),(1224,461209,0),(840,594457,0),(1352,659993,0),(1608,660057,0),(904,594457,0),(1416,659993,0),(1672,660057,0),(1800,594457,0)]⟩

private def cardRow5 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,15),(11,16)], 12, [175212,1376538242156,1410897980524,1445257718892,430188,462956,502892,535660], [(8,0,653151847529339935783706003488),(72,6,9063636110249665134669607267),(136,6,7825696070964285959282110819),(200,461209,0)]⟩

private def cardRow6 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,17),(15,18),(15,19)], 16, [396656,572784,605552,638320,1272388366704,1306748105072,1341107843440,1376541323632,1410901062000,1445260800368], []⟩

private def cardRow7 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(13,15),(15,17),(15,18)], 12, [462956,535660,441708,572780,605548,1272388697452,1306748435820,1341108174188,1376541654380,1410901392748,1445261131116], []⟩

private def cardRow8 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,16),(15,17),(15,18)], 16, [572784,605552,404976,1272387612144,1306747350512,1341107088880,1376540569072,1410900307440,1445260045808,1550486744560,1584846482928], []⟩

private def cardRow9 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655], [(2048,12,0),(10240,14,0),(18432,14,22960501728541844557793429536),(67584,16,0),(26624,926559,0),(75776,3322968810335,0),(83968,3322968810399,0),(92160,926559,0)]⟩

private def cardRow10 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,15)], 12, [175212,1306746170476,1341105908844,273516,1410897980524,1445257718892,430188,462956,502892], [(8,6,19286615084246089315427387424)]⟩

private def cardRow11 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,17),(6,18),(6,19),(8,11),(11,12)], 7, [496679,529447,563239,596007,628775,1515427266599,1376540529703,1410900268071,1445260006439], []⟩

private def cardRow12 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,7),(6,17),(6,18),(8,11),(11,12)], 7, [496679,529447,563239,596007,1386305553607,1523744507079,1550595556551,1584955294919,1411176891591,1445536629959], []⟩

private def cardRow13 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(8,11),(11,12)], 6, [1376540529702,1410900268070,1445260006438,1515427266598,1550596805670,1584956544038,496678,529446], [(2,22,0),(130,24,0)]⟩

private def cardRow14 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,12)], 5, [1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583931237,1584943669605], [(2050,26,0)]⟩

private def cardRow15 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14)], 11, [430187,462955], [(8,8,0),(40,10,0),(72,10,19926519232773907521046560),(136,10,19926519232773873194862624),(264,10,19926519229287463590659136),(520,10,19926519229287462550471744),(1032,10,19926519229287428224287808),(4104,18,0),(104,395607,0),(168,461143,0),(296,20,0),(552,20,583706118905756905474080),(1064,20,583706117780956510259232),(4136,4,0),(200,461207,0),(328,20,583706118939840725747744),(584,20,583706118905755865286688),(1096,20,583706117780955470071840),(4168,4,583706118939840725747744),(392,20,583706118939806399563808),(648,20,583706118905721539102752),(1160,20,583706117780921143887904),(4232,4,583706118939806399563808),(776,594455,0),(1288,659991,0),(4360,4,583706115453396795360320),(1544,660055,0),(4616,4,583706115453395755172928),(5128,4,583706115453361428988992),(232,395607,0),(360,395607,0),(616,395607,0),(1128,395607,0),(4200,395607,0),(424,461143,0),(680,461143,0),(1192,461143,0),(4264,461143,0),(808,594455,0),(1320,659991,0),(4392,28,0),(1576,660055,0),(4648,28,17022140961399479830560),(5160,28,17022139836599084615712),(456,461207,0),(712,461207,0),(1224,461207,0),(4296,461207,0),(840,594455,0),(1352,659991,0),(4424,28,17022140995483300104224),(1608,660055,0),(4680,28,17022140961398439643168),(5192,28,17022139836598044428320),(904,594455,0),(1416,659991,0),(4488,28,17022140995448973920288),(1672,660055,0),(4744,28,17022140961364113459232),(5256,28,17022139836563718244384),(1800,594455,0),(4872,594455,0),(5384,659991,0),(5640,660055,0)]⟩

private def cardRow16 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(3,11)], 4, [164868,197636,231428,264196,297988,330756,363524], [(1,30,9710101289362631200864)]⟩

private def cardRow17 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16),(9,10),(9,17),(9,18)], 10, [364650,397418,566378,599146,1342210968874,1376570707242,1551590624554,1585950362922,1621383843114,1655743581482], []⟩

private def cardRow18 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16)], 9, [364649,397417,1551592591465,1585952329833,1621385810025,1655745548393], [(8,32,705425050297470979),(136,32,667918509650776067),(264,32,667953694022864899),(1032,34,0),(392,528851,0),(1160,2892928979411,0),(1288,2892928979475,0),(1416,528851,0)]⟩

private def cardRow19 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14)], 6, [231462,264230,1412104783014,1446464521382,1481864447142,1516224185510,431142,463910], [(34,36,0)]⟩

private def cardRow20 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12)], 5, [231461,264229], [(2,32,556660991830689793),(66,38,0),(514,32,519365557416527873),(1026,32,519400741788616705),(2050,32,519435925120518145),(4098,32,519471109492606977),(578,2824209566091,0),(1090,2892929042827,0),(2114,2963728894347,0),(4162,3032448371083,0),(1538,662091,0),(2562,32,481084960583878657),(4610,32,482210860490721281),(3074,32,481120144955967489),(5122,32,482246044862810113),(6146,795339,0),(1602,2824209566091,0),(2626,2824209566091,0),(4674,2824209566091,0),(3138,2892929042827,0),(5186,2892929042827,0),(6210,2963728894347,0),(3586,662091,0),(5634,662091,0),(6658,795339,0),(7170,795339,0)]⟩

private def cardRow21 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10)], 4, [164868,197636,231428,264196,297988,330756], [(9,40,0)]⟩

private def cardRow22 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8)], 3, [164867,197635,231427,264195], [(1,32,0),(17,42,0)]⟩

private def representatives : Array QuotientRow := #[
cardRow0, cardRow1, cardRow2, cardRow3, cardRow4, cardRow5, cardRow6, cardRow7, cardRow8, cardRow9, cardRow10, cardRow11, cardRow12, cardRow13, cardRow14, cardRow15, cardRow16, cardRow17, cardRow18, cardRow19, cardRow20, cardRow21, cardRow22
]

private def representative (i : ℕ) := representatives.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow0 : quotientOK representative 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow1 : quotientOK representative 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow2 : quotientOK representative 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow3 : quotientOK representative 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow4 : quotientOK representative 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow5 : quotientOK representative 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow6 : quotientOK representative 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow7 : quotientOK representative 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow8 : quotientOK representative 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow9 : quotientOK representative 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow10 : quotientOK representative 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow11 : quotientOK representative 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow12 : quotientOK representative 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow13 : quotientOK representative 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow14 : quotientOK representative 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow15 : quotientOK representative 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow16 : quotientOK representative 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow17 : quotientOK representative 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow18 : quotientOK representative 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow19 : quotientOK representative 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow20 : quotientOK representative 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow21 : quotientOK representative 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow22 : quotientOK representative 22 = true := by decide +kernel

private theorem checkedRows (i : Fin 23) : quotientOK representative i = true := by
  fin_cases i
  · exact checkedRow0
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact checkedRow11
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact checkedRow17
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21
  · exact checkedRow22

theorem finiteCase : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ regular square lower upper
  by_contra eight
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have tri : ∃ p q, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q := by
    by_contra missing
    apply eight
    apply LeafPaths.triangle_free_vertex_forces_eight G v regular square _ upper
    intro p q vp pq vq
    exact missing ⟨p, q, vp, vq, pq⟩
  obtain ⟨p, q, vp, vq, pq⟩ := tri
  exact quotient_from_triangle G regular upper square eight representative 23 22 (by decide) rfl rfl checkedRows vp vq pq

end W141.Hybrid
