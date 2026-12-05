prelude
import WeightDomain
import WeightPacked

set_option maxRecDepth 2048

namespace WheelWeighted73

private def case_2_4_0_weights : WheelWeightedCover.Points := [(1,3),(3,3),(6,2),(10,2),(12,2),(13,4),(15,3),(16,3),(18,3),(22,3),(25,5),(27,4),(30,4),(31,5),(33,4),(36,4),(37,5),(40,5),(43,6),(45,6),(46,5),(48,5),(51,6),(52,5),(55,5),(57,6),(58,5),(60,4),(61,4),(66,4),(67,5),(72,3),(73,4),(75,4),(76,3),(78,2),(81,4),(82,3),(85,3),(87,3),(88,2),(90,2),(93,3)]
private def case_2_4_0_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,0)]
private def case_2_4_0_bounds : List (Nat × Nat) := [(11,18),(13,16),(17,13),(19,12),(23,11),(29,9),(31,9),(37,9),(41,9),(43,8),(47,8),(53,8),(59,7),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_4_0_small : WheelWeightedCover.mass case_2_4_0_weights < 256 := by decide
private theorem case_2_4_0_cap11 : WheelWeightedCover.commonBound
    case_2_4_0_weights (11,18) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 11 18 256
    16967685433468252238975506 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap13 : WheelWeightedCover.commonBound
    case_2_4_0_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 13 16 256
    1190912895886526934171924500491 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap17 : WheelWeightedCover.commonBound
    case_2_4_0_weights (17,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 17 13 256
    4092760742826300771445882932498157472521 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap19 : WheelWeightedCover.commonBound
    case_2_4_0_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 19 12 256
    268656679822803826711245237714057496638195721 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap23 : WheelWeightedCover.commonBound
    case_2_4_0_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 23 11 256
    864662379239756395199446979120968770182134756362814981 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap29 : WheelWeightedCover.commonBound
    case_2_4_0_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 29 9 256
    162498930979023458473129738306855514587564705474347981182073370642696 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap31 : WheelWeightedCover.commonBound
    case_2_4_0_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 31 9 256
    14162438374622092288464562358591814149943032929545972980679023911109919496 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap37 : WheelWeightedCover.commonBound
    case_2_4_0_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 37 9 256
    3984414016528347196941506466421385172557802652823917369691218027811113044426225086564101 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap41 : WheelWeightedCover.commonBound
    case_2_4_0_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 41 9 256
    19223884216486581813448016186960375666012425277168698679547216973940514457417770932948491131290371 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap43 : WheelWeightedCover.commonBound
    case_2_4_0_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 43 8 256
    419962844255624840634600455670930890768402275699623833514589419941458171105507926947548107013647500806 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap47 : WheelWeightedCover.commonBound
    case_2_4_0_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 47 8 256
    4823906751705891162201027266158840528858012009097505608923739319291156985921689348375114708916990867255316187136 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap53 : WheelWeightedCover.commonBound
    case_2_4_0_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 53 8 256
    850117976061272749460111944853406789976871198337309379618838889712427498356077448396856976116818129467309660879602493138731776 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap59 : WheelWeightedCover.commonBound
    case_2_4_0_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 59 7 256
    239286951653772202095634329051887383706301802793422542932897652468939406311597784286887291122700533570377233465314315390824800709490916984576 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap61 : WheelWeightedCover.commonBound
    case_2_4_0_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 61 7 256
    12487233488215622697728484553501717110378098872462678025979560713388651285557045641266161687822098057206350508863341012147581637420953638791021316 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap67 : WheelWeightedCover.commonBound
    case_2_4_0_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 67 6 256
    3514776401990081331819745000797305811289812577687569312206926684239503866186969667651211251543657287305640639315533596359684514399865099121388977725395569738501 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap71 : WheelWeightedCover.commonBound
    case_2_4_0_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 71 6 256
    1128243225037789177034454371922292770528714092153166727587395819837198899034058937247411382777516370340657401553524169972874690060646040827650093638755336298169856 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_cap73 : WheelWeightedCover.commonBound
    case_2_4_0_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_0_weights 73 6 256
    741991204420441845406545352235976024477316340074164233834342335006279071139432800409983262120976546351570530648389075419320280732067703591893525466636509425189779426142061316 (by decide) case_2_4_0_small (by decide) (by decide)
private theorem case_2_4_0_checked : WheelWeightedCover.valid
    case_2_4_0_weights case_2_4_0_fixed case_2_4_0_bounds := by
  have caps : case_2_4_0_bounds.all (WheelWeightedCover.commonBound case_2_4_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_0_weights case_2_4_0_fixed case_2_4_0_bounds a case_2_4_0_checked
  intro z membership
  simp only [case_2_4_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_0

private def case_2_4_1_weights : WheelWeightedCover.Points := [(3,5),(6,4),(7,2),(10,12),(12,10),(13,13),(16,11),(18,12),(21,13),(25,16),(27,17),(28,18),(30,17),(31,19),(33,20),(37,22),(40,21),(42,11),(45,25),(46,24),(48,24),(51,25),(52,25),(55,25),(58,25),(60,24),(61,25),(63,23),(66,22),(67,22),(70,20),(72,19),(73,20),(75,19),(76,17),(81,13),(82,15),(87,14),(88,12),(90,13),(91,13),(93,13)]
private def case_2_4_1_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,1)]
private def case_2_4_1_bounds : List (Nat × Nat) := [(11,80),(13,65),(17,58),(19,58),(23,48),(29,44),(31,42),(37,40),(41,38),(43,37),(47,37),(53,35),(59,32),(61,30),(67,25),(71,25),(73,25)]
private theorem case_2_4_1_small : WheelWeightedCover.mass case_2_4_1_weights < 1024 := by decide
private theorem case_2_4_1_cap11 : WheelWeightedCover.commonBound
    case_2_4_1_weights (11,80) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 11 80 1024
    71049171349407617703796117922895 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap13 : WheelWeightedCover.commonBound
    case_2_4_1_weights (13,65) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 13 65 1024
    85151126918576923555417694120860250163 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap17 : WheelWeightedCover.commonBound
    case_2_4_1_weights (17,58) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 17 58 1024
    77491067126583119447522763598512601097480446186521 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap19 : WheelWeightedCover.commonBound
    case_2_4_1_weights (19,58) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 19 58 1024
    81279178969907532213319175599020806858818534670327637009 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap23 : WheelWeightedCover.commonBound
    case_2_4_1_weights (23,48) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 23 48 1024
    64108892942004406828209623714910850923425554424295957633134437106712 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap29 : WheelWeightedCover.commonBound
    case_2_4_1_weights (29,44) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 29 44 1024
    35000337744904500032344747526097487511391978765692436163134300092063465854760349889575 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap31 : WheelWeightedCover.commonBound
    case_2_4_1_weights (31,42) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 31 42 1024
    85629175147474788229457404297210788336227076718575144314373703764300674865315190743706393632 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap37 : WheelWeightedCover.commonBound
    case_2_4_1_weights (37,40) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 37 40 1024
    47014428216670544619890852593641921887240720184036519332415441514220449630557259303211698080515743307093003286 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap41 : WheelWeightedCover.commonBound
    case_2_4_1_weights (41,38) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 41 38 1024
    87796495907862898385105576552126791996500356782104760217545904034135647572339047926832306430021020661487005433077285530639 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap43 : WheelWeightedCover.commonBound
    case_2_4_1_weights (43,37) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 43 37 1024
    29784591994918873685998454261058857422830139514424724850777431696276224347784415991914937383053352612884180047901324821864134656 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap47 : WheelWeightedCover.commonBound
    case_2_4_1_weights (47,37) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 47 37 1024
    110226583162730866684239119154957596912768030558004267306494914189448340749587717740113748390893709623304876980503928187772434908707823837184 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap53 : WheelWeightedCover.commonBound
    case_2_4_1_weights (53,35) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 53 35 1024
    85893769551269684705877519283924045170821724665050282464933331833400285255804126870907196654127644011347576493931243718592477765869197990006131836223285624832 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap59 : WheelWeightedCover.commonBound
    case_2_4_1_weights (59,32) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 59 32 1024
    98932160681379568222339439879088389357338967394060178085700919287588974012486826383167456209454647660522816084653851514391097673807288457721713298209651135137068138290144632832 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap61 : WheelWeightedCover.commonBound
    case_2_4_1_weights (61,30) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 61 30 1024
    99588472585304512383866011068027746712688066912785879660073861613494955062883778883737676940192476116857037622747624461601912898581476900716824957088028636785511663541116853503918105 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap67 : WheelWeightedCover.commonBound
    case_2_4_1_weights (67,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 67 25 1024
    105249446229880641305862034825035791542323532196738863816713976105186609363986886703305208174183306475333505847666617533715503288056315877790127863628032617863115315190129321549663841637599931118125078 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap71 : WheelWeightedCover.commonBound
    case_2_4_1_weights (71,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 71 25 1024
    105202718138848152425511211911761144176667903147494899939843408072326499175605851110601423015772134026509251296641454834060781527660879634855055469760582472637994493126503139554665512220073894843550202994326785024 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_cap73 : WheelWeightedCover.commonBound
    case_2_4_1_weights (73,25) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_1_weights 73 25 1024
    104797498201655897523998261452399273877698325740520282199948058371515851187559276188295650638355378940975939486726679326971128280413733574951713973573518121294115521150304536434518738321765753443169279045071811344597012 (by decide) case_2_4_1_small (by decide) (by decide)
private theorem case_2_4_1_checked : WheelWeightedCover.valid
    case_2_4_1_weights case_2_4_1_fixed case_2_4_1_bounds := by
  have caps : case_2_4_1_bounds.all (WheelWeightedCover.commonBound case_2_4_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_1_weights case_2_4_1_fixed case_2_4_1_bounds a case_2_4_1_checked
  intro z membership
  simp only [case_2_4_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_1

private def case_2_4_2_weights : WheelWeightedCover.Points := [(1,4),(3,2),(7,4),(10,2),(12,3),(13,5),(15,3),(18,3),(21,4),(22,2),(25,5),(27,5),(28,5),(31,6),(33,5),(36,5),(40,6),(42,6),(43,6),(45,6),(46,6),(48,6),(52,6),(55,6),(57,6),(60,5),(61,6),(63,6),(66,4),(67,5),(70,4),(73,4),(75,5),(76,4),(78,2),(81,4),(82,2),(85,3),(87,4),(88,2),(90,2),(91,3)]
private def case_2_4_2_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,2)]
private def case_2_4_2_bounds : List (Nat × Nat) := [(11,20),(13,19),(17,15),(19,13),(23,12),(29,11),(31,10),(37,9),(41,10),(43,9),(47,10),(53,9),(59,9),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_4_2_small : WheelWeightedCover.mass case_2_4_2_weights < 256 := by decide
private theorem case_2_4_2_cap11 : WheelWeightedCover.commonBound
    case_2_4_2_weights (11,20) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 11 20 256
    24259074551751063901508627 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap13 : WheelWeightedCover.commonBound
    case_2_4_2_weights (13,19) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 13 19 256
    795393485446034542510897697552 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap17 : WheelWeightedCover.commonBound
    case_2_4_2_weights (17,15) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 17 15 256
    3412201141069429925128585267292110916867 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap19 : WheelWeightedCover.commonBound
    case_2_4_2_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 19 13 256
    179365565906013279919633928086008209213228042 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap23 : WheelWeightedCover.commonBound
    case_2_4_2_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 23 12 256
    1057720933801473485016177027868853550791295669184956422 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap29 : WheelWeightedCover.commonBound
    case_2_4_2_weights (29,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 29 11 256
    297404387976331294157724723235019710017058991839481145792307739166212 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap31 : WheelWeightedCover.commonBound
    case_2_4_2_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 31 10 256
    10656485608938268178470006821195005659992041389664604350801650292218989062 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap37 : WheelWeightedCover.commonBound
    case_2_4_2_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 37 9 256
    4475909394475776121244092137766487623242431464735623780119567866199567266832496915122432 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap41 : WheelWeightedCover.commonBound
    case_2_4_2_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 41 10 256
    21359870616333022814810371741630545956795956926336446474527091072021746197208260537972600848386562 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap43 : WheelWeightedCover.commonBound
    case_2_4_2_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 43 9 256
    1259869250215001905018359981221937024615600773720665495898760545790606028922927690057096940294473517062 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap47 : WheelWeightedCover.commonBound
    case_2_4_2_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 47 10 256
    3621480472148988980669864872870641875020582518302835980336311328764957269091377435973851129773730020133890427392 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap53 : WheelWeightedCover.commonBound
    case_2_4_2_weights (53,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 53 9 256
    1015381968298237506621387281075191369487536352135212207548324007546358253739466992154527266978654611689221767165193112741348352 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap59 : WheelWeightedCover.commonBound
    case_2_4_2_weights (59,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 59 9 256
    1116441315801668244138556856199343727154542234756566825684752877686025156624062687544254728662810296240277888131145366596129885021287090432 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap61 : WheelWeightedCover.commonBound
    case_2_4_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 61 7 256
    15608743868021276958576230287522687728086717867867090510862610482879388104531009175129633244487209905598877223107227050495110574186696475920434182 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap67 : WheelWeightedCover.commonBound
    case_2_4_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 67 6 256
    3514776716237181146617506115740244932266719312604366723209186344277199974828911803914434181469374216420763088311022799441526404156091128275203203382842688013317 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap71 : WheelWeightedCover.commonBound
    case_2_4_2_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 71 6 256
    15095850827529390761002495173205208600903394531356760601588350199380576146805190551045386284385240777607962004005165780477122179332453145917024524485277088811495104709632 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_cap73 : WheelWeightedCover.commonBound
    case_2_4_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_2_weights 73 6 256
    15095850827529390761002495173205208600903394531356760601588350199380576146805190551045386284385240777607962004005165780472726323339795919256076163510585647140162685436932 (by decide) case_2_4_2_small (by decide) (by decide)
private theorem case_2_4_2_checked : WheelWeightedCover.valid
    case_2_4_2_weights case_2_4_2_fixed case_2_4_2_bounds := by
  have caps : case_2_4_2_bounds.all (WheelWeightedCover.commonBound case_2_4_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_2_weights case_2_4_2_fixed case_2_4_2_bounds a case_2_4_2_checked
  intro z membership
  simp only [case_2_4_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_2

private def case_2_4_3_0_weights : WheelWeightedCover.Points := [(1,1),(6,2),(7,2),(12,2),(13,2),(15,2),(16,2),(18,2),(21,3),(25,1),(27,4),(28,3),(30,3),(36,4),(37,3),(40,3),(42,4),(43,4),(46,4),(48,4),(51,4),(57,4),(58,3),(60,4),(61,4),(63,4),(67,3),(70,2),(72,3),(75,3),(76,2),(78,2),(81,3),(82,2),(85,2),(90,2),(91,2),(93,2)]
private def case_2_4_3_0_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,0)]
private def case_2_4_3_0_bounds : List (Nat × Nat) := [(13,11),(17,11),(19,9),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,5),(61,5),(67,4),(71,4),(73,4)]
private theorem case_2_4_3_0_small : WheelWeightedCover.mass case_2_4_3_0_weights < 128 := by decide
private theorem case_2_4_3_0_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (13,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 13 11 128
    175453698010512250995115014 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 17 11 128
    26044535407923074411484931753607558 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 19 9 128
    684563087030354683351030272748278645254 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 23 8 128
    47104792776553770871248902664999814458316505732 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 29 7 128
    707743269312483638220631976876931736193076043793324803424771 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 31 7 128
    11596172612543548212174017266114415877441581689216995549029335682 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 37 6 128
    29117646529303993873904460976916378318151278885755250368020050925926863634947 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 41 6 128
    11656018014100369575574873904163665438196162307868187520387418696111413852128938099330 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 43 6 128
    190977981500757558188131321849698932428233657774790204474275199286412257034207635684982916 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 47 6 128
    51264756396274018015722054517976947754805314740742705800459834640531476314500736645440601063424640 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 53 6 128
    1174271851357277967394139771856617032632201068758759889302618806226259257571816643068064271033778985391620224 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 59 5 128
    500956476348861440665099676646551697755849203646579233151704008211156438681439376406461566341021635306198769865019602567808 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 61 5 128
    10831241949135781906668845506485567268246338174890430075109413615462436912125344963809081768151158304475915360524119511293558916 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 67 4 128
    22715107300326724872878064872437719725970278986354552182514229073544977316580087671924863954973180180404330599404236789382530134442115 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 71 4 128
    6393345603921027806918556641227844552071457120320647431629874074208146411560086571749748577254085922795250418524450484129682672131683881682500321792 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_0_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_0_weights 73 4 128
    157129142524618730788440024004365987150950889667187430542629615542688630373835938720968714180220653629165310416593634667138246537289314327824761402474624 (by decide) case_2_4_3_0_small (by decide) (by decide)
private theorem case_2_4_3_0_checked : WheelWeightedCover.valid
    case_2_4_3_0_weights case_2_4_3_0_fixed case_2_4_3_0_bounds := by
  have caps : case_2_4_3_0_bounds.all (WheelWeightedCover.commonBound case_2_4_3_0_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_0_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_0 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 0) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_0_weights case_2_4_3_0_fixed case_2_4_3_0_bounds a case_2_4_3_0_checked
  intro z membership
  simp only [case_2_4_3_0_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_0

private def case_2_4_3_1_weights : WheelWeightedCover.Points := [(6,1),(7,1),(13,1),(15,1),(16,1),(18,1),(21,1),(22,1),(25,1),(27,1),(28,2),(30,1),(33,1),(36,2),(37,2),(40,2),(42,2),(43,2),(46,2),(48,2),(51,2),(55,2),(57,1),(58,2),(60,2),(61,2),(63,1),(70,2),(72,1),(75,1),(76,1),(81,1),(82,1),(85,1),(88,1),(90,1),(91,1),(93,1)]
private def case_2_4_3_1_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,1)]
private def case_2_4_3_1_bounds : List (Nat × Nat) := [(13,6),(17,5),(19,5),(23,4),(29,3),(31,3),(37,3),(41,3),(43,3),(47,3),(53,3),(59,2),(61,2),(67,2),(71,2),(73,2)]
private theorem case_2_4_3_1_small : WheelWeightedCover.mass case_2_4_3_1_weights < 64 := by decide
private theorem case_2_4_3_1_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 13 6 64
    19189316465692639772866 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (17,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 17 5 64
    159753214519725917253606850627 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 19 5 64
    1323510208822485632021866815959170 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 23 4 64
    11061898028376981912969239478174868582594 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (29,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 29 3 64
    1134309408186752742015019665907709101646567428595842 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (31,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 31 3 64
    4670462506512781051793650799065982948987321885881536577 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 37 3 64
    212271293099502023449224836741384140635247931894640790362326044738 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 41 3 64
    5300554886604687301385432643911836726731218022258762593562296707805618305 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 43 3 64
    21714578478161475973904228080049298326618193439529109040231701430295664791554 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 47 3 64
    364281464162863307529086626877031853591305715281444656784453323920506392269989871744 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 53 3 64
    260741599860121590959887538925629576793033616032449279424310839179369585490940580629349146624 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 59 2 64
    1155712661465457280271349083368729603007259880969755966366824534120136778259540226127106638589064822923392 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (61,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 61 2 64
    4698240878209131913059232542662042784354372357671898392125591603323512645321142966638202775331224830185836546 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 67 2 64
    615961658510136997476942914313675662886659367839640541022256085095373813916753731790807532258433672167150691287040 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 71 2 64
    5415370496330332484272600340401937301188604838506278407747682571428954497892957827447370598927205107955958637337851859084247104 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_1_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_1_weights 73 2 64
    11096094146979589770797929336912736751046936906341772579089666005029914185720395449987344989570947202094843508058787508588093116416 (by decide) case_2_4_3_1_small (by decide) (by decide)
private theorem case_2_4_3_1_checked : WheelWeightedCover.valid
    case_2_4_3_1_weights case_2_4_3_1_fixed case_2_4_3_1_bounds := by
  have caps : case_2_4_3_1_bounds.all (WheelWeightedCover.commonBound case_2_4_3_1_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_1_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_1 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 1) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_1_weights case_2_4_3_1_fixed case_2_4_3_1_bounds a case_2_4_3_1_checked
  intro z membership
  simp only [case_2_4_3_1_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_1

private def case_2_4_3_2_weights : WheelWeightedCover.Points := [(1,1),(6,3),(7,2),(12,3),(15,3),(16,3),(18,3),(21,3),(22,4),(25,2),(27,4),(28,4),(30,4),(33,4),(36,5),(37,5),(40,5),(42,5),(43,5),(48,5),(51,5),(55,4),(58,5),(60,4),(61,5),(63,3),(67,4),(70,4),(72,4),(75,2),(76,4),(78,2),(81,1),(82,3),(85,3),(88,3),(91,3),(93,1)]
private def case_2_4_3_2_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,2)]
private def case_2_4_3_2_bounds : List (Nat × Nat) := [(13,14),(17,12),(19,11),(23,10),(29,9),(31,9),(37,8),(41,7),(43,8),(47,6),(53,6),(59,5),(61,7),(67,6),(71,5),(73,6)]
private theorem case_2_4_3_2_small : WheelWeightedCover.mass case_2_4_3_2_weights < 256 := by decide
private theorem case_2_4_3_2_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 13 14 256
    796007600761892640013530434053 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (17,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 17 12 256
    3747135360381214398627410527122098816008 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 19 11 256
    223879609004956760284773304178851284431537668 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 23 10 256
    673093163310637360924470127257659688893984209203824128 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 29 9 256
    108578621447572557498516788149810095555602267887948135540550267045893 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 31 9 256
    15950044596267654008765987783761205676155675581928659009892981820866429953 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 37 8 256
    2494387094760049019968937816118467082158258763747993262575616831500210918795133296313093 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 41 7 256
    12815923109223102293999265345540881377920184226739897421063561911406333757016372279543154086315523 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 43 8 256
    1119883076088411426893011654916368147165584395172417687537468487670062424801834954078316249664574390533 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 47 6 256
    601254603054643911429930679575644121008113334279911502895786645070710816786134874098771156189602032882603263488 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 53 6 256
    3305280040961273976911852113981231232838998485251521844078877405110051018306453716821685428524288273447580955560302753349888 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 59 5 256
    238170524534039536319340131163199800978924162190813061917787329763838566157234926317954480469575519619972907858134326282131445112922081395968 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 61 7 256
    12487232371788502965062708259303828422795371494822075416498545618242468854689827169735093793954056262567559353002369082154384327332428509488546053 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 67 6 256
    157126757504391586019192238954887153863098599211061215880346501888068360945603125234439062102473688690860673197295177758602006995557635953487471588671748 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 71 5 256
    15095850599068924474732252390452363120056295610492339236986751032194827052282613430710441910121897525383106621185955656319186464341737332498751713628926617098744525489408 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_2_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_2_weights 73 6 256
    989336701743017205166484816330979212503645452700457851995489211122621095253179751294696314686882301855916068810685743312965995429450594764459354197773290033598020736809828608 (by decide) case_2_4_3_2_small (by decide) (by decide)
private theorem case_2_4_3_2_checked : WheelWeightedCover.valid
    case_2_4_3_2_weights case_2_4_3_2_fixed case_2_4_3_2_bounds := by
  have caps : case_2_4_3_2_bounds.all (WheelWeightedCover.commonBound case_2_4_3_2_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_2_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_2 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 2) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_2_weights case_2_4_3_2_fixed case_2_4_3_2_bounds a case_2_4_3_2_checked
  intro z membership
  simp only [case_2_4_3_2_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_2

private def case_2_4_3_3_weights : WheelWeightedCover.Points := [(1,2),(6,4),(7,2),(12,4),(13,3),(15,3),(16,3),(18,4),(21,3),(22,3),(27,4),(28,4),(30,4),(33,4),(37,4),(40,5),(42,6),(43,4),(46,5),(48,6),(51,5),(55,4),(57,5),(60,5),(61,5),(63,5),(67,4),(70,4),(72,4),(75,4),(76,5),(78,4),(81,4),(82,3),(85,2),(88,3),(90,3),(93,3)]
private def case_2_4_3_3_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,3)]
private def case_2_4_3_3_bounds : List (Nat × Nat) := [(13,17),(17,14),(19,12),(23,11),(29,9),(31,9),(37,8),(41,9),(43,9),(47,8),(53,8),(59,7),(61,8),(67,6),(71,6),(73,6)]
private theorem case_2_4_3_3_small : WheelWeightedCover.mass case_2_4_3_3_weights < 256 := by decide
private theorem case_2_4_3_3_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (13,17) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 13 17 256
    955079269051339016593340238599 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 17 14 256
    3747140675006358273367493693297878369799 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (19,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 19 12 256
    268219758572176555506939498162555959273849354 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (23,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 23 11 256
    291090255581463349184971701166349838867809683347212549 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 29 9 256
    243273039277854574775092410497156970218169528256722901727660495669504 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (31,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 31 9 256
    15936321458906282786271848747625422889593837849468801382569288404587251459 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 37 8 256
    7770912711115809192027394922789876025297938690671470388351419968366954672081856693764 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (41,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 41 9 256
    19223884341815922726033723887629768023569423243935446615573231514111954628278606335419614509664259 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 43 9 256
    1119883076186059356277731691554132354859808107748607710114285602241506085250204118660536826865993843204 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 47 8 256
    4809815461213776970992865703206096490039296800020300208055747372072893744365605884650483336240507270208071665664 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 53 8 256
    3305280080366286307776585905235387659798580374483680418092787031450422583279884486832099215913305046070644079749440007832064 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 59 7 256
    930364923953447244040879673567451830629409044752197942304322679886047749908026695206813962790096909675462305232745682522516895811777136384 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (61,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 61 8 256
    15608743681944885110355230189845505096194821342733900506493727079684233518705481972692022301798502207529435462903590253772440489514146404638196229 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 67 6 256
    261875260078579436015996454545892257275707818083889137055636915662326103872085796107719831740505082998619675628706298185186900781992090756278148921295364 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 71 6 256
    15095850599068924579480754964640213116860511201497442649595969905022748227573027204968184836604568398663875436483829240452941550491744883339487923873480926005481919481344 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_3_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_3_weights 73 6 256
    989336701743017205166589564833553400353642256916048857098901820341493923174355041708470572429808784526789349579501041186358574532243082108025869630256556195957771379721634304 (by decide) case_2_4_3_3_small (by decide) (by decide)
private theorem case_2_4_3_3_checked : WheelWeightedCover.valid
    case_2_4_3_3_weights case_2_4_3_3_fixed case_2_4_3_3_bounds := by
  have caps : case_2_4_3_3_bounds.all (WheelWeightedCover.commonBound case_2_4_3_3_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_3_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_3 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 3) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_3_weights case_2_4_3_3_fixed case_2_4_3_3_bounds a case_2_4_3_3_checked
  intro z membership
  simp only [case_2_4_3_3_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_3

private def case_2_4_3_4_weights : WheelWeightedCover.Points := [(1,19),(6,23),(7,5),(12,25),(13,32),(16,32),(18,24),(21,22),(22,18),(25,13),(27,33),(28,45),(30,34),(33,23),(36,42),(40,38),(42,44),(43,45),(46,44),(51,45),(55,43),(57,31),(58,45),(60,45),(61,44),(63,45),(67,33),(72,26),(75,32),(76,45),(78,36),(82,16),(85,21),(88,23),(90,32),(91,22),(93,12)]
private def case_2_4_3_4_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,4)]
private def case_2_4_3_4_bounds : List (Nat × Nat) := [(13,119),(17,114),(19,97),(23,90),(29,76),(31,78),(37,68),(41,63),(43,68),(47,77),(53,50),(59,64),(61,56),(67,45),(71,45),(73,46)]
private theorem case_2_4_3_4_small : WheelWeightedCover.mass case_2_4_3_4_weights < 2048 := by decide
private theorem case_2_4_3_4_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (13,119) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 13 119 2048
    626358942126284799189826160787616583307354 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (17,114) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 17 114 2048
    8428725840874343440062671642142683322229587191928019010 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (19,97) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 19 97 2048
    22516163151498459817180528804821910616631081689640059963310156 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (23,90) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 23 90 2048
    282995832210610944204092467314949768205133262370185399171427737841961072684 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (29,76) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 29 76 2048
    39646327295418494003037134414840154011668185072551403698959591244573789539249675727131717558317 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (31,78) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 31 78 2048
    170677152272699261517642091793269069895321870011427645316043222402852012802987490573471718838081028108 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (37,68) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 37 68 2048
    6780454834732479396142757472560302683228120764908675835877363614125942067580224138624804889553393469049095941368504752128 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (41,63) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 41 63 2048
    107890123149534937207482008150650223459487650283268611203448104694330611311371648875548950893467158975174334653242231285514280437413904 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (43,68) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 43 68 2048
    774054275738154009348303460115991531937347919462166841843019932740990271556089792977537228935772737555387183374703228352983507869343653337133 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (47,77) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 47 77 2048
    11731833039433713144631206610012453119046043937783443422494180602937373660198241237931927824233457089240892079903846320257950775753157456621561584946288640 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (53,50) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 53 50 2048
    339656618233938730919607865222493406131081624015899334067095745454703227944764059581079785764820717680395333296418473554472060710332126589004309002705923771460716356212736 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (59,64) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 59 64 2048
    51344722049070060498189308074601077365863271476628073674990530202241168231009536310969860258228937879297322708676260612251315150270182795176586416729383209824178387109762914196933829159572078592 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (61,56) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 61 56 2048
    215283009332593542881245330282153565034183254748021445627589006804723968339063505475012930669304842471203669783284260339136455880973805620722753348893287407187747544220149436031340125381604798109882412 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (67,45) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 67 45 2048
    1849266959205114408318138499992125887608980099920602185452090414153258609035983680719821011203341795735315406648210505082709412220930074042673166609305891295869461393464382149249495821650178500527663179437742113 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (71,45) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 71 45 2048
    23857269923168870681185276613353014328092229973209735908625300114113489569305558185813858868248422835421348509525238518498633822428023354645799688732090255219635140250280471541059762978410534958261105904150890743346554300416 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_4_weights (73,46) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_4_weights 73 46 2048
    677220215839360223568504870663998426207791130463223750632474907217020940591153371377385027206575418467437687293068398904134090943235016514608225777088204572356228173674838647243398290911782067278943873501938864381231245335408540889955473408 (by decide) case_2_4_3_4_small (by decide) (by decide)
private theorem case_2_4_3_4_checked : WheelWeightedCover.valid
    case_2_4_3_4_weights case_2_4_3_4_fixed case_2_4_3_4_bounds := by
  have caps : case_2_4_3_4_bounds.all (WheelWeightedCover.commonBound case_2_4_3_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_4_weights case_2_4_3_4_fixed case_2_4_3_4_bounds a case_2_4_3_4_checked
  intro z membership
  simp only [case_2_4_3_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_4

private def case_2_4_3_5_weights : WheelWeightedCover.Points := [(1,4),(6,2),(7,2),(12,3),(13,4),(15,4),(18,3),(21,4),(22,4),(25,5),(28,5),(30,4),(33,4),(36,6),(37,5),(40,5),(42,6),(43,6),(46,5),(48,6),(51,4),(55,6),(57,4),(58,5),(61,6),(63,6),(67,4),(70,5),(72,2),(75,4),(76,3),(78,4),(81,2),(85,3),(88,2),(90,4),(91,3)]
private def case_2_4_3_5_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,5)]
private def case_2_4_3_5_bounds : List (Nat × Nat) := [(13,16),(17,14),(19,13),(23,12),(29,10),(31,10),(37,9),(41,10),(43,9),(47,10),(53,9),(59,6),(61,7),(67,6),(71,6),(73,6)]
private theorem case_2_4_3_5_small : WheelWeightedCover.mass case_2_4_3_5_weights < 256 := by decide
private theorem case_2_4_3_5_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (13,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 13 16 256
    1271997973108369215284877003019 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (17,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 17 14 256
    2727607205066648434781341005372388476679 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (19,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 19 13 256
    268654301818403006306436795060410627990030599 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (23,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 23 12 256
    674965346908318566211111014873939910595062001969072389 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (29,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 29 10 256
    242957933170937440423647713126988897543575809504653137291413358119429 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (31,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 31 10 256
    17689419055382006948497293384384405836751965878897761787730922222607665664 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (37,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 37 9 256
    2987825023028159048761967105341700603799668322327407707817892793629477873034930409375749 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (41,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 41 10 256
    14951910400268905162822424643090092404566411231123089941798914847040047051519204535403178296216064 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (43,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 43 9 256
    1259867097476019189684583329812950668447153851595175383974026979333880326533310782204678903208819688454 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (47,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 47 10 256
    3006162387134065744718013156964872983869433448820855382838386520621400067482561384791034885420909217572070623744 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (53,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 53 9 256
    2644224111576037708896342422544443282283641444137712158514199243830210165458663739693075577102055393192289356346064491643904 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 59 6 256
    238914813066145770673635541773833098731628026281178582089681959680306912868061327167980179828420438655423780832789797103671575792560242033664 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 61 7 256
    238914813066145770673635541773833098731628026281178582089681959331126708106676094551640490039591741126219042362375672099217003604890813334534 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 67 6 256
    314250293364041819698399758799468116458017099365612981212364869584408510985170705808744719401114262166647474716098649582989100272502726326197568443253764 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 71 6 256
    18869813023890465984097342831090865690180736675489742260281457486992216546693129979136718674867136867230232706233334132185849640545127146227774806932949677114998367716864 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_5_weights (73,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_5_weights 73 6 256
    494679672759232958586989139382125470935952878939099169570386393643281442429610427470611938841160957116062573084738512012834911510980248933887542105617843018767362550090957824 (by decide) case_2_4_3_5_small (by decide) (by decide)
private theorem case_2_4_3_5_checked : WheelWeightedCover.valid
    case_2_4_3_5_weights case_2_4_3_5_fixed case_2_4_3_5_bounds := by
  have caps : case_2_4_3_5_bounds.all (WheelWeightedCover.commonBound case_2_4_3_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_5_weights case_2_4_3_5_fixed case_2_4_3_5_bounds a case_2_4_3_5_checked
  intro z membership
  simp only [case_2_4_3_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_5

private def case_2_4_3_6_weights : WheelWeightedCover.Points := [(1,1),(7,2),(12,3),(13,3),(15,3),(16,2),(18,3),(21,4),(22,2),(25,3),(27,4),(30,4),(33,5),(36,4),(37,4),(40,4),(42,3),(43,5),(46,3),(48,5),(51,5),(55,4),(57,5),(58,4),(60,4),(63,5),(67,4),(70,3),(75,3),(76,2),(78,3),(81,3),(82,2),(85,2),(88,2),(90,2),(91,2),(93,2)]
private def case_2_4_3_6_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,6)]
private def case_2_4_3_6_bounds : List (Nat × Nat) := [(13,13),(17,11),(19,11),(23,10),(29,7),(31,8),(37,8),(41,7),(43,7),(47,7),(53,6),(59,5),(61,6),(67,6),(71,5),(73,5)]
private theorem case_2_4_3_6_small : WheelWeightedCover.mass case_2_4_3_6_weights < 128 := by decide
private theorem case_2_4_3_6_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (13,13) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 13 13 128
    253129533953237823005017224 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (17,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 17 11 128
    57239203261635491174996356733452807 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 19 11 128
    857362646944804404631352554506313450119 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 23 10 128
    93134935638331325020345084645509174923228218115 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 29 7 128
    506900629489803699817655587269983294810022550435710053188484 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 31 8 128
    6659358442821572533590678289053797254176811630735218212610327298 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 37 8 128
    28948049916327600057775810101239399424909607830745916066901945130591358845444 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 41 7 128
    13598688758999543697289113873288087693154373360061089902863023930953689043218418713090 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 43 7 128
    159151237040349832089516747375510274304451322997904120944703322910403822403293079658332293 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 47 7 128
    42720812295332909131116144234625061643959500199880540394971115748480321588110823705498469779112704 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 53 6 128
    1467839814179509562891649574174411112734633436808164571333889158675082757422995473389532205222499576356864128 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (59,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 59 5 128
    667511908701516909421702983704662262308827985715945337673077138812972804750963464132167607262965779000858193607841458160256 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 61 6 128
    10831408504568134562137602109792625378810891153672499441213934988567329289058704490158316151290849984184521688054457652752760960 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (67,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 67 6 128
    28392148499205648730217523383227286915814494462739515402245152119374787549202913793024891587326752670770589268568022141080410737606788 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 71 5 128
    9590017643735893862875092812755426548561017636784454582455571941275480995110616742151856348985437187760877780527657681883138341945398202869796044928 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_6_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_6_weights 73 5 128
    9590017643735893862875092812755426548561017636784454582455571941275480995110616742151856348985437187715205832753136746705532255362952911992505024640 (by decide) case_2_4_3_6_small (by decide) (by decide)
private theorem case_2_4_3_6_checked : WheelWeightedCover.valid
    case_2_4_3_6_weights case_2_4_3_6_fixed case_2_4_3_6_bounds := by
  have caps : case_2_4_3_6_bounds.all (WheelWeightedCover.commonBound case_2_4_3_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_6_weights case_2_4_3_6_fixed case_2_4_3_6_bounds a case_2_4_3_6_checked
  intro z membership
  simp only [case_2_4_3_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_6

private def case_2_4_3_7_weights : WheelWeightedCover.Points := [(1,2),(6,3),(12,2),(13,3),(15,3),(16,3),(21,3),(22,4),(25,1),(27,3),(28,4),(30,3),(33,3),(36,4),(37,4),(42,4),(43,5),(46,5),(48,5),(55,4),(57,3),(58,5),(60,4),(61,5),(63,3),(67,4),(70,5),(72,3),(75,3),(76,4),(78,2),(81,2),(82,2),(85,3),(88,2),(90,2),(91,3),(93,1)]
private def case_2_4_3_7_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,7)]
private def case_2_4_3_7_bounds : List (Nat × Nat) := [(13,14),(17,10),(19,9),(23,9),(29,8),(31,8),(37,8),(41,7),(43,8),(47,7),(53,7),(59,6),(61,7),(67,5),(71,5),(73,5)]
private theorem case_2_4_3_7_small : WheelWeightedCover.mass case_2_4_3_7_weights < 128 := by decide
private theorem case_2_4_3_7_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 13 14 128
    98387093535255341335511688 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 17 10 128
    52046901432605697975208484043636995 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 19 9 128
    601491611671071028905881136631111566215 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (23,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 23 9 128
    161464429556476024035776219801634215118436926469 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (29,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 29 8 128
    707767789238214489178593610181607818610713867861041552098181 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 31 8 128
    13254633898615791042242362025717172858259844374766653101307904641 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 37 8 128
    29117667234544679849796004928562332105322622657456277920035212574911520375428 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (41,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 41 7 128
    3885343371647255755191965114544664320573280949665100144825950655385756947637011038978 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (43,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 43 8 128
    222800840506662463451004138662105287241277168806101055449171536139217548756927397587091717 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (47,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 47 7 128
    51265281952047407662362856893458348265322893815464448375420455127650090481773041452075954221351808 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (53,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 53 7 128
    699962951691779910455744571960098915123297557938774547863768946218517568918975275791990598952474968320 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 59 6 128
    830193651020990682730911674982980898654423571146159691610464321342893325415546297898125081988391560282014077862286433796864 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (61,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 61 7 128
    10831571186310454035910911318483903697447236749257929656009530223696625541887202160092788332494552181145149054511025662371873029 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 67 5 128
    17037026350808298316991049167151514185131814611517876181136564102537376241207289774171687736356479199789651780804928947356622833844484 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 71 5 128
    15983358674783034597622455542021417916259930557189584816735274172949021207625479894746935252441579499488562194541322751571416699045568503243266327168 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_7_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_7_weights 73 5 128
    157138732537689592795230727903266780724315078140624299480014720942787371248632004114291711366895841122742026561545225426392004506008310817874793048621312 (by decide) case_2_4_3_7_small (by decide) (by decide)
private theorem case_2_4_3_7_checked : WheelWeightedCover.valid
    case_2_4_3_7_weights case_2_4_3_7_fixed case_2_4_3_7_bounds := by
  have caps : case_2_4_3_7_bounds.all (WheelWeightedCover.commonBound case_2_4_3_7_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_7_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_7 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 7) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_7_weights case_2_4_3_7_fixed case_2_4_3_7_bounds a case_2_4_3_7_checked
  intro z membership
  simp only [case_2_4_3_7_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_7

private def case_2_4_3_8_weights : WheelWeightedCover.Points := [(1,1),(6,1),(7,1),(12,1),(13,1),(15,1),(16,1),(18,1),(21,1),(22,1),(25,1),(27,1),(28,1),(33,1),(36,1),(37,1),(40,1),(42,1),(43,1),(46,1),(48,1),(51,1),(55,1),(57,1),(58,1),(60,1),(61,1),(67,1),(70,1),(72,1),(75,1),(76,1),(78,1),(81,1),(82,1),(88,1),(90,1),(91,1),(93,1)]
private def case_2_4_3_8_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,8)]
private def case_2_4_3_8_bounds : List (Nat × Nat) := [(13,4),(17,4),(19,3),(23,3),(29,2),(31,2),(37,2),(41,2),(43,2),(47,2),(53,2),(59,2),(61,2),(67,2),(71,2),(73,2)]
private theorem case_2_4_3_8_small : WheelWeightedCover.mass case_2_4_3_8_weights < 64 := by decide
private theorem case_2_4_3_8_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (13,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 13 4 64
    19040553272460440518851 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (17,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 17 4 64
    238961727193231743219799695489 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (19,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 19 3 64
    988850449762418703415655566684290 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (23,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 23 3 64
    11145618612702287581414597694954066419905 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (29,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 29 2 64
    754227638622941592432676592414547889221981815967873 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (31,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 31 2 64
    1581146191506618591234883961884418168652303842622312513 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (37,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 37 2 64
    106958599696433397767952265243448956581718993785342101001349632129 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (41,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 41 2 64
    3533707716514011301688133608483662331629604862595432544363923099420201089 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (43,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 43 2 64
    7238800469588519707727842851608780802038349015255720256220558112181163659329 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (47,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 47 2 64
    242864187991625428730352332343945021524005016580491173164758887038995786398953373824 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (53,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 53 2 64
    130370799930060795480827412045593601166867970985949201018814525520967115184091414398672834624 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 59 2 64
    582335820217084248556789426245501690059873244538905728310238308088204075775958317288797750299189017841792 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (61,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 61 2 64
    2349124918594050312138037386215582529065742422127147671180244136886823275466188589022693470725371109922832449 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 67 2 64
    152655850216119376897064795580733152281109425552259613117788684389935470877824293734315257108067478676122632257 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 71 2 64
    2707695577164370761597253941498295088249438480978019472193398340341005401283103638433728235640371867088864990717332792325177472 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_8_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_8_weights 73 2 64
    11093386472060423809075253990513833108833997739984244320154111720798826236623785595798331347207660368853995752502914336321511362624 (by decide) case_2_4_3_8_small (by decide) (by decide)
private theorem case_2_4_3_8_checked : WheelWeightedCover.valid
    case_2_4_3_8_weights case_2_4_3_8_fixed case_2_4_3_8_bounds := by
  have caps : case_2_4_3_8_bounds.all (WheelWeightedCover.commonBound case_2_4_3_8_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_8_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_8 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 8) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_8_weights case_2_4_3_8_fixed case_2_4_3_8_bounds a case_2_4_3_8_checked
  intro z membership
  simp only [case_2_4_3_8_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_8

private def case_2_4_3_9_weights : WheelWeightedCover.Points := [(7,1),(12,1),(13,1),(15,1),(16,2),(18,1),(21,1),(22,1),(25,2),(27,1),(28,2),(30,1),(36,2),(37,2),(40,2),(43,2),(46,2),(48,2),(51,2),(55,2),(57,1),(58,2),(60,2),(61,2),(63,1),(67,2),(70,2),(72,1),(76,2),(78,1),(81,1),(82,1),(85,1),(88,1),(90,1),(91,1),(93,1)]
private def case_2_4_3_9_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,9)]
private def case_2_4_3_9_bounds : List (Nat × Nat) := [(13,6),(17,5),(19,5),(23,4),(29,3),(31,4),(37,3),(41,3),(43,3),(47,3),(53,3),(59,2),(61,3),(67,2),(71,2),(73,2)]
private theorem case_2_4_3_9_small : WheelWeightedCover.mass case_2_4_3_9_weights < 64 := by decide
private theorem case_2_4_3_9_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (13,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 13 6 64
    28706683481755395317955 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (17,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 17 5 64
    318209544271773992348180824131 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (19,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 19 5 64
    999070863988484728068116369391747 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (23,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 23 4 64
    11231997673541811033315394455537818288322 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (29,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 29 3 64
    1134310835434446777522423687929839021167810183962754 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (31,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 31 4 64
    4670462507940028744499610838599639103416952832250609729 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (37,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 37 3 64
    212270891368055949784814976660283709359184372917210138437206155266 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (41,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 41 3 64
    5300561628210745903147378944957973139264517779983675591305719451327143937 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (43,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 43 3 64
    7240567323498597044238074424620255899489316304827924379705407176959702077442 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (47,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 47 3 64
    364281449688852152864561797294250948472999355564736903007190309353588189933856620672 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (53,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 53 3 64
    260741599860121576485876384261104747112149425201746750665077446831003045891355903965182042112 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (59,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 59 2 64
    1155712661465457280271349083354255591852595356140075082175992404000680233825183599822538940411236864499840 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 61 3 64
    4698240878209131913059232542662028310343217693147068711241400771193393188755939503024518637554246006043840514 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (67,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 67 2 64
    615961658510136997476942914313675662872185356684976016192575200904541683797297166582272097576230610745212564668418 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (71,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 71 2 64
    5415391154329357179541317587755313325283599476152606567524630552178977142189743130046808179524822813623927847697100883670073408 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_9_weights (73,2) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_9_weights 73 2 64
    11096094167637588795493198054160090127071031900979418907249442953010664208364692235289944427151544819800511477269146753214649466880 (by decide) case_2_4_3_9_small (by decide) (by decide)
private theorem case_2_4_3_9_checked : WheelWeightedCover.valid
    case_2_4_3_9_weights case_2_4_3_9_fixed case_2_4_3_9_bounds := by
  have caps : case_2_4_3_9_bounds.all (WheelWeightedCover.commonBound case_2_4_3_9_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_9_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_9 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 9) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_9_weights case_2_4_3_9_fixed case_2_4_3_9_bounds a case_2_4_3_9_checked
  intro z membership
  simp only [case_2_4_3_9_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_9

private def case_2_4_3_10_weights : WheelWeightedCover.Points := [(1,1),(6,1),(7,1),(12,2),(13,2),(15,2),(16,3),(18,2),(22,2),(25,3),(27,3),(28,3),(30,3),(33,3),(36,3),(37,3),(40,4),(42,4),(46,3),(48,4),(51,4),(55,3),(57,3),(58,3),(60,4),(61,3),(63,3),(67,3),(70,3),(72,3),(75,3),(78,3),(81,1),(82,2),(85,2),(88,2),(90,3),(91,1),(93,2)]
private def case_2_4_3_10_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,3),(11,10)]
private def case_2_4_3_10_bounds : List (Nat × Nat) := [(13,12),(17,9),(19,9),(23,7),(29,6),(31,6),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,5),(67,4),(71,4),(73,4)]
private theorem case_2_4_3_10_small : WheelWeightedCover.mass case_2_4_3_10_weights < 128 := by decide
private theorem case_2_4_3_10_cap13 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 13 12 128
    233029979769037488430154758 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap17 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 17 9 128
    46813717851615384070737176089952646 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap19 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (19,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 19 9 128
    685897468028344092681104914246025724419 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap23 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (23,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 23 7 128
    69578390528449641011717798692664535540402602755 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap29 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (29,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 29 6 128
    606543489551034237240717808598881656885714163614907822572291 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap31 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (31,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 31 6 128
    9937912206085205124533668404262236414494504110842504035705078274 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap37 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 37 6 128
    21880654755464425240268176991170330256542211636401855343757989976783936553475 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap41 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 41 6 128
    9713350040861280966326429615407002286092743394344639153938388084214541078694448857730 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap43 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 43 6 128
    190979923932500404696158286903612234117802840047854971683303241404791720453143403446698112 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap47 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 47 6 128
    42720274549663843956082139853106643217021197092840960767115343957241848151710012877765465253872256 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap53 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 53 6 128
    1174271851348734002954170263402388594806902451011249799627570271159655370154228275032507277715775944285798528 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap59 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 59 6 128
    499665587821855164737146982190826352710858844644812005763710376291646693453355046983318144233024325399346497853584704586368 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap61 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (61,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 61 5 128
    10831240658247254900392917553791111542901293184531428307882052369494242723505694078638704043069054562614367109513646093730103427 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap67 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 67 4 128
    17036333183054240050077019045611713721413800956305467500491423355137411714983985764414283428253407416724331740421042614702750547574915 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap71 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (71,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 71 4 128
    9590016119444598173079194932051224048112194792403573333631620751779845049305808159187340430689194561903444163439961981677139901850775543673417368064 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_cap73 : WheelWeightedCover.commonBound
    case_2_4_3_10_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_3_10_weights 73 4 128
    157132339195134254358806184642656810530446930404859513468531617289366202072473684442556151772074088737804418611721371982677889421377353248793259122147456 (by decide) case_2_4_3_10_small (by decide) (by decide)
private theorem case_2_4_3_10_checked : WheelWeightedCover.valid
    case_2_4_3_10_weights case_2_4_3_10_fixed case_2_4_3_10_bounds := by
  have caps : case_2_4_3_10_bounds.all (WheelWeightedCover.commonBound case_2_4_3_10_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_3_10_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_3_10 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 3) (h11 : a 11 % 11 = 10) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_3_10_weights case_2_4_3_10_fixed case_2_4_3_10_bounds a case_2_4_3_10_checked
  intro z membership
  simp only [case_2_4_3_10_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl <;> assumption
#print axioms case_2_4_3_10

private def case_2_4_4_weights : WheelWeightedCover.Points := [(1,1),(3,2),(6,1),(7,2),(10,1),(12,1),(13,2),(15,2),(16,1),(21,2),(22,1),(27,2),(28,2),(30,2),(31,3),(33,3),(36,2),(37,3),(40,2),(42,3),(43,3),(45,3),(48,3),(51,3),(52,2),(55,2),(57,3),(58,2),(61,2),(63,3),(66,2),(70,1),(72,2),(73,2),(75,2),(76,1),(78,1),(82,1),(85,1),(87,2),(90,1),(91,1),(93,2)]
private def case_2_4_4_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,4)]
private def case_2_4_4_bounds : List (Nat × Nat) := [(11,9),(13,8),(17,7),(19,6),(23,5),(29,5),(31,5),(37,4),(41,5),(43,4),(47,4),(53,4),(59,4),(61,3),(67,3),(71,3),(73,3)]
private theorem case_2_4_4_small : WheelWeightedCover.mass case_2_4_4_weights < 128 := by decide
private theorem case_2_4_4_cap11 : WheelWeightedCover.commonBound
    case_2_4_4_weights (11,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 11 9 128
    10699693121048338858760 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap13 : WheelWeightedCover.commonBound
    case_2_4_4_weights (13,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 13 8 128
    97777852699173622602892166 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap17 : WheelWeightedCover.commonBound
    case_2_4_4_weights (17,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 17 7 128
    20933675081173180310198396532113796 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap19 : WheelWeightedCover.commonBound
    case_2_4_4_weights (19,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 19 6 128
    429356424269608629245283615644087042436 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap23 : WheelWeightedCover.commonBound
    case_2_4_4_weights (23,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 23 5 128
    114722035124698091935985214573798281819784790528 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap29 : WheelWeightedCover.commonBound
    case_2_4_4_weights (29,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 29 5 128
    504534312326113521301009661207193193025912240561479659602308 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap31 : WheelWeightedCover.commonBound
    case_2_4_4_weights (31,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 31 5 128
    6595178191559541041932793018754954289489134178275927812839883269 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap37 : WheelWeightedCover.commonBound
    case_2_4_4_weights (37,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 37 4 128
    29061114325602749706703267498870712481937038865354160769159232549276235088259 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap41 : WheelWeightedCover.commonBound
    case_2_4_4_weights (41,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 41 5 128
    3885341504329757827822839790464544225894978660251641543066666768409230885267607437825 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap43 : WheelWeightedCover.commonBound
    case_2_4_4_weights (43,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 43 4 128
    127318649038584093069242438199186025200362196396632584431249291619641171430461751018176899 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap47 : WheelWeightedCover.commonBound
    case_2_4_4_weights (47,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 47 4 128
    17288682944976450471324060095410197554633067295521836254765001168400922347997472480041960950727168 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap53 : WheelWeightedCover.commonBound
    case_2_4_4_weights (53,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 53 4 128
    76034066537255190172362551076090893778116333578099797545451388405737885308016954599887977906070064097730265216 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap59 : WheelWeightedCover.commonBound
    case_2_4_4_weights (59,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 59 4 128
    334401516820355482004895637080722800847342754102232092054993169252535466568747593260134789356859095110366624377061012177024 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap61 : WheelWeightedCover.commonBound
    case_2_4_4_weights (61,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 61 3 128
    334401516820355482004895637080722800847342754102231208658211760303384750440244033527218516732396328546671922782052693360770 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap67 : WheelWeightedCover.commonBound
    case_2_4_4_weights (67,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 67 3 128
    23817068353694215025738460321900965507737802027053339424507616940201559988577002245289658289019820926332401723054922948955786999046745358464 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap71 : WheelWeightedCover.commonBound
    case_2_4_4_weights (71,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 71 3 128
    3196670539340644398628970589046662618987530005826732485533116151163997600752999983580195694814413726138804704734893734247497894183151439160052580736 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_cap73 : WheelWeightedCover.commonBound
    case_2_4_4_weights (73,3) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_4_weights 73 3 128
    104751696123215880484820699269072219533551533003383899995950856895227445482550338756248223150123747442554467026243483839301151099572558454940108813533314 (by decide) case_2_4_4_small (by decide) (by decide)
private theorem case_2_4_4_checked : WheelWeightedCover.valid
    case_2_4_4_weights case_2_4_4_fixed case_2_4_4_bounds := by
  have caps : case_2_4_4_bounds.all (WheelWeightedCover.commonBound case_2_4_4_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_4_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_4 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 4) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_4_weights case_2_4_4_fixed case_2_4_4_bounds a case_2_4_4_checked
  intro z membership
  simp only [case_2_4_4_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_4

private def case_2_4_5_weights : WheelWeightedCover.Points := [(1,2),(3,2),(6,3),(7,2),(10,3),(13,3),(15,2),(16,3),(18,3),(21,3),(22,4),(25,3),(27,3),(28,4),(30,4),(31,4),(36,5),(37,4),(42,2),(43,5),(45,4),(46,5),(48,5),(51,5),(52,5),(55,3),(57,5),(58,4),(60,5),(63,4),(66,5),(67,3),(70,2),(72,4),(73,2),(76,2),(78,4),(81,3),(85,2),(87,3),(88,2),(90,3),(91,1),(93,2)]
private def case_2_4_5_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,5)]
private def case_2_4_5_bounds : List (Nat × Nat) := [(11,16),(13,14),(17,10),(19,11),(23,10),(29,9),(31,8),(37,8),(41,8),(43,7),(47,8),(53,8),(59,7),(61,6),(67,5),(71,6),(73,5)]
private theorem case_2_4_5_small : WheelWeightedCover.mass case_2_4_5_weights < 256 := by decide
private theorem case_2_4_5_cap11 : WheelWeightedCover.commonBound
    case_2_4_5_weights (11,16) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 11 16 256
    19371424881694106132155662 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap13 : WheelWeightedCover.commonBound
    case_2_4_5_weights (13,14) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 13 14 256
    874616783867122406060089608717 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap17 : WheelWeightedCover.commonBound
    case_2_4_5_weights (17,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 17 10 256
    2051045731707489521211201667273033648647 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap19 : WheelWeightedCover.commonBound
    case_2_4_5_weights (19,11) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 19 11 256
    156978050007204216156980264227369119008622087 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap23 : WheelWeightedCover.commonBound
    case_2_4_5_weights (23,10) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 23 10 256
    865410679495963899926746489657344993166675627924260357 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap29 : WheelWeightedCover.commonBound
    case_2_4_5_weights (29,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 29 9 256
    243167320412127690353275660525706852925828072716447290253203439421447 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap31 : WheelWeightedCover.commonBound
    case_2_4_5_weights (31,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 31 8 256
    7108988196896285919745520441124547015086976392693493041124740459134977542 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap37 : WheelWeightedCover.commonBound
    case_2_4_5_weights (37,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 37 8 256
    3489033389724780754817921263589106267790276041952710456915714334824911120505876936524292 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap41 : WheelWeightedCover.commonBound
    case_2_4_5_weights (41,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 41 8 256
    6407962128771219934496702684213458012645051145563580657144701481604854188165368546868778666099712 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap43 : WheelWeightedCover.commonBound
    case_2_4_5_weights (43,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 43 7 256
    559936185642740532884416429010260332550785088761709466289574438974258151394843149562990932745693562117 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap47 : WheelWeightedCover.commonBound
    case_2_4_5_weights (47,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 47 8 256
    4217991939624663562495914238357691023446811999260925280887099944418840594444865564701710558603126007449906054912 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap53 : WheelWeightedCover.commonBound
    case_2_4_5_weights (53,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 53 8 256
    849456920092482496164039308037109600893786484654596712493820898000615355854023182846176128491728782175531910041351710910382592 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap59 : WheelWeightedCover.commonBound
    case_2_4_5_weights (59,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 59 7 256
    191466772626488099332128415876474244184434791592024615687004442016574754713217947419558980194402336479074868721297841000860592551453702227712 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap61 : WheelWeightedCover.commonBound
    case_2_4_5_weights (61,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 61 6 256
    15608934218352587645007318277381708002987175148116447778911471787391888985264392660708057850063596300391272207495970410724549437872226671983329792 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap67 : WheelWeightedCover.commonBound
    case_2_4_5_weights (67,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 67 5 256
    4393470711980604731875714544843877263337061715664809395943751257257174106998850234915008980918130286532342859048409168793841294318692868150447690422374191071747 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap71 : WheelWeightedCover.commonBound
    case_2_4_5_weights (71,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 71 6 256
    7547925528873622597943171315433028479574998534624510317704716961548335473817108911894284233126429431584694786323378012562463134815393202218193339338520839271306340992512 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_cap73 : WheelWeightedCover.commonBound
    case_2_4_5_weights (73,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_5_weights 73 5 256
    989329153817947009864608027249904193169004971403381984166569929088550448761601285790177498529205306387822270398850880735226462102150635983510019133792380459048742583353213442 (by decide) case_2_4_5_small (by decide) (by decide)
private theorem case_2_4_5_checked : WheelWeightedCover.valid
    case_2_4_5_weights case_2_4_5_fixed case_2_4_5_bounds := by
  have caps : case_2_4_5_bounds.all (WheelWeightedCover.commonBound case_2_4_5_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_5_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_5 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 5) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_5_weights case_2_4_5_fixed case_2_4_5_bounds a case_2_4_5_checked
  intro z membership
  simp only [case_2_4_5_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_5

private def case_2_4_6_weights : WheelWeightedCover.Points := [(1,1),(3,1),(10,2),(12,1),(15,2),(16,2),(18,2),(21,2),(22,3),(25,3),(28,3),(30,3),(31,3),(33,3),(36,3),(37,3),(40,3),(42,4),(43,4),(45,4),(46,4),(51,4),(52,4),(57,4),(58,4),(60,4),(61,4),(63,3),(66,3),(67,3),(70,3),(72,3),(73,3),(75,3),(78,3),(81,3),(82,2),(85,2),(87,2),(88,2),(91,1),(93,2)]
private def case_2_4_6_fixed : List (Nat × Nat) := [(3,2),(5,4),(7,6)]
private def case_2_4_6_bounds : List (Nat × Nat) := [(11,12),(13,12),(17,9),(19,8),(23,8),(29,7),(31,7),(37,6),(41,6),(43,6),(47,6),(53,6),(59,6),(61,4),(67,4),(71,5),(73,4)]
private theorem case_2_4_6_small : WheelWeightedCover.mass case_2_4_6_weights < 128 := by decide
private theorem case_2_4_6_cap11 : WheelWeightedCover.commonBound
    case_2_4_6_weights (11,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 11 12 128
    11899021418397597566475 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap13 : WheelWeightedCover.commonBound
    case_2_4_6_weights (13,12) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 13 12 128
    155661088857248356957848456 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap17 : WheelWeightedCover.commonBound
    case_2_4_6_weights (17,9) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 17 9 128
    41742798538656909210691087146025862 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap19 : WheelWeightedCover.commonBound
    case_2_4_6_weights (19,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 19 8 128
    683914010940383663950949109859637920388 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap23 : WheelWeightedCover.commonBound
    case_2_4_6_weights (23,8) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 23 8 128
    183589556728833961384497337568677308014251787012 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap29 : WheelWeightedCover.commonBound
    case_2_4_6_weights (29,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 29 7 128
    704604814237521945888773562386652537776230048825836472222470 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap31 : WheelWeightedCover.commonBound
    case_2_4_6_weights (31,7) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 31 7 128
    11583113899472319484758406491852226004355384574647583016463942149 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap37 : WheelWeightedCover.commonBound
    case_2_4_6_weights (37,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 37 6 128
    43591671488093124196358229239651220597004701188563129151893619789076547764739 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap41 : WheelWeightedCover.commonBound
    case_2_4_6_weights (41,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 41 6 128
    11656018933087010118757605271340014217633848720003454720619252274030883330508718146178 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap43 : WheelWeightedCover.commonBound
    case_2_4_6_weights (43,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 43 6 128
    190977981500750377725111572479440117290285369094899136367423189574017763754217990969721220 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap47 : WheelWeightedCover.commonBound
    case_2_4_6_weights (47,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 47 6 128
    51531225146911493383826003540442506233360339480970264639671339390657632151719944950265335771037824 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap53 : WheelWeightedCover.commonBound
    case_2_4_6_weights (53,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 53 6 128
    151480996588946686006249335440653485124437688616591176823116312478887699819459319556416526517736609905953996928 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap59 : WheelWeightedCover.commonBound
    case_2_4_6_weights (59,6) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 59 6 128
    666220468546573897127816093062783312908619291679400188606197904249309033780935979696012467757434135224818686282800035857024 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap61 : WheelWeightedCover.commonBound
    case_2_4_6_weights (61,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 61 4 128
    10831407213127979619125308222901983499861490944978462896064895488857183029131357987940105297363317738559009517289644947262193796 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap67 : WheelWeightedCover.commonBound
    case_2_4_6_weights (67,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 67 4 128
    35725594013257436816840396464496278647950897909190528436605730868034630217457678881596838048426309302105259799857970477389634855086378188931 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap71 : WheelWeightedCover.commonBound
    case_2_4_6_weights (71,5) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 71 5 128
    9590016155170175150003448694651570435589427828640749829021192882918075425917083239233304328300268204815332215862975909647385541949073007934896652800 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_cap73 : WheelWeightedCover.commonBound
    case_2_4_6_weights (73,4) :=
  WheelWeightedCover.commonBound_of_packed case_2_4_6_weights 73 4 128
    157132339195169979935783108896419410876834407637895750645027006861497340302850295717636197735971699811447330499806460099604316190364223971373888875577475 (by decide) case_2_4_6_small (by decide) (by decide)
private theorem case_2_4_6_checked : WheelWeightedCover.valid
    case_2_4_6_weights case_2_4_6_fixed case_2_4_6_bounds := by
  have caps : case_2_4_6_bounds.all (WheelWeightedCover.commonBound case_2_4_6_weights) :=
    Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap11, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap13, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap17, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap19, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap23, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap29, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap31, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap37, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap41, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap43, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap47, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap53, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap59, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap61, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap67, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap71, Bool.and_eq_true_iff.mpr ⟨case_2_4_6_cap73, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide, caps⟩, by decide⟩
theorem case_2_4_6 (a : Nat → Nat) (h3 : a 3 % 3 = 2) (h5 : a 5 % 5 = 4) (h7 : a 7 % 7 = 6) : ¬Covered a := by
  apply WheelWeightedCover.excludes case_2_4_6_weights case_2_4_6_fixed case_2_4_6_bounds a case_2_4_6_checked
  intro z membership
  simp only [case_2_4_6_fixed, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl <;> assumption
#print axioms case_2_4_6

end WheelWeighted73
