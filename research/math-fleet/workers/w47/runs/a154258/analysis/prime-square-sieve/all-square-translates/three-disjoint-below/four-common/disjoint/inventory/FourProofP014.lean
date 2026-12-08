import FourSetWitness
import FourProofP000
import FourProofP001
import FourProofP002
import FourProofP005
import FourProofP003
import FourProofP006
import FourProofP009
import FourProofP010
import FourProofP012
import FourProofP008
import FourProofP007
import FourProofP011
import FourProofP004
import FourProofP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p863017 : Nat.Prime 863017 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,3,7,11,467])
    ⟨p2,p2,p2,p3,p7,p11,p467,True.intro⟩ (by decide +kernel)

theorem p865829 : Nat.Prime 865829 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,233,929])
    ⟨p2,p2,p233,p929,True.intro⟩ (by decide +kernel)

theorem p867151 : Nat.Prime 867151 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,5,5,41,47])
    ⟨p2,p3,p3,p5,p5,p41,p47,True.intro⟩ (by decide +kernel)

theorem p877937 : Nat.Prime 877937 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,37,1483])
    ⟨p2,p2,p2,p2,p37,p1483,True.intro⟩ (by decide +kernel)

theorem p885473 : Nat.Prime 885473 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,7,59,67])
    ⟨p2,p2,p2,p2,p2,p7,p59,p67,True.intro⟩ (by decide +kernel)

theorem p887441 : Nat.Prime 887441 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,2,2,2,5,11093])
    ⟨p2,p2,p2,p2,p5,p11093,True.intro⟩ (by decide +kernel)

theorem p896803 : Nat.Prime 896803 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,137,1091])
    ⟨p2,p3,p137,p1091,True.intro⟩ (by decide +kernel)

theorem p907331 : Nat.Prime 907331 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,5,41,2213])
    ⟨p2,p5,p41,p2213,True.intro⟩ (by decide +kernel)

theorem p908153 : Nat.Prime 908153 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,7,16217])
    ⟨p2,p2,p2,p7,p16217,True.intro⟩ (by decide +kernel)

theorem p911003 : Nat.Prime 911003 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,281,1621])
    ⟨p2,p281,p1621,True.intro⟩ (by decide +kernel)

theorem p921191 : Nat.Prime 921191 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,5,92119])
    ⟨p2,p5,p92119,True.intro⟩ (by decide +kernel)

theorem p923617 : Nat.Prime 923617 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,3,3,1069])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p1069,True.intro⟩ (by decide +kernel)

theorem p926153 : Nat.Prime 926153 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,115769])
    ⟨p2,p2,p2,p115769,True.intro⟩ (by decide +kernel)

theorem p929417 : Nat.Prime 929417 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,116177])
    ⟨p2,p2,p2,p116177,True.intro⟩ (by decide +kernel)

theorem p934343 : Nat.Prime 934343 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,467171])
    ⟨p2,p467171,True.intro⟩ (by decide +kernel)

theorem p935023 : Nat.Prime 935023 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,11,31,457])
    ⟨p2,p3,p11,p31,p457,True.intro⟩ (by decide +kernel)

theorem p938881 : Nat.Prime 938881 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,2,2,2,3,3,5,163])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p163,True.intro⟩ (by decide +kernel)

theorem p940073 : Nat.Prime 940073 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,7,16787])
    ⟨p2,p2,p2,p7,p16787,True.intro⟩ (by decide +kernel)

theorem p942827 : Nat.Prime 942827 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,599,787])
    ⟨p2,p599,p787,True.intro⟩ (by decide +kernel)

theorem p946123 : Nat.Prime 946123 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,137,1151])
    ⟨p2,p3,p137,p1151,True.intro⟩ (by decide +kernel)

theorem p954497 : Nat.Prime 954497 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,7457])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7457,True.intro⟩ (by decide +kernel)

theorem p958963 : Nat.Prime 958963 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,23,6949])
    ⟨p2,p3,p23,p6949,True.intro⟩ (by decide +kernel)

theorem p966257 : Nat.Prime 966257 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,131,461])
    ⟨p2,p2,p2,p2,p131,p461,True.intro⟩ (by decide +kernel)

theorem p973529 : Nat.Prime 973529 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,73,1667])
    ⟨p2,p2,p2,p73,p1667,True.intro⟩ (by decide +kernel)

theorem p974861 : Nat.Prime 974861 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,79,617])
    ⟨p2,p2,p5,p79,p617,True.intro⟩ (by decide +kernel)

theorem p981199 : Nat.Prime 981199 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,19,19,151])
    ⟨p2,p3,p3,p19,p19,p151,True.intro⟩ (by decide +kernel)

theorem p981283 : Nat.Prime 981283 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,67,2441])
    ⟨p2,p3,p67,p2441,True.intro⟩ (by decide +kernel)

theorem p982067 : Nat.Prime 982067 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,317,1549])
    ⟨p2,p317,p1549,True.intro⟩ (by decide +kernel)

theorem p992591 : Nat.Prime 992591 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,5,99259])
    ⟨p2,p5,p99259,True.intro⟩ (by decide +kernel)

theorem p993977 : Nat.Prime 993977 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,124247])
    ⟨p2,p2,p2,p124247,True.intro⟩ (by decide +kernel)

theorem p1002077 : Nat.Prime 1002077 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,379,661])
    ⟨p2,p2,p379,p661,True.intro⟩ (by decide +kernel)

theorem p1018057 : Nat.Prime 1018057 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,13,13,251])
    ⟨p2,p2,p2,p3,p13,p13,p251,True.intro⟩ (by decide +kernel)

theorem p1018859 : Nat.Prime 1018859 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,509429])
    ⟨p2,p509429,True.intro⟩ (by decide +kernel)

theorem p1021019 : Nat.Prime 1021019 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,61,8369])
    ⟨p2,p61,p8369,True.intro⟩ (by decide +kernel)

theorem p1026167 : Nat.Prime 1026167 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,513083])
    ⟨p2,p513083,True.intro⟩ (by decide +kernel)

theorem p1038337 : Nat.Prime 1038337 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,2,2,2,2,2,3,13,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p13,p13,True.intro⟩ (by decide +kernel)

theorem p1042439 : Nat.Prime 1042439 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,37,14087])
    ⟨p2,p37,p14087,True.intro⟩ (by decide +kernel)

theorem p1057781 : Nat.Prime 1057781 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,52889])
    ⟨p2,p2,p5,p52889,True.intro⟩ (by decide +kernel)

theorem p1061033 : Nat.Prime 1061033 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,18947])
    ⟨p2,p2,p2,p7,p18947,True.intro⟩ (by decide +kernel)

theorem p1062947 : Nat.Prime 1062947 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,233,2281])
    ⟨p2,p233,p2281,True.intro⟩ (by decide +kernel)

theorem p1064333 : Nat.Prime 1064333 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,266083])
    ⟨p2,p2,p266083,True.intro⟩ (by decide +kernel)

theorem p1067083 : Nat.Prime 1067083 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,31,5737])
    ⟨p2,p3,p31,p5737,True.intro⟩ (by decide +kernel)

theorem p1079081 : Nat.Prime 1079081 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,53,509])
    ⟨p2,p2,p2,p5,p53,p509,True.intro⟩ (by decide +kernel)

theorem p1079251 : Nat.Prime 1079251 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,5,5,1439])
    ⟨p2,p3,p5,p5,p5,p1439,True.intro⟩ (by decide +kernel)

theorem p1100387 : Nat.Prime 1100387 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,53,1483])
    ⟨p2,p7,p53,p1483,True.intro⟩ (by decide +kernel)

theorem p1104599 : Nat.Prime 1104599 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,11,23,37,59])
    ⟨p2,p11,p23,p37,p59,True.intro⟩ (by decide +kernel)

theorem p1109399 : Nat.Prime 1109399 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,554699])
    ⟨p2,p554699,True.intro⟩ (by decide +kernel)

theorem p1111703 : Nat.Prime 1111703 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,37,83,181])
    ⟨p2,p37,p83,p181,True.intro⟩ (by decide +kernel)

theorem p1120607 : Nat.Prime 1120607 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,17,23,1433])
    ⟨p2,p17,p23,p1433,True.intro⟩ (by decide +kernel)

theorem p1125209 : Nat.Prime 1125209 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,71,283])
    ⟨p2,p2,p2,p7,p71,p283,True.intro⟩ (by decide +kernel)

theorem p1125713 : Nat.Prime 1125713 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,7,19,23,23])
    ⟨p2,p2,p2,p2,p7,p19,p23,p23,True.intro⟩ (by decide +kernel)

theorem p1126843 : Nat.Prime 1126843 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,109,1723])
    ⟨p2,p3,p109,p1723,True.intro⟩ (by decide +kernel)

theorem p1129963 : Nat.Prime 1129963 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,83,2269])
    ⟨p2,p3,p83,p2269,True.intro⟩ (by decide +kernel)

theorem p1142759 : Nat.Prime 1142759 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,47,12157])
    ⟨p2,p47,p12157,True.intro⟩ (by decide +kernel)

theorem p1181563 : Nat.Prime 1181563 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,196927])
    ⟨p2,p3,p196927,True.intro⟩ (by decide +kernel)

theorem p1190279 : Nat.Prime 1190279 :=
  prime_packet (g:=17) (width:=22) (qs:=[2,595139])
    ⟨p2,p595139,True.intro⟩ (by decide +kernel)

theorem p1194593 : Nat.Prime 1194593 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,2,7,5333])
    ⟨p2,p2,p2,p2,p2,p7,p5333,True.intro⟩ (by decide +kernel)

theorem p1199699 : Nat.Prime 1199699 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,19,131,241])
    ⟨p2,p19,p131,p241,True.intro⟩ (by decide +kernel)

theorem p1203343 : Nat.Prime 1203343 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,7,7,4093])
    ⟨p2,p3,p7,p7,p4093,True.intro⟩ (by decide +kernel)

theorem p1216603 : Nat.Prime 1216603 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,67589])
    ⟨p2,p3,p3,p67589,True.intro⟩ (by decide +kernel)

theorem p1229873 : Nat.Prime 1229873 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,7,79,139])
    ⟨p2,p2,p2,p2,p7,p79,p139,True.intro⟩ (by decide +kernel)

theorem p1247627 : Nat.Prime 1247627 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,31,20123])
    ⟨p2,p31,p20123,True.intro⟩ (by decide +kernel)

theorem p1261121 : Nat.Prime 1261121 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,5,7,563])
    ⟨p2,p2,p2,p2,p2,p2,p5,p7,p563,True.intro⟩ (by decide +kernel)

theorem p1274633 : Nat.Prime 1274633 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,283,563])
    ⟨p2,p2,p2,p283,p563,True.intro⟩ (by decide +kernel)

theorem p1275203 : Nat.Prime 1275203 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,637601])
    ⟨p2,p637601,True.intro⟩ (by decide +kernel)

theorem p1294621 : Nat.Prime 1294621 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,21577])
    ⟨p2,p2,p3,p5,p21577,True.intro⟩ (by decide +kernel)

theorem p1302179 : Nat.Prime 1302179 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,37,17597])
    ⟨p2,p37,p17597,True.intro⟩ (by decide +kernel)

theorem p1303867 : Nat.Prime 1303867 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,17,4261])
    ⟨p2,p3,p3,p17,p4261,True.intro⟩ (by decide +kernel)

theorem p1307591 : Nat.Prime 1307591 :=
  prime_packet (g:=19) (width:=22) (qs:=[2,5,229,571])
    ⟨p2,p5,p229,p571,True.intro⟩ (by decide +kernel)

theorem p1310579 : Nat.Prime 1310579 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,655289])
    ⟨p2,p655289,True.intro⟩ (by decide +kernel)

theorem p1313813 : Nat.Prime 1313813 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,19,59,293])
    ⟨p2,p2,p19,p59,p293,True.intro⟩ (by decide +kernel)

theorem p1318663 : Nat.Prime 1318663 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,3,73259])
    ⟨p2,p3,p3,p73259,True.intro⟩ (by decide +kernel)

theorem p1324651 : Nat.Prime 1324651 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,5,8831])
    ⟨p2,p3,p5,p5,p8831,True.intro⟩ (by decide +kernel)

theorem p1329407 : Nat.Prime 1329407 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,13,51131])
    ⟨p2,p13,p51131,True.intro⟩ (by decide +kernel)

theorem p1337647 : Nat.Prime 1337647 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,222941])
    ⟨p2,p3,p222941,True.intro⟩ (by decide +kernel)

theorem p1352419 : Nat.Prime 1352419 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,17,13259])
    ⟨p2,p3,p17,p13259,True.intro⟩ (by decide +kernel)

theorem p1365913 : Nat.Prime 1365913 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,3,61,311])
    ⟨p2,p2,p2,p3,p3,p61,p311,True.intro⟩ (by decide +kernel)

theorem p1371217 : Nat.Prime 1371217 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,7,7,11,53])
    ⟨p2,p2,p2,p2,p3,p7,p7,p11,p53,True.intro⟩ (by decide +kernel)

theorem p1394753 : Nat.Prime 1394753 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,19,31,37])
    ⟨p2,p2,p2,p2,p2,p2,p19,p31,p37,True.intro⟩ (by decide +kernel)

theorem p1394977 : Nat.Prime 1394977 :=
  prime_packet (g:=15) (width:=22) (qs:=[2,2,2,2,2,3,11,1321])
    ⟨p2,p2,p2,p2,p2,p3,p11,p1321,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
