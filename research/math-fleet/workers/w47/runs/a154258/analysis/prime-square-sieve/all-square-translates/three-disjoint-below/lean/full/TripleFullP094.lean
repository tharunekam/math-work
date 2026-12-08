import AllSquareTriples
import TripleFullP000
import TripleFullP009
import TripleFullP005
import TripleFullP071
import TripleFullP002
import TripleFullP055
import TripleFullP039
import TripleFullP066
import TripleFullP044
import TripleFullP001
import TripleFullP013
import TripleFullP004
import TripleFullP074
import TripleFullP062
import TripleFullP019
import TripleFullP063
import TripleFullP015
import TripleFullP059
import TripleFullP060
import TripleFullP036
import TripleFullP089
import TripleFullP010
import TripleFullP014
import TripleFullP049
import TripleFullP007
import TripleFullP038
import TripleFullP065
import TripleFullP028
import TripleFullP023
import TripleFullP016
import TripleFullP003
import TripleFullP054
import TripleFullP051
import TripleFullP084
import TripleFullP041
import TripleFullP048
import TripleFullP072
import TripleFullP058
import TripleFullP022
import TripleFullP057
import TripleFullP090
import TripleFullP008
import TripleFullP043
import TripleFullP067
import TripleFullP052
import TripleFullP070
import TripleFullP018
import TripleFullP047
import TripleFullP068
import TripleFullP076
import TripleFullP064

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p21891931 : Nat.Prime 21891931 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,5,97,7523])
    ⟨p2,p3,p5,p97,p7523,True.intro⟩ (by decide +kernel)

theorem p21905753 : Nat.Prime 21905753 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,11,23,79,137])
    ⟨p2,p2,p2,p11,p23,p79,p137,True.intro⟩ (by decide +kernel)

theorem p21947479 : Nat.Prime 21947479 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,7,131,3989])
    ⟨p2,p3,p7,p131,p3989,True.intro⟩ (by decide +kernel)

theorem p22058263 : Nat.Prime 22058263 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,3,3,1225459])
    ⟨p2,p3,p3,p1225459,True.intro⟩ (by decide +kernel)

theorem p22103971 : Nat.Prime 22103971 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,5,7,67,1571])
    ⟨p2,p3,p5,p7,p67,p1571,True.intro⟩ (by decide +kernel)

theorem p22123687 : Nat.Prime 22123687 :=
  prime_packet (g:=17) (width:=26) (qs:=[2,3,13,283637])
    ⟨p2,p3,p13,p283637,True.intro⟩ (by decide +kernel)

theorem p22147049 : Nat.Prime 22147049 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,2,2,7,11,157,229])
    ⟨p2,p2,p2,p7,p11,p157,p229,True.intro⟩ (by decide +kernel)

theorem p22154459 : Nat.Prime 22154459 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,131,84559])
    ⟨p2,p131,p84559,True.intro⟩ (by decide +kernel)

theorem p22189829 : Nat.Prime 22189829 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,17,47,53,131])
    ⟨p2,p2,p17,p47,p53,p131,True.intro⟩ (by decide +kernel)

theorem p22190813 : Nat.Prime 22190813 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,7,792529])
    ⟨p2,p2,p7,p792529,True.intro⟩ (by decide +kernel)

theorem p22209049 : Nat.Prime 22209049 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,2,2,3,3,173,1783])
    ⟨p2,p2,p2,p3,p3,p173,p1783,True.intro⟩ (by decide +kernel)

theorem p22222261 : Nat.Prime 22222261 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,3,3,5,123457])
    ⟨p2,p2,p3,p3,p5,p123457,True.intro⟩ (by decide +kernel)

theorem p22247123 : Nat.Prime 22247123 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,941,11821])
    ⟨p2,p941,p11821,True.intro⟩ (by decide +kernel)

theorem p22292297 : Nat.Prime 22292297 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,13,71,3019])
    ⟨p2,p2,p2,p13,p71,p3019,True.intro⟩ (by decide +kernel)

theorem p22316321 : Nat.Prime 22316321 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,2,2,2,5,13,10729])
    ⟨p2,p2,p2,p2,p2,p5,p13,p10729,True.intro⟩ (by decide +kernel)

theorem p22329301 : Nat.Prime 22329301 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,5,5,7,7,7,7,31])
    ⟨p2,p2,p3,p5,p5,p7,p7,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p22391111 : Nat.Prime 22391111 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,5,7,179,1787])
    ⟨p2,p5,p7,p179,p1787,True.intro⟩ (by decide +kernel)

theorem p22405223 : Nat.Prime 22405223 :=
  prime_packet (g:=10) (width:=26) (qs:=[2,7,1600373])
    ⟨p2,p7,p1600373,True.intro⟩ (by decide +kernel)

theorem p22452403 : Nat.Prime 22452403 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,7,534581])
    ⟨p2,p3,p7,p534581,True.intro⟩ (by decide +kernel)

theorem p22520723 : Nat.Prime 22520723 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,7,83,19381])
    ⟨p2,p7,p83,p19381,True.intro⟩ (by decide +kernel)

theorem p22555009 : Nat.Prime 22555009 :=
  prime_packet (g:=19) (width:=26) (qs:=[2,2,2,2,2,2,2,3,3,7,2797])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p2797,True.intro⟩ (by decide +kernel)

theorem p22566521 : Nat.Prime 22566521 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,2,5,564163])
    ⟨p2,p2,p2,p5,p564163,True.intro⟩ (by decide +kernel)

theorem p22632101 : Nat.Prime 22632101 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,5,17,13313])
    ⟨p2,p2,p5,p5,p17,p13313,True.intro⟩ (by decide +kernel)

theorem p22658563 : Nat.Prime 22658563 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,3,3,419603])
    ⟨p2,p3,p3,p3,p419603,True.intro⟩ (by decide +kernel)

theorem p22684721 : Nat.Prime 22684721 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,5,103,2753])
    ⟨p2,p2,p2,p2,p5,p103,p2753,True.intro⟩ (by decide +kernel)

theorem p22766143 : Nat.Prime 22766143 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,3,7,19,47,607])
    ⟨p2,p3,p7,p19,p47,p607,True.intro⟩ (by decide +kernel)

theorem p22773551 : Nat.Prime 22773551 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,5,5,455471])
    ⟨p2,p5,p5,p455471,True.intro⟩ (by decide +kernel)

theorem p22777891 : Nat.Prime 22777891 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,3,5,759263])
    ⟨p2,p3,p5,p759263,True.intro⟩ (by decide +kernel)

theorem p22783039 : Nat.Prime 22783039 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,29,127,1031])
    ⟨p2,p3,p29,p127,p1031,True.intro⟩ (by decide +kernel)

theorem p22924357 : Nat.Prime 22924357 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,7,7,13,2999])
    ⟨p2,p2,p3,p7,p7,p13,p2999,True.intro⟩ (by decide +kernel)

theorem p22924651 : Nat.Prime 22924651 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,3,5,5,7,7,3119])
    ⟨p2,p3,p5,p5,p7,p7,p3119,True.intro⟩ (by decide +kernel)

theorem p22947871 : Nat.Prime 22947871 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,5,11,69539])
    ⟨p2,p3,p5,p11,p69539,True.intro⟩ (by decide +kernel)

theorem p22955329 : Nat.Prime 22955329 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,2,2,2,3,3,11,3623])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p11,p3623,True.intro⟩ (by decide +kernel)

theorem p22991303 : Nat.Prime 22991303 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,11495651])
    ⟨p2,p11495651,True.intro⟩ (by decide +kernel)

theorem p22999583 : Nat.Prime 22999583 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,31,43,8627])
    ⟨p2,p31,p43,p8627,True.intro⟩ (by decide +kernel)

theorem p23003353 : Nat.Prime 23003353 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,3,3,3,3,3,11833])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p11833,True.intro⟩ (by decide +kernel)

theorem p23138041 : Nat.Prime 23138041 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,2,2,3,5,192817])
    ⟨p2,p2,p2,p3,p5,p192817,True.intro⟩ (by decide +kernel)

theorem p23198953 : Nat.Prime 23198953 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,3,7,7,19727])
    ⟨p2,p2,p2,p3,p7,p7,p19727,True.intro⟩ (by decide +kernel)

theorem p23212207 : Nat.Prime 23212207 :=
  prime_packet (g:=7) (width:=26) (qs:=[2,3,3,1289567])
    ⟨p2,p3,p3,p1289567,True.intro⟩ (by decide +kernel)

theorem p23246963 : Nat.Prime 23246963 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,31,71,5281])
    ⟨p2,p31,p71,p5281,True.intro⟩ (by decide +kernel)

theorem p23255747 : Nat.Prime 23255747 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,11627873])
    ⟨p2,p11627873,True.intro⟩ (by decide +kernel)

theorem p23263529 : Nat.Prime 23263529 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,37,78593])
    ⟨p2,p2,p2,p37,p78593,True.intro⟩ (by decide +kernel)

theorem p23281579 : Nat.Prime 23281579 :=
  prime_packet (g:=10) (width:=26) (qs:=[2,3,3,1293421])
    ⟨p2,p3,p3,p1293421,True.intro⟩ (by decide +kernel)

theorem p23286247 : Nat.Prime 23286247 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,29,37,3617])
    ⟨p2,p3,p29,p37,p3617,True.intro⟩ (by decide +kernel)

theorem p23303701 : Nat.Prime 23303701 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,3,3,3,3,3,5,5,7,137])
    ⟨p2,p2,p3,p3,p3,p3,p3,p5,p5,p7,p137,True.intro⟩ (by decide +kernel)

theorem p23360483 : Nat.Prime 23360483 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,17,687073])
    ⟨p2,p17,p687073,True.intro⟩ (by decide +kernel)

theorem p23367199 : Nat.Prime 23367199 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,103,37811])
    ⟨p2,p3,p103,p37811,True.intro⟩ (by decide +kernel)

theorem p23412287 : Nat.Prime 23412287 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,11706143])
    ⟨p2,p11706143,True.intro⟩ (by decide +kernel)

theorem p23423203 : Nat.Prime 23423203 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,3,11,47,839])
    ⟨p2,p3,p3,p3,p11,p47,p839,True.intro⟩ (by decide +kernel)

theorem p23454709 : Nat.Prime 23454709 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,71,27529])
    ⟨p2,p2,p3,p71,p27529,True.intro⟩ (by decide +kernel)

theorem p23460961 : Nat.Prime 23460961 :=
  prime_packet (g:=19) (width:=26) (qs:=[2,2,2,2,2,3,5,37,1321])
    ⟨p2,p2,p2,p2,p2,p3,p5,p37,p1321,True.intro⟩ (by decide +kernel)

theorem p23543519 : Nat.Prime 23543519 :=
  prime_packet (g:=19) (width:=26) (qs:=[2,809,14551])
    ⟨p2,p809,p14551,True.intro⟩ (by decide +kernel)

theorem p23545787 : Nat.Prime 23545787 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,11,563,1901])
    ⟨p2,p11,p563,p1901,True.intro⟩ (by decide +kernel)

theorem p23618303 : Nat.Prime 23618303 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,11809151])
    ⟨p2,p11809151,True.intro⟩ (by decide +kernel)

theorem p23632097 : Nat.Prime 23632097 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,2,59,12517])
    ⟨p2,p2,p2,p2,p2,p59,p12517,True.intro⟩ (by decide +kernel)

theorem p23652637 : Nat.Prime 23652637 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,3,7,281579])
    ⟨p2,p2,p3,p7,p281579,True.intro⟩ (by decide +kernel)

theorem p23706257 : Nat.Prime 23706257 :=
  prime_packet (g:=6) (width:=26) (qs:=[2,2,2,2,7,211663])
    ⟨p2,p2,p2,p2,p7,p211663,True.intro⟩ (by decide +kernel)

theorem p23721371 : Nat.Prime 23721371 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,41,47,1231])
    ⟨p2,p5,p41,p47,p1231,True.intro⟩ (by decide +kernel)

theorem p23724893 : Nat.Prime 23724893 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5931223])
    ⟨p2,p2,p5931223,True.intro⟩ (by decide +kernel)

theorem p23734387 : Nat.Prime 23734387 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,13,101429])
    ⟨p2,p3,p3,p13,p101429,True.intro⟩ (by decide +kernel)

theorem p23807447 : Nat.Prime 23807447 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,13,17,61,883])
    ⟨p2,p13,p17,p61,p883,True.intro⟩ (by decide +kernel)

theorem p23865551 : Nat.Prime 23865551 :=
  prime_packet (g:=13) (width:=26) (qs:=[2,5,5,29,109,151])
    ⟨p2,p5,p5,p29,p109,p151,True.intro⟩ (by decide +kernel)

theorem p23897149 : Nat.Prime 23897149 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,11,181039])
    ⟨p2,p2,p3,p11,p181039,True.intro⟩ (by decide +kernel)

theorem p23907539 : Nat.Prime 23907539 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,11953769])
    ⟨p2,p11953769,True.intro⟩ (by decide +kernel)

theorem p23977637 : Nat.Prime 23977637 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,61,98269])
    ⟨p2,p2,p61,p98269,True.intro⟩ (by decide +kernel)

theorem p24094997 : Nat.Prime 24094997 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,103,233,251])
    ⟨p2,p2,p103,p233,p251,True.intro⟩ (by decide +kernel)

theorem p24140141 : Nat.Prime 24140141 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,47,61,421])
    ⟨p2,p2,p5,p47,p61,p421,True.intro⟩ (by decide +kernel)

theorem p24154517 : Nat.Prime 24154517 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,6038629])
    ⟨p2,p2,p6038629,True.intro⟩ (by decide +kernel)

theorem p24180643 : Nat.Prime 24180643 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,3,1343369])
    ⟨p2,p3,p3,p1343369,True.intro⟩ (by decide +kernel)

theorem p24197423 : Nat.Prime 24197423 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,31,390281])
    ⟨p2,p31,p390281,True.intro⟩ (by decide +kernel)

theorem p24273511 : Nat.Prime 24273511 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,5,23,127,277])
    ⟨p2,p3,p5,p23,p127,p277,True.intro⟩ (by decide +kernel)

theorem p24335023 : Nat.Prime 24335023 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,59,68743])
    ⟨p2,p3,p59,p68743,True.intro⟩ (by decide +kernel)

theorem p24342251 : Nat.Prime 24342251 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,5,5,97369])
    ⟨p2,p5,p5,p5,p97369,True.intro⟩ (by decide +kernel)

theorem p24389257 : Nat.Prime 24389257 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,3,43,23633])
    ⟨p2,p2,p2,p3,p43,p23633,True.intro⟩ (by decide +kernel)

theorem p24396409 : Nat.Prime 24396409 :=
  prime_packet (g:=26) (width:=26) (qs:=[2,2,2,3,3,338839])
    ⟨p2,p2,p2,p3,p3,p338839,True.intro⟩ (by decide +kernel)

theorem p24436987 : Nat.Prime 24436987 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,7,7,43,1933])
    ⟨p2,p3,p7,p7,p43,p1933,True.intro⟩ (by decide +kernel)

theorem p24492101 : Nat.Prime 24492101 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,5,5,257,953])
    ⟨p2,p2,p5,p5,p257,p953,True.intro⟩ (by decide +kernel)

theorem p24504521 : Nat.Prime 24504521 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,5,612613])
    ⟨p2,p2,p2,p5,p612613,True.intro⟩ (by decide +kernel)

theorem p24542701 : Nat.Prime 24542701 :=
  prime_packet (g:=11) (width:=26) (qs:=[2,2,3,5,5,7,13,29,31])
    ⟨p2,p2,p3,p5,p5,p7,p13,p29,p31,True.intro⟩ (by decide +kernel)

theorem p24569821 : Nat.Prime 24569821 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,3,5,11,12409])
    ⟨p2,p2,p3,p3,p5,p11,p12409,True.intro⟩ (by decide +kernel)

theorem p24578353 : Nat.Prime 24578353 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,2,2,3,3,23,41,181])
    ⟨p2,p2,p2,p2,p3,p3,p23,p41,p181,True.intro⟩ (by decide +kernel)

theorem p24584699 : Nat.Prime 24584699 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,12292349])
    ⟨p2,p12292349,True.intro⟩ (by decide +kernel)

theorem p24636263 : Nat.Prime 24636263 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,7,263,6691])
    ⟨p2,p7,p263,p6691,True.intro⟩ (by decide +kernel)

theorem p24649799 : Nat.Prime 24649799 :=
  prime_packet (g:=11) (width:=26) (qs:=[2,12324899])
    ⟨p2,p12324899,True.intro⟩ (by decide +kernel)

theorem p24692141 : Nat.Prime 24692141 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,5,11,112237])
    ⟨p2,p2,p5,p11,p112237,True.intro⟩ (by decide +kernel)

theorem p24786031 : Nat.Prime 24786031 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,5,826201])
    ⟨p2,p3,p5,p826201,True.intro⟩ (by decide +kernel)

theorem p24799717 : Nat.Prime 24799717 :=
  prime_packet (g:=5) (width:=26) (qs:=[2,2,3,3,3,229627])
    ⟨p2,p2,p3,p3,p3,p229627,True.intro⟩ (by decide +kernel)

theorem p24809621 : Nat.Prime 24809621 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,5,11,112771])
    ⟨p2,p2,p5,p11,p112771,True.intro⟩ (by decide +kernel)

theorem p24853379 : Nat.Prime 24853379 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,11,1129699])
    ⟨p2,p11,p1129699,True.intro⟩ (by decide +kernel)

theorem p24865279 : Nat.Prime 24865279 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,3,229,18097])
    ⟨p2,p3,p229,p18097,True.intro⟩ (by decide +kernel)

theorem p24883361 : Nat.Prime 24883361 :=
  prime_packet (g:=3) (width:=26) (qs:=[2,2,2,2,2,5,155521])
    ⟨p2,p2,p2,p2,p2,p5,p155521,True.intro⟩ (by decide +kernel)

theorem p24933299 : Nat.Prime 24933299 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,13,958973])
    ⟨p2,p13,p958973,True.intro⟩ (by decide +kernel)

theorem p24949789 : Nat.Prime 24949789 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,2,3,2079149])
    ⟨p2,p2,p3,p2079149,True.intro⟩ (by decide +kernel)

theorem p24954107 : Nat.Prime 24954107 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,19,656687])
    ⟨p2,p19,p656687,True.intro⟩ (by decide +kernel)

theorem p25167491 : Nat.Prime 25167491 :=
  prime_packet (g:=2) (width:=26) (qs:=[2,5,227,11087])
    ⟨p2,p5,p227,p11087,True.intro⟩ (by decide +kernel)

theorem p25216753 : Nat.Prime 25216753 :=
  prime_packet (g:=10) (width:=26) (qs:=[2,2,2,2,3,11,163,293])
    ⟨p2,p2,p2,p2,p3,p11,p163,p293,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
