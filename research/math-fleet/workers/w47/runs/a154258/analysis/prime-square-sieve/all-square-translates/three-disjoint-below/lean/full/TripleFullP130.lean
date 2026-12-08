import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP078
import TripleFullP059
import TripleFullP046
import TripleFullP112
import TripleFullP002
import TripleFullP007
import TripleFullP115
import TripleFullP003
import TripleFullP081
import TripleFullP023
import TripleFullP070
import TripleFullP005
import TripleFullP026
import TripleFullP021
import TripleFullP061
import TripleFullP125
import TripleFullP086
import TripleFullP015
import TripleFullP035
import TripleFullP072
import TripleFullP050
import TripleFullP038
import TripleFullP004
import TripleFullP071
import TripleFullP119
import TripleFullP044
import TripleFullP011
import TripleFullP116
import TripleFullP099
import TripleFullP091
import TripleFullP096
import TripleFullP098
import TripleFullP106
import TripleFullP054
import TripleFullP121
import TripleFullP029
import TripleFullP014
import TripleFullP039
import TripleFullP128
import TripleFullP110
import TripleFullP018
import TripleFullP009
import TripleFullP008
import TripleFullP020
import TripleFullP065
import TripleFullP100
import TripleFullP017
import TripleFullP056
import TripleFullP124
import TripleFullP107
import TripleFullP090
import TripleFullP057
import TripleFullP042
import TripleFullP094
import TripleFullP103
import TripleFullP120
import TripleFullP114
import TripleFullP060
import TripleFullP013
import TripleFullP031
import TripleFullP036
import TripleFullP012
import TripleFullP034
import TripleFullP104
import TripleFullP051
import TripleFullP089
import TripleFullP123
import TripleFullP079

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p46126415369 : Nat.Prime 46126415369 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,11,19,157,199,883])
    ⟨p2,p2,p2,p11,p19,p157,p199,p883,True.intro⟩ (by decide +kernel)

theorem p46126890301 : Nat.Prime 46126890301 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,5,5,59,2606039])
    ⟨p2,p2,p3,p5,p5,p59,p2606039,True.intro⟩ (by decide +kernel)

theorem p46128461051 : Nat.Prime 46128461051 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,5,7,317,415759])
    ⟨p2,p5,p5,p7,p317,p415759,True.intro⟩ (by decide +kernel)

theorem p46545539611 : Nat.Prime 46545539611 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,5,47,227,145423])
    ⟨p2,p3,p5,p47,p227,p145423,True.intro⟩ (by decide +kernel)

theorem p46545541769 : Nat.Prime 46545541769 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,11,528926611])
    ⟨p2,p2,p2,p11,p528926611,True.intro⟩ (by decide +kernel)

theorem p46546170481 : Nat.Prime 46546170481 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,2,2,2,3,3,3,3,5,1327,5413])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p5,p1327,p5413,True.intro⟩ (by decide +kernel)

theorem p46546238803 : Nat.Prime 46546238803 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,7,1108243781])
    ⟨p2,p3,p7,p1108243781,True.intro⟩ (by decide +kernel)

theorem p46546239967 : Nat.Prime 46546239967 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,1993,3892477])
    ⟨p2,p3,p1993,p3892477,True.intro⟩ (by decide +kernel)

theorem p46546932319 : Nat.Prime 46546932319 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,3,23,53,241,26407])
    ⟨p2,p3,p23,p53,p241,p26407,True.intro⟩ (by decide +kernel)

theorem p47407492037 : Nat.Prime 47407492037 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,67,157,1126711])
    ⟨p2,p2,p67,p157,p1126711,True.intro⟩ (by decide +kernel)

theorem p47407494811 : Nat.Prime 47407494811 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,5,13,3733,32563])
    ⟨p2,p3,p5,p13,p3733,p32563,True.intro⟩ (by decide +kernel)

theorem p47408531419 : Nat.Prime 47408531419 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,3,3,163,241,22349])
    ⟨p2,p3,p3,p3,p163,p241,p22349,True.intro⟩ (by decide +kernel)

theorem p47408559931 : Nat.Prime 47408559931 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,3,3,5,359,489101])
    ⟨p2,p3,p3,p3,p5,p359,p489101,True.intro⟩ (by decide +kernel)

theorem p47409431453 : Nat.Prime 47409431453 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,11852357863])
    ⟨p2,p2,p11852357863,True.intro⟩ (by decide +kernel)

theorem p47851274719 : Nat.Prime 47851274719 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,3,3,3,3,13,7573801])
    ⟨p2,p3,p3,p3,p3,p3,p13,p7573801,True.intro⟩ (by decide +kernel)

theorem p47852472979 : Nat.Prime 47852472979 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,3,3,13457,65851])
    ⟨p2,p3,p3,p3,p13457,p65851,True.intro⟩ (by decide +kernel)

theorem p48763458923 : Nat.Prime 48763458923 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,19,349,3676931])
    ⟨p2,p19,p349,p3676931,True.intro⟩ (by decide +kernel)

theorem p49231965499 : Nat.Prime 49231965499 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,293,1213,23087])
    ⟨p2,p3,p293,p1213,p23087,True.intro⟩ (by decide +kernel)

theorem p49232337877 : Nat.Prime 49232337877 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,2,3,3,1033,1323877])
    ⟨p2,p2,p3,p3,p1033,p1323877,True.intro⟩ (by decide +kernel)

theorem p49710826247 : Nat.Prime 49710826247 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,191,661,196873])
    ⟨p2,p191,p661,p196873,True.intro⟩ (by decide +kernel)

theorem p50196172541 : Nat.Prime 50196172541 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,5,137,229,79999])
    ⟨p2,p2,p5,p137,p229,p79999,True.intro⟩ (by decide +kernel)

theorem p50196172549 : Nat.Prime 50196172549 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,3307,1264897])
    ⟨p2,p2,p3,p3307,p1264897,True.intro⟩ (by decide +kernel)

theorem p50198242669 : Nat.Prime 50198242669 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,7,7,17,19,113,2339])
    ⟨p2,p2,p3,p7,p7,p17,p19,p113,p2339,True.intro⟩ (by decide +kernel)

theorem p50198619413 : Nat.Prime 50198619413 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,12549654853])
    ⟨p2,p2,p12549654853,True.intro⟩ (by decide +kernel)

theorem p51199928363 : Nat.Prime 51199928363 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,11,2327269471])
    ⟨p2,p11,p2327269471,True.intro⟩ (by decide +kernel)

theorem p51200079527 : Nat.Prime 51200079527 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,61,3253,129011])
    ⟨p2,p61,p3253,p129011,True.intro⟩ (by decide +kernel)

theorem p51200863913 : Nat.Prime 51200863913 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,11,8969,64871])
    ⟨p2,p2,p2,p11,p8969,p64871,True.intro⟩ (by decide +kernel)

theorem p51201592609 : Nat.Prime 51201592609 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,2,2,2,2,3,533349923])
    ⟨p2,p2,p2,p2,p2,p3,p533349923,True.intro⟩ (by decide +kernel)

theorem p51201620243 : Nat.Prime 51201620243 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,19,1347411059])
    ⟨p2,p19,p1347411059,True.intro⟩ (by decide +kernel)

theorem p51717268541 : Nat.Prime 51717268541 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,5,7,7,52772723])
    ⟨p2,p2,p5,p7,p7,p52772723,True.intro⟩ (by decide +kernel)

theorem p51718432147 : Nat.Prime 51718432147 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,3,587,14684393])
    ⟨p2,p3,p587,p14684393,True.intro⟩ (by decide +kernel)

theorem p52245974519 : Nat.Prime 52245974519 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,97,2179,123593])
    ⟨p2,p97,p2179,p123593,True.intro⟩ (by decide +kernel)

theorem p52246158103 : Nat.Prime 52246158103 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,3,2902564339])
    ⟨p2,p3,p3,p2902564339,True.intro⟩ (by decide +kernel)

theorem p52246562923 : Nat.Prime 52246562923 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,3,3,29,33363067])
    ⟨p2,p3,p3,p3,p29,p33363067,True.intro⟩ (by decide +kernel)

theorem p52247143093 : Nat.Prime 52247143093 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,2,3,109,39944299])
    ⟨p2,p2,p3,p109,p39944299,True.intro⟩ (by decide +kernel)

theorem p52247145173 : Nat.Prime 52247145173 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,79,165339067])
    ⟨p2,p2,p79,p165339067,True.intro⟩ (by decide +kernel)

theorem p52247150341 : Nat.Prime 52247150341 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,5,7,11,41,275827])
    ⟨p2,p2,p3,p5,p7,p11,p41,p275827,True.intro⟩ (by decide +kernel)

theorem p52784791739 : Nat.Prime 52784791739 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,7,3770342267])
    ⟨p2,p7,p3770342267,True.intro⟩ (by decide +kernel)

theorem p52785185699 : Nat.Prime 52785185699 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,7,3770370407])
    ⟨p2,p7,p3770370407,True.intro⟩ (by decide +kernel)

theorem p52785757127 : Nat.Prime 52785757127 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,167,3851,41039])
    ⟨p2,p167,p3851,p41039,True.intro⟩ (by decide +kernel)

theorem p53334233243 : Nat.Prime 53334233243 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,967,2311,11933])
    ⟨p2,p967,p2311,p11933,True.intro⟩ (by decide +kernel)

theorem p53334426361 : Nat.Prime 53334426361 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,2,2,3,5,5309,83717])
    ⟨p2,p2,p2,p3,p5,p5309,p83717,True.intro⟩ (by decide +kernel)

theorem p53334431543 : Nat.Prime 53334431543 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,7,3809602253])
    ⟨p2,p7,p3809602253,True.intro⟩ (by decide +kernel)

theorem p53334633299 : Nat.Prime 53334633299 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,26667316649])
    ⟨p2,p26667316649,True.intro⟩ (by decide +kernel)

theorem p53335022459 : Nat.Prime 53335022459 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,73,365308373])
    ⟨p2,p73,p365308373,True.intro⟩ (by decide +kernel)

theorem p53335621139 : Nat.Prime 53335621139 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,37,89,463,17491])
    ⟨p2,p37,p89,p463,p17491,True.intro⟩ (by decide +kernel)

theorem p53335624759 : Nat.Prime 53335624759 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,3,13,151,331,13681])
    ⟨p2,p3,p13,p151,p331,p13681,True.intro⟩ (by decide +kernel)

theorem p53335808291 : Nat.Prime 53335808291 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,709,991,7591])
    ⟨p2,p5,p709,p991,p7591,True.intro⟩ (by decide +kernel)

theorem p53336033129 : Nat.Prime 53336033129 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,2,2,7,7,6779,20071])
    ⟨p2,p2,p2,p7,p7,p6779,p20071,True.intro⟩ (by decide +kernel)

theorem p53336033183 : Nat.Prime 53336033183 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,29,1289,713411])
    ⟨p2,p29,p1289,p713411,True.intro⟩ (by decide +kernel)

theorem p53336033351 : Nat.Prime 53336033351 :=
  prime_packet (g:=19) (width:=37) (qs:=[2,5,5,19,56143193])
    ⟨p2,p5,p5,p19,p56143193,True.intro⟩ (by decide +kernel)

theorem p53897465197 : Nat.Prime 53897465197 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,3,23,107,773,787])
    ⟨p2,p2,p3,p3,p23,p107,p773,p787,True.intro⟩ (by decide +kernel)

theorem p54468153791 : Nat.Prime 54468153791 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,5,16427,331577])
    ⟨p2,p5,p16427,p331577,True.intro⟩ (by decide +kernel)

theorem p54469735469 : Nat.Prime 54469735469 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,13617433867])
    ⟨p2,p2,p13617433867,True.intro⟩ (by decide +kernel)

theorem p55054692223 : Nat.Prime 55054692223 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,9175782037])
    ⟨p2,p3,p9175782037,True.intro⟩ (by decide +kernel)

theorem p55056537917 : Nat.Prime 55056537917 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,71,193861049])
    ⟨p2,p2,p71,p193861049,True.intro⟩ (by decide +kernel)

theorem p55652243083 : Nat.Prime 55652243083 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,691,13423117])
    ⟨p2,p3,p691,p13423117,True.intro⟩ (by decide +kernel)

theorem p55652277643 : Nat.Prime 55652277643 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,13,13,157,349579])
    ⟨p2,p3,p13,p13,p157,p349579,True.intro⟩ (by decide +kernel)

theorem p56264701301 : Nat.Prime 56264701301 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,5,5,5407,104059])
    ⟨p2,p2,p5,p5,p5407,p104059,True.intro⟩ (by decide +kernel)

theorem p56264890091 : Nat.Prime 56264890091 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,5,229,24569821])
    ⟨p2,p5,p229,p24569821,True.intro⟩ (by decide +kernel)

theorem p56889812479 : Nat.Prime 56889812479 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,149,197,227,1423])
    ⟨p2,p3,p149,p197,p227,p1423,True.intro⟩ (by decide +kernel)

theorem p56889817211 : Nat.Prime 56889817211 :=
  prime_packet (g:=10) (width:=37) (qs:=[2,5,59,96423419])
    ⟨p2,p5,p59,p96423419,True.intro⟩ (by decide +kernel)

theorem p56890061707 : Nat.Prime 56890061707 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,17,19,59,647,769])
    ⟨p2,p3,p17,p19,p59,p647,p769,True.intro⟩ (by decide +kernel)

theorem p56890062227 : Nat.Prime 56890062227 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,28445031113])
    ⟨p2,p28445031113,True.intro⟩ (by decide +kernel)

theorem p56890275157 : Nat.Prime 56890275157 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,2,3,3,3,3,11,13,439,2797])
    ⟨p2,p2,p3,p3,p3,p3,p11,p13,p439,p2797,True.intro⟩ (by decide +kernel)

theorem p56891335187 : Nat.Prime 56891335187 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,7,4063666799])
    ⟨p2,p7,p4063666799,True.intro⟩ (by decide +kernel)

theorem p56891335559 : Nat.Prime 56891335559 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,97,3719,78853])
    ⟨p2,p97,p3719,p78853,True.intro⟩ (by decide +kernel)

theorem p56891760131 : Nat.Prime 56891760131 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,20599,276187])
    ⟨p2,p5,p20599,p276187,True.intro⟩ (by decide +kernel)

theorem p56891768873 : Nat.Prime 56891768873 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,131,54286039])
    ⟨p2,p2,p2,p131,p54286039,True.intro⟩ (by decide +kernel)

theorem p58183231661 : Nat.Prime 58183231661 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,5,2909161583])
    ⟨p2,p2,p5,p2909161583,True.intro⟩ (by decide +kernel)

theorem p58183236227 : Nat.Prime 58183236227 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,37,786259949])
    ⟨p2,p37,p786259949,True.intro⟩ (by decide +kernel)

theorem p58184730463 : Nat.Prime 58184730463 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,3,21839,444043])
    ⟨p2,p3,p21839,p444043,True.intro⟩ (by decide +kernel)

theorem p58853551417 : Nat.Prime 58853551417 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,2,2,3,11,222930119])
    ⟨p2,p2,p2,p3,p11,p222930119,True.intro⟩ (by decide +kernel)

theorem p58853554049 : Nat.Prime 58853554049 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,2,2,2,2,23,53,347,1087])
    ⟨p2,p2,p2,p2,p2,p2,p2,p23,p53,p347,p1087,True.intro⟩ (by decide +kernel)

theorem p59536774411 : Nat.Prime 59536774411 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,5,31,64018037])
    ⟨p2,p3,p5,p31,p64018037,True.intro⟩ (by decide +kernel)

theorem p59537443363 : Nat.Prime 59537443363 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,23,313,1378373])
    ⟨p2,p3,p23,p313,p1378373,True.intro⟩ (by decide +kernel)

theorem p60236310569 : Nat.Prime 60236310569 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,7,1075648403])
    ⟨p2,p2,p2,p7,p1075648403,True.intro⟩ (by decide +kernel)

theorem p60236463653 : Nat.Prime 60236463653 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,11369,1324577])
    ⟨p2,p2,p11369,p1324577,True.intro⟩ (by decide +kernel)

theorem p60953408707 : Nat.Prime 60953408707 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,10158901451])
    ⟨p2,p3,p10158901451,True.intro⟩ (by decide +kernel)

theorem p60953409499 : Nat.Prime 60953409499 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,211,1009,47717])
    ⟨p2,p3,p211,p1009,p47717,True.intro⟩ (by decide +kernel)

theorem p60953600573 : Nat.Prime 60953600573 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,17,12653,70843])
    ⟨p2,p2,p17,p12653,p70843,True.intro⟩ (by decide +kernel)

theorem p60953635147 : Nat.Prime 60953635147 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,10158939191])
    ⟨p2,p3,p10158939191,True.intro⟩ (by decide +kernel)

theorem p60953637949 : Nat.Prime 60953637949 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,7,167,421,10321])
    ⟨p2,p2,p3,p7,p167,p421,p10321,True.intro⟩ (by decide +kernel)

theorem p60953638043 : Nat.Prime 60953638043 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,11,137,349,57947])
    ⟨p2,p11,p137,p349,p57947,True.intro⟩ (by decide +kernel)

theorem p60953796569 : Nat.Prime 60953796569 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,7,7,1913,81283])
    ⟨p2,p2,p2,p7,p7,p1913,p81283,True.intro⟩ (by decide +kernel)

theorem p60953864501 : Nat.Prime 60953864501 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,5,5,5,121907729])
    ⟨p2,p2,p5,p5,p5,p121907729,True.intro⟩ (by decide +kernel)

theorem p60954321011 : Nat.Prime 60954321011 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,11,23,113,213209])
    ⟨p2,p5,p11,p23,p113,p213209,True.intro⟩ (by decide +kernel)

theorem p60955249939 : Nat.Prime 60955249939 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,3,11,23039,40087])
    ⟨p2,p3,p11,p23039,p40087,True.intro⟩ (by decide +kernel)

theorem p61689869533 : Nat.Prime 61689869533 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,3,20113,85199])
    ⟨p2,p2,p3,p3,p20113,p85199,True.intro⟩ (by decide +kernel)

theorem p63209994361 : Nat.Prime 63209994361 :=
  prime_packet (g:=11) (width:=37) (qs:=[2,2,2,3,5,526749953])
    ⟨p2,p2,p2,p3,p5,p526749953,True.intro⟩ (by decide +kernel)

theorem p63209994691 : Nat.Prime 63209994691 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,5,181,11640883])
    ⟨p2,p3,p5,p181,p11640883,True.intro⟩ (by decide +kernel)

theorem p63210731119 : Nat.Prime 63210731119 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,10535121853])
    ⟨p2,p3,p10535121853,True.intro⟩ (by decide +kernel)

theorem p63211151063 : Nat.Prime 63211151063 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,31605575531])
    ⟨p2,p31605575531,True.intro⟩ (by decide +kernel)

theorem p63211166789 : Nat.Prime 63211166789 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,7,7,7,11,1777,2357])
    ⟨p2,p2,p7,p7,p7,p11,p1777,p2357,True.intro⟩ (by decide +kernel)

theorem p63211411631 : Nat.Prime 63211411631 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,5,6321141163])
    ⟨p2,p5,p6321141163,True.intro⟩ (by decide +kernel)

theorem p63211412029 : Nat.Prime 63211412029 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,1811,2908679])
    ⟨p2,p2,p3,p1811,p2908679,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
