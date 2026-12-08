import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP113
import TripleFullP123
import TripleFullP102
import TripleFullP056
import TripleFullP109
import TripleFullP092
import TripleFullP008
import TripleFullP083
import TripleFullP128
import TripleFullP019
import TripleFullP069
import TripleFullP002
import TripleFullP020
import TripleFullP054
import TripleFullP033
import TripleFullP111
import TripleFullP046
import TripleFullP003
import TripleFullP070
import TripleFullP059
import TripleFullP007
import TripleFullP038
import TripleFullP105
import TripleFullP006
import TripleFullP026
import TripleFullP075
import TripleFullP011
import TripleFullP081
import TripleFullP035
import TripleFullP023
import TripleFullP060
import TripleFullP112
import TripleFullP106
import TripleFullP100
import TripleFullP050
import TripleFullP089
import TripleFullP094
import TripleFullP120
import TripleFullP051
import TripleFullP029
import TripleFullP055
import TripleFullP110
import TripleFullP076
import TripleFullP034
import TripleFullP077
import TripleFullP115
import TripleFullP066
import TripleFullP068
import TripleFullP129
import TripleFullP024
import TripleFullP091
import TripleFullP098
import TripleFullP079
import TripleFullP116
import TripleFullP045
import TripleFullP004
import TripleFullP014
import TripleFullP061
import TripleFullP044
import TripleFullP064
import TripleFullP015
import TripleFullP021
import TripleFullP096
import TripleFullP053
import TripleFullP072
import TripleFullP005
import TripleFullP097
import TripleFullP093
import TripleFullP082
import TripleFullP127
import TripleFullP047
import TripleFullP088
import TripleFullP025
import TripleFullP031
import TripleFullP080
import TripleFullP085
import TripleFullP104

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p64001308159 : Nat.Prime 64001308159 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,3,89,233,277,619])
    ⟨p2,p3,p3,p89,p233,p277,p619,True.intro⟩ (by decide +kernel)

theorem p64001559689 : Nat.Prime 64001559689 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,11,727290451])
    ⟨p2,p2,p2,p11,p727290451,True.intro⟩ (by decide +kernel)

theorem p64001559971 : Nat.Prime 64001559971 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,6400155997])
    ⟨p2,p5,p6400155997,True.intro⟩ (by decide +kernel)

theorem p64002036893 : Nat.Prime 64002036893 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,197,81220859])
    ⟨p2,p2,p197,p81220859,True.intro⟩ (by decide +kernel)

theorem p64002039727 : Nat.Prime 64002039727 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,61,521,335641])
    ⟨p2,p3,p61,p521,p335641,True.intro⟩ (by decide +kernel)

theorem p64810248077 : Nat.Prime 64810248077 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,7,7,330664531])
    ⟨p2,p2,p7,p7,p330664531,True.intro⟩ (by decide +kernel)

theorem p64811280491 : Nat.Prime 64811280491 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,11,509,1061,1091])
    ⟨p2,p5,p11,p509,p1061,p1091,True.intro⟩ (by decide +kernel)

theorem p64811432489 : Nat.Prime 64811432489 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,11,43,17127757])
    ⟨p2,p2,p2,p11,p43,p17127757,True.intro⟩ (by decide +kernel)

theorem p64813335479 : Nat.Prime 64813335479 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,6133,5283983])
    ⟨p2,p6133,p5283983,True.intro⟩ (by decide +kernel)

theorem p64813399247 : Nat.Prime 64813399247 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,32406699623])
    ⟨p2,p32406699623,True.intro⟩ (by decide +kernel)

theorem p65641037573 : Nat.Prime 65641037573 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,11,89,907,18481])
    ⟨p2,p2,p11,p89,p907,p18481,True.intro⟩ (by decide +kernel)

theorem p65641146383 : Nat.Prime 65641146383 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,7,19,241,1023947])
    ⟨p2,p7,p19,p241,p1023947,True.intro⟩ (by decide +kernel)

theorem p65641148591 : Nat.Prime 65641148591 :=
  prime_packet (g:=7) (width:=37) (qs:=[2,5,167,1831,21467])
    ⟨p2,p5,p167,p1831,p21467,True.intro⟩ (by decide +kernel)

theorem p65642376977 : Nat.Prime 65642376977 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,2,11,1381,270071])
    ⟨p2,p2,p2,p2,p11,p1381,p270071,True.intro⟩ (by decide +kernel)

theorem p65642624891 : Nat.Prime 65642624891 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,67,1783,54949])
    ⟨p2,p5,p67,p1783,p54949,True.intro⟩ (by decide +kernel)

theorem p66493631167 : Nat.Prime 66493631167 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,3,23,481837907])
    ⟨p2,p3,p23,p481837907,True.intro⟩ (by decide +kernel)

theorem p66494627599 : Nat.Prime 66494627599 :=
  prime_packet (g:=12) (width:=37) (qs:=[2,3,7,19,571,145931])
    ⟨p2,p3,p7,p19,p571,p145931,True.intro⟩ (by decide +kernel)

theorem p66496358473 : Nat.Prime 66496358473 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,2,2,3,2381,1163663])
    ⟨p2,p2,p2,p3,p2381,p1163663,True.intro⟩ (by decide +kernel)

theorem p66496796293 : Nat.Prime 66496796293 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,3,103,131,410687])
    ⟨p2,p2,p3,p103,p131,p410687,True.intro⟩ (by decide +kernel)

theorem p66496872469 : Nat.Prime 66496872469 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,2,3,13,5261,81023])
    ⟨p2,p2,p3,p13,p5261,p81023,True.intro⟩ (by decide +kernel)

theorem p67369404629 : Nat.Prime 67369404629 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,107,157405151])
    ⟨p2,p2,p107,p157405151,True.intro⟩ (by decide +kernel)

theorem p67370567489 : Nat.Prime 67370567489 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,2,2,2,7,4561,32971])
    ⟨p2,p2,p2,p2,p2,p2,p7,p4561,p32971,True.intro⟩ (by decide +kernel)

theorem p67371244901 : Nat.Prime 67371244901 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,2,5,5,673712449])
    ⟨p2,p2,p5,p5,p673712449,True.intro⟩ (by decide +kernel)

theorem p68267816599 : Nat.Prime 68267816599 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,3,907,2543,4933])
    ⟨p2,p3,p907,p2543,p4933,True.intro⟩ (by decide +kernel)

theorem p68268058619 : Nat.Prime 68268058619 :=
  prime_packet (g:=6) (width:=37) (qs:=[2,17,1097,1830341])
    ⟨p2,p17,p1097,p1830341,True.intro⟩ (by decide +kernel)

theorem p68269515761 : Nat.Prime 68269515761 :=
  prime_packet (g:=3) (width:=37) (qs:=[2,2,2,2,5,157,613,8867])
    ⟨p2,p2,p2,p2,p5,p157,p613,p8867,True.intro⟩ (by decide +kernel)

theorem p68270027773 : Nat.Prime 68270027773 :=
  prime_packet (g:=5) (width:=37) (qs:=[2,2,3,1381,4119601])
    ⟨p2,p2,p3,p1381,p4119601,True.intro⟩ (by decide +kernel)

theorem p68270122691 : Nat.Prime 68270122691 :=
  prime_packet (g:=2) (width:=37) (qs:=[2,5,7,7,11,11,17,67733])
    ⟨p2,p5,p7,p7,p11,p11,p17,p67733,True.intro⟩ (by decide +kernel)

theorem p69189304081 : Nat.Prime 69189304081 :=
  prime_packet (g:=11) (width:=38) (qs:=[2,2,2,2,3,5,13,19,499,2339])
    ⟨p2,p2,p2,p2,p3,p5,p13,p19,p499,p2339,True.intro⟩ (by decide +kernel)

theorem p69190347859 : Nat.Prime 69190347859 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,3,26501,435143])
    ⟨p2,p3,p26501,p435143,True.intro⟩ (by decide +kernel)

theorem p69190348627 : Nat.Prime 69190348627 :=
  prime_packet (g:=7) (width:=38) (qs:=[2,3,3,7,549129751])
    ⟨p2,p3,p3,p7,p549129751,True.intro⟩ (by decide +kernel)

theorem p69191392531 : Nat.Prime 69191392531 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,3,5,13,177413827])
    ⟨p2,p3,p5,p13,p177413827,True.intro⟩ (by decide +kernel)

theorem p70138414091 : Nat.Prime 70138414091 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,5,113,62069393])
    ⟨p2,p5,p113,p62069393,True.intro⟩ (by decide +kernel)

theorem p70139058701 : Nat.Prime 70139058701 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,5,5,43,83,196523])
    ⟨p2,p2,p5,p5,p43,p83,p196523,True.intro⟩ (by decide +kernel)

theorem p71113763059 : Nat.Prime 71113763059 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,3,13,83,10984517])
    ⟨p2,p3,p13,p83,p10984517,True.intro⟩ (by decide +kernel)

theorem p71114177557 : Nat.Prime 71114177557 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,3,3,137,709,6779])
    ⟨p2,p2,p3,p3,p3,p137,p709,p6779,True.intro⟩ (by decide +kernel)

theorem p71114177803 : Nat.Prime 71114177803 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,3,23,23,22405223])
    ⟨p2,p3,p23,p23,p22405223,True.intro⟩ (by decide +kernel)

theorem p72114422713 : Nat.Prime 72114422713 :=
  prime_packet (g:=13) (width:=38) (qs:=[2,2,2,3,3004767613])
    ⟨p2,p2,p2,p3,p3004767613,True.intro⟩ (by decide +kernel)

theorem p72115782913 : Nat.Prime 72115782913 :=
  prime_packet (g:=10) (width:=38) (qs:=[2,2,2,2,2,2,2,2,3,3,137,228469])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p137,p228469,True.intro⟩ (by decide +kernel)

theorem p72116247103 : Nat.Prime 72116247103 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,3,41521,289477])
    ⟨p2,p3,p41521,p289477,True.intro⟩ (by decide +kernel)

theorem p73143984791 : Nat.Prime 73143984791 :=
  prime_packet (g:=13) (width:=38) (qs:=[2,5,19,384968341])
    ⟨p2,p5,p19,p384968341,True.intro⟩ (by decide +kernel)

theorem p73144635713 : Nat.Prime 73144635713 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,2,2,2,563,2029991])
    ⟨p2,p2,p2,p2,p2,p2,p563,p2029991,True.intro⟩ (by decide +kernel)

theorem p73145188583 : Nat.Prime 73145188583 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,137,4421,60383])
    ⟨p2,p137,p4421,p60383,True.intro⟩ (by decide +kernel)

theorem p73146557389 : Nat.Prime 73146557389 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,2579,2363531])
    ⟨p2,p2,p3,p2579,p2363531,True.intro⟩ (by decide +kernel)

theorem p74204150659 : Nat.Prime 74204150659 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,3,11,1124305313])
    ⟨p2,p3,p11,p1124305313,True.intro⟩ (by decide +kernel)

theorem p74204661569 : Nat.Prime 74204661569 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,2,2,2,21193,54709])
    ⟨p2,p2,p2,p2,p2,p2,p21193,p54709,True.intro⟩ (by decide +kernel)

theorem p74205934951 : Nat.Prime 74205934951 :=
  prime_packet (g:=12) (width:=38) (qs:=[2,3,5,5,7,89,794071])
    ⟨p2,p3,p5,p5,p7,p89,p794071,True.intro⟩ (by decide +kernel)

theorem p75297360961 : Nat.Prime 75297360961 :=
  prime_packet (g:=19) (width:=38) (qs:=[2,2,2,2,2,2,3,3,5,83,269,1171])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p83,p269,p1171,True.intro⟩ (by decide +kernel)

theorem p76417915949 : Nat.Prime 76417915949 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,11,43,4261,9479])
    ⟨p2,p2,p11,p43,p4261,p9479,True.intro⟩ (by decide +kernel)

theorem p76419767069 : Nat.Prime 76419767069 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,20947,912061])
    ⟨p2,p2,p20947,p912061,True.intro⟩ (by decide +kernel)

theorem p76420346027 : Nat.Prime 76420346027 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,38210173013])
    ⟨p2,p38210173013,True.intro⟩ (by decide +kernel)

theorem p76421199929 : Nat.Prime 76421199929 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,28927,330233])
    ⟨p2,p2,p2,p28927,p330233,True.intro⟩ (by decide +kernel)

theorem p76421205977 : Nat.Prime 76421205977 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,587,16273681])
    ⟨p2,p2,p2,p587,p16273681,True.intro⟩ (by decide +kernel)

theorem p76421654909 : Nat.Prime 76421654909 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,409,46712503])
    ⟨p2,p2,p409,p46712503,True.intro⟩ (by decide +kernel)

theorem p77575887451 : Nat.Prime 77575887451 :=
  prime_packet (g:=12) (width:=38) (qs:=[2,3,3,5,5,59,2921879])
    ⟨p2,p3,p3,p5,p5,p59,p2921879,True.intro⟩ (by decide +kernel)

theorem p77577064079 : Nat.Prime 77577064079 :=
  prime_packet (g:=7) (width:=38) (qs:=[2,31,1251242969])
    ⟨p2,p31,p1251242969,True.intro⟩ (by decide +kernel)

theorem p77577342569 : Nat.Prime 77577342569 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,11,6277,140443])
    ⟨p2,p2,p2,p11,p6277,p140443,True.intro⟩ (by decide +kernel)

theorem p77577647801 : Nat.Prime 77577647801 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,5,5,387888239])
    ⟨p2,p2,p2,p5,p5,p387888239,True.intro⟩ (by decide +kernel)

theorem p77577648493 : Nat.Prime 77577648493 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,967,2477,2699])
    ⟨p2,p2,p3,p967,p2477,p2699,True.intro⟩ (by decide +kernel)

theorem p77578230109 : Nat.Prime 77578230109 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,12619,512311])
    ⟨p2,p2,p3,p12619,p512311,True.intro⟩ (by decide +kernel)

theorem p77579668553 : Nat.Prime 77579668553 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,32531,298099])
    ⟨p2,p2,p2,p32531,p298099,True.intro⟩ (by decide +kernel)

theorem p78771117109 : Nat.Prime 78771117109 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,17,386132927])
    ⟨p2,p2,p3,p17,p386132927,True.intro⟩ (by decide +kernel)

theorem p80003952929 : Nat.Prime 80003952929 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,2,2,23,857,126839])
    ⟨p2,p2,p2,p2,p2,p23,p857,p126839,True.intro⟩ (by decide +kernel)

theorem p80004042857 : Nat.Prime 80004042857 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,17,31,18976291])
    ⟨p2,p2,p2,p17,p31,p18976291,True.intro⟩ (by decide +kernel)

theorem p81269991067 : Nat.Prime 81269991067 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,3,11,1847,666683])
    ⟨p2,p3,p11,p1847,p666683,True.intro⟩ (by decide +kernel)

theorem p81271168571 : Nat.Prime 81271168571 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,5,601,977,13841])
    ⟨p2,p5,p601,p977,p13841,True.intro⟩ (by decide +kernel)

theorem p81271197947 : Nat.Prime 81271197947 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,613,3257,20353])
    ⟨p2,p613,p3257,p20353,True.intro⟩ (by decide +kernel)

theorem p81271816063 : Nat.Prime 81271816063 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,3,43,14143,22273])
    ⟨p2,p3,p43,p14143,p22273,True.intro⟩ (by decide +kernel)

theorem p81271819751 : Nat.Prime 81271819751 :=
  prime_packet (g:=13) (width:=38) (qs:=[2,5,5,5,11,29553389])
    ⟨p2,p5,p5,p5,p11,p29553389,True.intro⟩ (by decide +kernel)

theorem p81272428673 : Nat.Prime 81272428673 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,2,2,2,2,2459,258211])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2459,p258211,True.intro⟩ (by decide +kernel)

theorem p81273946051 : Nat.Prime 81273946051 :=
  prime_packet (g:=10) (width:=38) (qs:=[2,3,3,3,3,5,5,11,1824331])
    ⟨p2,p3,p3,p3,p3,p5,p5,p11,p1824331,True.intro⟩ (by decide +kernel)

theorem p82580761873 : Nat.Prime 82580761873 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,2,2,2,3,3,3,7,19,1437287])
    ⟨p2,p2,p2,p2,p3,p3,p3,p7,p19,p1437287,True.intro⟩ (by decide +kernel)

theorem p82582038281 : Nat.Prime 82582038281 :=
  prime_packet (g:=12) (width:=38) (qs:=[2,2,2,5,7,7,7,293,20543])
    ⟨p2,p2,p2,p5,p7,p7,p7,p293,p20543,True.intro⟩ (by decide +kernel)

theorem p82582038709 : Nat.Prime 82582038709 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,13,829,638567])
    ⟨p2,p2,p3,p13,p829,p638567,True.intro⟩ (by decide +kernel)

theorem p82582345991 : Nat.Prime 82582345991 :=
  prime_packet (g:=13) (width:=38) (qs:=[2,5,101,311,262909])
    ⟨p2,p5,p101,p311,p262909,True.intro⟩ (by decide +kernel)

theorem p83936037611 : Nat.Prime 83936037611 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,5,19,441768619])
    ⟨p2,p5,p19,p441768619,True.intro⟩ (by decide +kernel)

theorem p83936375573 : Nat.Prime 83936375573 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,7,73,73,157,3583])
    ⟨p2,p2,p7,p73,p73,p157,p3583,True.intro⟩ (by decide +kernel)

theorem p83938675439 : Nat.Prime 83938675439 :=
  prime_packet (g:=11) (width:=38) (qs:=[2,1151,36463369])
    ⟨p2,p1151,p36463369,True.intro⟩ (by decide +kernel)

theorem p85333452011 : Nat.Prime 85333452011 :=
  prime_packet (g:=10) (width:=38) (qs:=[2,5,419,20365979])
    ⟨p2,p5,p419,p20365979,True.intro⟩ (by decide +kernel)

theorem p85333471823 : Nat.Prime 85333471823 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,523,81580757])
    ⟨p2,p523,p81580757,True.intro⟩ (by decide +kernel)

theorem p85334275727 : Nat.Prime 85334275727 :=
  prime_packet (g:=7) (width:=38) (qs:=[2,7,17,358547377])
    ⟨p2,p7,p17,p358547377,True.intro⟩ (by decide +kernel)

theorem p85334575127 : Nat.Prime 85334575127 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,47,211,4302439])
    ⟨p2,p47,p211,p4302439,True.intro⟩ (by decide +kernel)

theorem p85334645819 : Nat.Prime 85334645819 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,1447,29486747])
    ⟨p2,p1447,p29486747,True.intro⟩ (by decide +kernel)

theorem p85334769089 : Nat.Prime 85334769089 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,2,2,2,2,2,4691,284237])
    ⟨p2,p2,p2,p2,p2,p2,p4691,p284237,True.intro⟩ (by decide +kernel)

theorem p85334773331 : Nat.Prime 85334773331 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,5,9473,900821])
    ⟨p2,p5,p9473,p900821,True.intro⟩ (by decide +kernel)

theorem p85335092957 : Nat.Prime 85335092957 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,21333773239])
    ⟨p2,p2,p21333773239,True.intro⟩ (by decide +kernel)

theorem p85335366983 : Nat.Prime 85335366983 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,47,5641,160933])
    ⟨p2,p47,p5641,p160933,True.intro⟩ (by decide +kernel)

theorem p85335409513 : Nat.Prime 85335409513 :=
  prime_packet (g:=5) (width:=38) (qs:=[2,2,2,3,3,29,83,492403])
    ⟨p2,p2,p2,p3,p3,p29,p83,p492403,True.intro⟩ (by decide +kernel)

theorem p85335413291 : Nat.Prime 85335413291 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,5,823,10368823])
    ⟨p2,p5,p823,p10368823,True.intro⟩ (by decide +kernel)

theorem p85336052161 : Nat.Prime 85336052161 :=
  prime_packet (g:=7) (width:=38) (qs:=[2,2,2,2,2,2,3,5,2837,31333])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p2837,p31333,True.intro⟩ (by decide +kernel)

theorem p85336052623 : Nat.Prime 85336052623 :=
  prime_packet (g:=6) (width:=38) (qs:=[2,3,229,1319,47087])
    ⟨p2,p3,p229,p1319,p47087,True.intro⟩ (by decide +kernel)

theorem p85336813091 : Nat.Prime 85336813091 :=
  prime_packet (g:=10) (width:=38) (qs:=[2,5,32321,264029])
    ⟨p2,p5,p32321,p264029,True.intro⟩ (by decide +kernel)

theorem p85337012983 : Nat.Prime 85337012983 :=
  prime_packet (g:=3) (width:=38) (qs:=[2,3,13,313,3495413])
    ⟨p2,p3,p13,p313,p3495413,True.intro⟩ (by decide +kernel)

theorem p85337635421 : Nat.Prime 85337635421 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,5,643,6635897])
    ⟨p2,p2,p5,p643,p6635897,True.intro⟩ (by decide +kernel)

theorem p85337652949 : Nat.Prime 85337652949 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,7111471079])
    ⟨p2,p2,p3,p7111471079,True.intro⟩ (by decide +kernel)

theorem p86781775741 : Nat.Prime 86781775741 :=
  prime_packet (g:=2) (width:=38) (qs:=[2,2,3,5,11,131487539])
    ⟨p2,p2,p3,p5,p11,p131487539,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
