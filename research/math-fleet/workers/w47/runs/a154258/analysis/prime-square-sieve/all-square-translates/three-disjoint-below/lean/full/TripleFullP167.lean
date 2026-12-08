import AllSquareTriples
import TripleFullP000
import TripleFullP127
import TripleFullP126
import TripleFullP123
import TripleFullP021
import TripleFullP052
import TripleFullP111
import TripleFullP011
import TripleFullP086
import TripleFullP001
import TripleFullP122
import TripleFullP068
import TripleFullP139
import TripleFullP084
import TripleFullP118
import TripleFullP013
import TripleFullP092
import TripleFullP119
import TripleFullP130
import TripleFullP109
import TripleFullP058
import TripleFullP128
import TripleFullP002
import TripleFullP007
import TripleFullP009
import TripleFullP036
import TripleFullP121
import TripleFullP008
import TripleFullP090
import TripleFullP140
import TripleFullP043
import TripleFullP080
import TripleFullP006
import TripleFullP101
import TripleFullP136
import TripleFullP060
import TripleFullP087
import TripleFullP003
import TripleFullP047
import TripleFullP005
import TripleFullP116
import TripleFullP134
import TripleFullP014
import TripleFullP098
import TripleFullP095
import TripleFullP033
import TripleFullP131
import TripleFullP004
import TripleFullP050
import TripleFullP016
import TripleFullP083
import TripleFullP022
import TripleFullP032
import TripleFullP081
import TripleFullP135
import TripleFullP035
import TripleFullP085
import TripleFullP017
import TripleFullP091
import TripleFullP103
import TripleFullP120
import TripleFullP088
import TripleFullP070
import TripleFullP055
import TripleFullP138
import TripleFullP112
import TripleFullP141
import TripleFullP125
import TripleFullP048
import TripleFullP104
import TripleFullP114
import TripleFullP056
import TripleFullP030
import TripleFullP071
import TripleFullP124
import TripleFullP082
import TripleFullP066
import TripleFullP093
import TripleFullP073
import TripleFullP026
import TripleFullP061
import TripleFullP137

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240208792893 : Nat.Prime 10240208792893 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,13,21880788019])
    ⟨p2,p2,p3,p3,p13,p21880788019,True.intro⟩ (by decide +kernel)

theorem p10240208793029 : Nat.Prime 10240208793029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,181,14143934797])
    ⟨p2,p2,p181,p14143934797,True.intro⟩ (by decide +kernel)

theorem p10240208793181 : Nat.Prime 10240208793181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,5,6321116539])
    ⟨p2,p2,p3,p3,p3,p3,p5,p6321116539,True.intro⟩ (by decide +kernel)

theorem p10240208801171 : Nat.Prime 10240208801171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,193,23057,230117])
    ⟨p2,p5,p193,p23057,p230117,True.intro⟩ (by decide +kernel)

theorem p10240208814701 : Nat.Prime 10240208814701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,223,459202189])
    ⟨p2,p2,p5,p5,p223,p459202189,True.intro⟩ (by decide +kernel)

theorem p10240208826451 : Nat.Prime 10240208826451 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,8887,7681789])
    ⟨p2,p3,p5,p5,p8887,p7681789,True.intro⟩ (by decide +kernel)

theorem p10240208847097 : Nat.Prime 10240208847097 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,883,483211063])
    ⟨p2,p2,p2,p3,p883,p483211063,True.intro⟩ (by decide +kernel)

theorem p10240208867831 : Nat.Prime 10240208867831 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,179,5720787077])
    ⟨p2,p5,p179,p5720787077,True.intro⟩ (by decide +kernel)

theorem p10240208880647 : Nat.Prime 10240208880647 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,97,97,619,879113])
    ⟨p2,p97,p97,p619,p879113,True.intro⟩ (by decide +kernel)

theorem p10240208922127 : Nat.Prime 10240208922127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,1706701487021])
    ⟨p2,p3,p1706701487021,True.intro⟩ (by decide +kernel)

theorem p10240208968411 : Nat.Prime 10240208968411 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,5,53,131,5462581])
    ⟨p2,p3,p3,p3,p5,p53,p131,p5462581,True.intro⟩ (by decide +kernel)

theorem p10240208969647 : Nat.Prime 10240208969647 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,919,1857128939])
    ⟨p2,p3,p919,p1857128939,True.intro⟩ (by decide +kernel)

theorem p10240208976433 : Nat.Prime 10240208976433 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,11149,19135141])
    ⟨p2,p2,p2,p2,p3,p11149,p19135141,True.intro⟩ (by decide +kernel)

theorem p10240208978281 : Nat.Prime 10240208978281 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,31,2752744349])
    ⟨p2,p2,p2,p3,p5,p31,p2752744349,True.intro⟩ (by decide +kernel)

theorem p10240209019819 : Nat.Prime 10240209019819 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,63211166789])
    ⟨p2,p3,p3,p3,p3,p63211166789,True.intro⟩ (by decide +kernel)

theorem p10240209021793 : Nat.Prime 10240209021793 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,3,17,19,330244099])
    ⟨p2,p2,p2,p2,p2,p3,p17,p19,p330244099,True.intro⟩ (by decide +kernel)

theorem p10240209022781 : Nat.Prime 10240209022781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,19,19,331,389539])
    ⟨p2,p2,p5,p11,p19,p19,p331,p389539,True.intro⟩ (by decide +kernel)

theorem p10240209024649 : Nat.Prime 10240209024649 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,17,25098551531])
    ⟨p2,p2,p2,p3,p17,p25098551531,True.intro⟩ (by decide +kernel)

theorem p10240209029543 : Nat.Prime 10240209029543 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,229,1223,18281713])
    ⟨p2,p229,p1223,p18281713,True.intro⟩ (by decide +kernel)

theorem p10240209040489 : Nat.Prime 10240209040489 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,7,19,83,5437,7109])
    ⟨p2,p2,p2,p3,p7,p19,p83,p5437,p7109,True.intro⟩ (by decide +kernel)

theorem p10240209043957 : Nat.Prime 10240209043957 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,3,3,23,101,191,71233])
    ⟨p2,p2,p3,p3,p3,p3,p23,p101,p191,p71233,True.intro⟩ (by decide +kernel)

theorem p10240209067279 : Nat.Prime 10240209067279 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,19,23,3905495449])
    ⟨p2,p3,p19,p23,p3905495449,True.intro⟩ (by decide +kernel)

theorem p10240209079589 : Nat.Prime 10240209079589 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,31,6577,12556231])
    ⟨p2,p2,p31,p6577,p12556231,True.intro⟩ (by decide +kernel)

theorem p10240209097373 : Nat.Prime 10240209097373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560052274343])
    ⟨p2,p2,p2560052274343,True.intro⟩ (by decide +kernel)

theorem p10240209097637 : Nat.Prime 10240209097637 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,115127,3176681])
    ⟨p2,p2,p7,p115127,p3176681,True.intro⟩ (by decide +kernel)

theorem p10240209097771 : Nat.Prime 10240209097771 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,5,4951,68943709])
    ⟨p2,p3,p5,p4951,p68943709,True.intro⟩ (by decide +kernel)

theorem p10240209097973 : Nat.Prime 10240209097973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365721753499])
    ⟨p2,p2,p7,p365721753499,True.intro⟩ (by decide +kernel)

theorem p10240209098237 : Nat.Prime 10240209098237 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,13,23,1451,453907])
    ⟨p2,p2,p13,p13,p23,p1451,p453907,True.intro⟩ (by decide +kernel)

theorem p10240209147367 : Nat.Prime 10240209147367 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,11,29,67,8872573])
    ⟨p2,p3,p3,p3,p11,p29,p67,p8872573,True.intro⟩ (by decide +kernel)

theorem p10240209164761 : Nat.Prime 10240209164761 :=
  prime_packet (g:=53) (width:=45) (qs:=[2,2,2,3,5,263,2027,160073])
    ⟨p2,p2,p2,p3,p5,p263,p2027,p160073,True.intro⟩ (by decide +kernel)

theorem p10240209164903 : Nat.Prime 10240209164903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3733,1371579047])
    ⟨p2,p3733,p1371579047,True.intro⟩ (by decide +kernel)

theorem p10240209164909 : Nat.Prime 10240209164909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560052291227])
    ⟨p2,p2,p2560052291227,True.intro⟩ (by decide +kernel)

theorem p10240209165727 : Nat.Prime 10240209165727 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,189633503069])
    ⟨p2,p3,p3,p3,p189633503069,True.intro⟩ (by decide +kernel)

theorem p10240209167933 : Nat.Prime 10240209167933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,223,12713,903017])
    ⟨p2,p2,p223,p12713,p903017,True.intro⟩ (by decide +kernel)

theorem p10240209168649 : Nat.Prime 10240209168649 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,9319,45785533])
    ⟨p2,p2,p2,p3,p9319,p45785533,True.intro⟩ (by decide +kernel)

theorem p10240209182611 : Nat.Prime 10240209182611 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,11,379,27291941])
    ⟨p2,p3,p3,p5,p11,p379,p27291941,True.intro⟩ (by decide +kernel)

theorem p10240209193541 : Nat.Prime 10240209193541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,83,6168800719])
    ⟨p2,p2,p5,p83,p6168800719,True.intro⟩ (by decide +kernel)

theorem p10240209198463 : Nat.Prime 10240209198463 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,61,61,458667437])
    ⟨p2,p3,p61,p61,p458667437,True.intro⟩ (by decide +kernel)

theorem p10240209218483 : Nat.Prime 10240209218483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,54629,5513237])
    ⟨p2,p17,p54629,p5513237,True.intro⟩ (by decide +kernel)

theorem p10240209219109 : Nat.Prime 10240209219109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,77577342569])
    ⟨p2,p2,p3,p11,p77577342569,True.intro⟩ (by decide +kernel)

theorem p10240209252751 : Nat.Prime 10240209252751 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,5,23,2833,209543])
    ⟨p2,p3,p5,p5,p5,p23,p2833,p209543,True.intro⟩ (by decide +kernel)

theorem p10240209289327 : Nat.Prime 10240209289327 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,109,227,4451,15497])
    ⟨p2,p3,p109,p227,p4451,p15497,True.intro⟩ (by decide +kernel)

theorem p10240209305441 : Nat.Prime 10240209305441 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,64001308159])
    ⟨p2,p2,p2,p2,p2,p5,p64001308159,True.intro⟩ (by decide +kernel)

theorem p10240209307271 : Nat.Prime 10240209307271 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,37,5821,4754551])
    ⟨p2,p5,p37,p5821,p4754551,True.intro⟩ (by decide +kernel)

theorem p10240209340759 : Nat.Prime 10240209340759 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,443,24481,52457])
    ⟨p2,p3,p3,p443,p24481,p52457,True.intro⟩ (by decide +kernel)

theorem p10240209341023 : Nat.Prime 10240209341023 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,1706701556837])
    ⟨p2,p3,p1706701556837,True.intro⟩ (by decide +kernel)

theorem p10240209341683 : Nat.Prime 10240209341683 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,59,7499,3857467])
    ⟨p2,p3,p59,p7499,p3857467,True.intro⟩ (by decide +kernel)

theorem p10240209342829 : Nat.Prime 10240209342829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284450259523])
    ⟨p2,p2,p3,p3,p284450259523,True.intro⟩ (by decide +kernel)

theorem p10240209374377 : Nat.Prime 10240209374377 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,97,65927,66721])
    ⟨p2,p2,p2,p3,p97,p65927,p66721,True.intro⟩ (by decide +kernel)

theorem p10240209394711 : Nat.Prime 10240209394711 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,167,2043953971])
    ⟨p2,p3,p5,p167,p2043953971,True.intro⟩ (by decide +kernel)

theorem p10240209394817 : Nat.Prime 10240209394817 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,11399,7018303])
    ⟨p2,p2,p2,p2,p2,p2,p2,p11399,p7018303,True.intro⟩ (by decide +kernel)

theorem p10240209394897 : Nat.Prime 10240209394897 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,13,307,3389,15773])
    ⟨p2,p2,p2,p2,p3,p13,p307,p3389,p15773,True.intro⟩ (by decide +kernel)

theorem p10240209422381 : Nat.Prime 10240209422381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,17,269,15994829])
    ⟨p2,p2,p5,p7,p17,p269,p15994829,True.intro⟩ (by decide +kernel)

theorem p10240209471061 : Nat.Prime 10240209471061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,179,317821523])
    ⟨p2,p2,p3,p3,p5,p179,p317821523,True.intro⟩ (by decide +kernel)

theorem p10240209480161 : Nat.Prime 10240209480161 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,5,11,61,95381981])
    ⟨p2,p2,p2,p2,p2,p5,p11,p61,p95381981,True.intro⟩ (by decide +kernel)

theorem p10240209480577 : Nat.Prime 10240209480577 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,2,3,29,5881,156361])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p29,p5881,p156361,True.intro⟩ (by decide +kernel)

theorem p10240209482729 : Nat.Prime 10240209482729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,113,761,1163,12799])
    ⟨p2,p2,p2,p113,p761,p1163,p12799,True.intro⟩ (by decide +kernel)

theorem p10240209482887 : Nat.Prime 10240209482887 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,167,3406589981])
    ⟨p2,p3,p3,p167,p3406589981,True.intro⟩ (by decide +kernel)

theorem p10240209521497 : Nat.Prime 10240209521497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,109,151,173,199,251])
    ⟨p2,p2,p2,p3,p3,p109,p151,p173,p199,p251,True.intro⟩ (by decide +kernel)

theorem p10240209529393 : Nat.Prime 10240209529393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,24137,8838617])
    ⟨p2,p2,p2,p2,p3,p24137,p8838617,True.intro⟩ (by decide +kernel)

theorem p10240209536849 : Nat.Prime 10240209536849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,311,2057919923])
    ⟨p2,p2,p2,p2,p311,p2057919923,True.intro⟩ (by decide +kernel)

theorem p10240209538577 : Nat.Prime 10240209538577 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,29,2333,9459673])
    ⟨p2,p2,p2,p2,p29,p2333,p9459673,True.intro⟩ (by decide +kernel)

theorem p10240209539171 : Nat.Prime 10240209539171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,13,17,3967,1168031])
    ⟨p2,p5,p13,p17,p3967,p1168031,True.intro⟩ (by decide +kernel)

theorem p10240209540331 : Nat.Prime 10240209540331 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,7,7,7,11,313,289039])
    ⟨p2,p3,p5,p7,p7,p7,p11,p313,p289039,True.intro⟩ (by decide +kernel)

theorem p10240209542153 : Nat.Prime 10240209542153 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280026192769])
    ⟨p2,p2,p2,p1280026192769,True.intro⟩ (by decide +kernel)

theorem p10240209613903 : Nat.Prime 10240209613903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,17,179,560861519])
    ⟨p2,p3,p17,p179,p560861519,True.intro⟩ (by decide +kernel)

theorem p10240209613937 : Nat.Prime 10240209613937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,17,41,227,773,5233])
    ⟨p2,p2,p2,p2,p17,p41,p227,p773,p5233,True.intro⟩ (by decide +kernel)

theorem p10240209620671 : Nat.Prime 10240209620671 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,341340320689])
    ⟨p2,p3,p5,p341340320689,True.intro⟩ (by decide +kernel)

theorem p10240209620723 : Nat.Prime 10240209620723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120104810361])
    ⟨p2,p5120104810361,True.intro⟩ (by decide +kernel)

theorem p10240209624247 : Nat.Prime 10240209624247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,23,10600631081])
    ⟨p2,p3,p7,p23,p10600631081,True.intro⟩ (by decide +kernel)

theorem p10240209624383 : Nat.Prime 10240209624383 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,31,827,1123,177841])
    ⟨p2,p31,p827,p1123,p177841,True.intro⟩ (by decide +kernel)

theorem p10240209624707 : Nat.Prime 10240209624707 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,29,101,76003159])
    ⟨p2,p23,p29,p101,p76003159,True.intro⟩ (by decide +kernel)

theorem p10240209624781 : Nat.Prime 10240209624781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,151,125585107])
    ⟨p2,p2,p3,p3,p3,p5,p151,p125585107,True.intro⟩ (by decide +kernel)

theorem p10240209624917 : Nat.Prime 10240209624917 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,163,15705842983])
    ⟨p2,p2,p163,p15705842983,True.intro⟩ (by decide +kernel)

theorem p10240209625747 : Nat.Prime 10240209625747 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,31,67,821714783])
    ⟨p2,p3,p31,p67,p821714783,True.intro⟩ (by decide +kernel)

theorem p10240209626443 : Nat.Prime 10240209626443 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1231,1386435097])
    ⟨p2,p3,p1231,p1386435097,True.intro⟩ (by decide +kernel)

theorem p10240209631237 : Nat.Prime 10240209631237 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,13,19,10831,318979])
    ⟨p2,p2,p3,p13,p19,p10831,p318979,True.intro⟩ (by decide +kernel)

theorem p10240209633211 : Nat.Prime 10240209633211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,341340321107])
    ⟨p2,p3,p5,p341340321107,True.intro⟩ (by decide +kernel)

theorem p10240209653129 : Nat.Prime 10240209653129 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,2,2,7,7,13,2009460293])
    ⟨p2,p2,p2,p7,p7,p13,p2009460293,True.intro⟩ (by decide +kernel)

theorem p10240209660271 : Nat.Prime 10240209660271 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,341340322009])
    ⟨p2,p3,p5,p341340322009,True.intro⟩ (by decide +kernel)

theorem p10240209678697 : Nat.Prime 10240209678697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426675403279])
    ⟨p2,p2,p2,p3,p426675403279,True.intro⟩ (by decide +kernel)

theorem p10240209681311 : Nat.Prime 10240209681311 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,5,7,47,3112525739])
    ⟨p2,p5,p7,p47,p3112525739,True.intro⟩ (by decide +kernel)

theorem p10240209695693 : Nat.Prime 10240209695693 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,47,44029,1237121])
    ⟨p2,p2,p47,p44029,p1237121,True.intro⟩ (by decide +kernel)

theorem p10240209784691 : Nat.Prime 10240209784691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,101,10138821569])
    ⟨p2,p5,p101,p10138821569,True.intro⟩ (by decide +kernel)

theorem p10240209859001 : Nat.Prime 10240209859001 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,5,11,199,4678031])
    ⟨p2,p2,p2,p5,p5,p5,p11,p199,p4678031,True.intro⟩ (by decide +kernel)

theorem p10240209861313 : Nat.Prime 10240209861313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,53334426361])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53334426361,True.intro⟩ (by decide +kernel)

theorem p10240209862301 : Nat.Prime 10240209862301 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,5,5,11,12011,775063])
    ⟨p2,p2,p5,p5,p11,p12011,p775063,True.intro⟩ (by decide +kernel)

theorem p10240209874633 : Nat.Prime 10240209874633 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,127,163,20611343])
    ⟨p2,p2,p2,p3,p127,p163,p20611343,True.intro⟩ (by decide +kernel)

theorem p10240209878581 : Nat.Prime 10240209878581 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,3,3,5,11,23,109,229217])
    ⟨p2,p2,p3,p3,p3,p3,p5,p11,p23,p109,p229217,True.intro⟩ (by decide +kernel)

theorem p10240209888373 : Nat.Prime 10240209888373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,61,3049,1529393])
    ⟨p2,p2,p3,p3,p61,p3049,p1529393,True.intro⟩ (by decide +kernel)

theorem p10240209900337 : Nat.Prime 10240209900337 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,13,32119,510931])
    ⟨p2,p2,p2,p2,p3,p13,p32119,p510931,True.intro⟩ (by decide +kernel)

theorem p10240209907987 : Nat.Prime 10240209907987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,229,709,1831,5741])
    ⟨p2,p3,p229,p709,p1831,p5741,True.intro⟩ (by decide +kernel)

theorem p10240209922093 : Nat.Prime 10240209922093 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,41,53,251,349,4483])
    ⟨p2,p2,p3,p41,p53,p251,p349,p4483,True.intro⟩ (by decide +kernel)

theorem p10240209924949 : Nat.Prime 10240209924949 :=
  prime_packet (g:=18) (width:=45) (qs:=[2,2,3,3,23,37,97,3445919])
    ⟨p2,p2,p3,p3,p23,p37,p97,p3445919,True.intro⟩ (by decide +kernel)

theorem p10240209976823 : Nat.Prime 10240209976823 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,37,61,271,170837])
    ⟨p2,p7,p7,p37,p61,p271,p170837,True.intro⟩ (by decide +kernel)

theorem p10240209979679 : Nat.Prime 10240209979679 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,731443569977])
    ⟨p2,p7,p731443569977,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
