import AllSquareTriples
import TripleFullP000
import TripleFullP141
import TripleFullP109
import TripleFullP023
import TripleFullP028
import TripleFullP001
import TripleFullP110
import TripleFullP004
import TripleFullP104
import TripleFullP139
import TripleFullP041
import TripleFullP047
import TripleFullP051
import TripleFullP058
import TripleFullP063
import TripleFullP079
import TripleFullP123
import TripleFullP017
import TripleFullP102
import TripleFullP129
import TripleFullP119
import TripleFullP002
import TripleFullP009
import TripleFullP081
import TripleFullP133
import TripleFullP122
import TripleFullP136
import TripleFullP097
import TripleFullP061
import TripleFullP140
import TripleFullP013
import TripleFullP111
import TripleFullP008
import TripleFullP113
import TripleFullP090
import TripleFullP005
import TripleFullP036
import TripleFullP127
import TripleFullP064
import TripleFullP025
import TripleFullP077
import TripleFullP003
import TripleFullP029
import TripleFullP087
import TripleFullP098
import TripleFullP035
import TripleFullP069
import TripleFullP117
import TripleFullP006
import TripleFullP082
import TripleFullP138
import TripleFullP114
import TripleFullP049
import TripleFullP103
import TripleFullP105
import TripleFullP131
import TripleFullP038
import TripleFullP055
import TripleFullP060
import TripleFullP020
import TripleFullP021
import TripleFullP075
import TripleFullP057
import TripleFullP054
import TripleFullP019
import TripleFullP121
import TripleFullP014
import TripleFullP091
import TripleFullP125
import TripleFullP088
import TripleFullP039
import TripleFullP042
import TripleFullP016
import TripleFullP106
import TripleFullP095
import TripleFullP018
import TripleFullP078
import TripleFullP132
import TripleFullP137
import TripleFullP015
import TripleFullP099
import TripleFullP032
import TripleFullP124
import TripleFullP089

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240170108023 : Nat.Prime 10240170108023 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120085054011])
    ⟨p2,p5120085054011,True.intro⟩ (by decide +kernel)

theorem p10240170108193 : Nat.Prime 10240170108193 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,3,3,103,345205303])
    ⟨p2,p2,p2,p2,p2,p3,p3,p103,p345205303,True.intro⟩ (by decide +kernel)

theorem p10240170108607 : Nat.Prime 10240170108607 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,191,26371,37649])
    ⟨p2,p3,p3,p3,p191,p26371,p37649,True.intro⟩ (by decide +kernel)

theorem p10240170115943 : Nat.Prime 10240170115943 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,1049,375455383])
    ⟨p2,p13,p1049,p375455383,True.intro⟩ (by decide +kernel)

theorem p10240170250489 : Nat.Prime 10240170250489 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,3359,127024043])
    ⟨p2,p2,p2,p3,p3359,p127024043,True.intro⟩ (by decide +kernel)

theorem p10240170254563 : Nat.Prime 10240170254563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706695042427])
    ⟨p2,p3,p1706695042427,True.intro⟩ (by decide +kernel)

theorem p10240170258473 : Nat.Prime 10240170258473 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,11,101693,163469])
    ⟨p2,p2,p2,p7,p11,p101693,p163469,True.intro⟩ (by decide +kernel)

theorem p10240170259139 : Nat.Prime 10240170259139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,59,222113,390707])
    ⟨p2,p59,p222113,p390707,True.intro⟩ (by decide +kernel)

theorem p10240170268039 : Nat.Prime 10240170268039 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,602717,2831669])
    ⟨p2,p3,p602717,p2831669,True.intro⟩ (by decide +kernel)

theorem p10240170275957 : Nat.Prime 10240170275957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,421,6080861209])
    ⟨p2,p2,p421,p6080861209,True.intro⟩ (by decide +kernel)

theorem p10240170308777 : Nat.Prime 10240170308777 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,15733,81359009])
    ⟨p2,p2,p2,p15733,p81359009,True.intro⟩ (by decide +kernel)

theorem p10240170315553 : Nat.Prime 10240170315553 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,35556146929])
    ⟨p2,p2,p2,p2,p2,p3,p3,p35556146929,True.intro⟩ (by decide +kernel)

theorem p10240170317479 : Nat.Prime 10240170317479 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,79,2400414983])
    ⟨p2,p3,p3,p3,p79,p2400414983,True.intro⟩ (by decide +kernel)

theorem p10240170324799 : Nat.Prime 10240170324799 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,101,1483,1511,7541])
    ⟨p2,p3,p101,p1483,p1511,p7541,True.intro⟩ (by decide +kernel)

theorem p10240170328369 : Nat.Prime 10240170328369 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,19,991,3776743])
    ⟨p2,p2,p2,p2,p3,p3,p19,p991,p3776743,True.intro⟩ (by decide +kernel)

theorem p10240170371777 : Nat.Prime 10240170371777 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,160002662059])
    ⟨p2,p2,p2,p2,p2,p2,p160002662059,True.intro⟩ (by decide +kernel)

theorem p10240170372869 : Nat.Prime 10240170372869 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,439,5831532103])
    ⟨p2,p2,p439,p5831532103,True.intro⟩ (by decide +kernel)

theorem p10240170391463 : Nat.Prime 10240170391463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,465462290521])
    ⟨p2,p11,p465462290521,True.intro⟩ (by decide +kernel)

theorem p10240170392453 : Nat.Prime 10240170392453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,11,13,2557485113])
    ⟨p2,p2,p7,p11,p13,p2557485113,True.intro⟩ (by decide +kernel)

theorem p10240170392461 : Nat.Prime 10240170392461 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,170669506541])
    ⟨p2,p2,p3,p5,p170669506541,True.intro⟩ (by decide +kernel)

theorem p10240170393433 : Nat.Prime 10240170393433 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,1663,36652673])
    ⟨p2,p2,p2,p3,p7,p1663,p36652673,True.intro⟩ (by decide +kernel)

theorem p10240170399211 : Nat.Prime 10240170399211 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,571,1217,491201])
    ⟨p2,p3,p5,p571,p1217,p491201,True.intro⟩ (by decide +kernel)

theorem p10240170426989 : Nat.Prime 10240170426989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560042606747])
    ⟨p2,p2,p2560042606747,True.intro⟩ (by decide +kernel)

theorem p10240170446747 : Nat.Prime 10240170446747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11681,438325933])
    ⟨p2,p11681,p438325933,True.intro⟩ (by decide +kernel)

theorem p10240170467453 : Nat.Prime 10240170467453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,347,7377644429])
    ⟨p2,p2,p347,p7377644429,True.intro⟩ (by decide +kernel)

theorem p10240170480227 : Nat.Prime 10240170480227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,6761,757297033])
    ⟨p2,p6761,p757297033,True.intro⟩ (by decide +kernel)

theorem p10240170481447 : Nat.Prime 10240170481447 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,223,613,12485059])
    ⟨p2,p3,p223,p613,p12485059,True.intro⟩ (by decide +kernel)

theorem p10240170567779 : Nat.Prime 10240170567779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,103,173,4027,71353])
    ⟨p2,p103,p173,p4027,p71353,True.intro⟩ (by decide +kernel)

theorem p10240170611851 : Nat.Prime 10240170611851 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,5,22755934693])
    ⟨p2,p3,p3,p5,p5,p22755934693,True.intro⟩ (by decide +kernel)

theorem p10240170619891 : Nat.Prime 10240170619891 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,79,6703,644599])
    ⟨p2,p3,p5,p79,p6703,p644599,True.intro⟩ (by decide +kernel)

theorem p10240170622501 : Nat.Prime 10240170622501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,5,5,7,13,67,223939])
    ⟨p2,p2,p3,p5,p5,p5,p5,p7,p13,p67,p223939,True.intro⟩ (by decide +kernel)

theorem p10240170625441 : Nat.Prime 10240170625441 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,2,2,2,2,3,3,3,5,7,359,863,1093])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p7,p359,p863,p1093,True.intro⟩ (by decide +kernel)

theorem p10240170629177 : Nat.Prime 10240170629177 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,19,30781,2188673])
    ⟨p2,p2,p2,p19,p30781,p2188673,True.intro⟩ (by decide +kernel)

theorem p10240170632651 : Nat.Prime 10240170632651 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,7,37,113,2381,2939])
    ⟨p2,p5,p5,p7,p37,p113,p2381,p2939,True.intro⟩ (by decide +kernel)

theorem p10240170650933 : Nat.Prime 10240170650933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1049,2440460117])
    ⟨p2,p2,p1049,p2440460117,True.intro⟩ (by decide +kernel)

theorem p10240170689549 : Nat.Prime 10240170689549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560042672387])
    ⟨p2,p2,p2560042672387,True.intro⟩ (by decide +kernel)

theorem p10240170697411 : Nat.Prime 10240170697411 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,41221,8280707])
    ⟨p2,p3,p5,p41221,p8280707,True.intro⟩ (by decide +kernel)

theorem p10240170710027 : Nat.Prime 10240170710027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,257,563,35386343])
    ⟨p2,p257,p563,p35386343,True.intro⟩ (by decide +kernel)

theorem p10240170756631 : Nat.Prime 10240170756631 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,7523,45372727])
    ⟨p2,p3,p5,p7523,p45372727,True.intro⟩ (by decide +kernel)

theorem p10240170764713 : Nat.Prime 10240170764713 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,7,62921,968729])
    ⟨p2,p2,p2,p3,p7,p62921,p968729,True.intro⟩ (by decide +kernel)

theorem p10240170765511 : Nat.Prime 10240170765511 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,31,1572990901])
    ⟨p2,p3,p5,p7,p31,p1572990901,True.intro⟩ (by decide +kernel)

theorem p10240170767129 : Nat.Prime 10240170767129 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,59,4951,4381999])
    ⟨p2,p2,p2,p59,p4951,p4381999,True.intro⟩ (by decide +kernel)

theorem p10240170767569 : Nat.Prime 10240170767569 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,3,3,7,89,2999,4229])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p7,p89,p2999,p4229,True.intro⟩ (by decide +kernel)

theorem p10240170772457 : Nat.Prime 10240170772457 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280021346557])
    ⟨p2,p2,p2,p1280021346557,True.intro⟩ (by decide +kernel)

theorem p10240170790181 : Nat.Prime 10240170790181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,569,899839261])
    ⟨p2,p2,p5,p569,p899839261,True.intro⟩ (by decide +kernel)

theorem p10240170798271 : Nat.Prime 10240170798271 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,293,877,189767])
    ⟨p2,p3,p5,p7,p293,p877,p189767,True.intro⟩ (by decide +kernel)

theorem p10240170806023 : Nat.Prime 10240170806023 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,16061,106263317])
    ⟨p2,p3,p16061,p106263317,True.intro⟩ (by decide +kernel)

theorem p10240170818833 : Nat.Prime 10240170818833 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,89,799014577])
    ⟨p2,p2,p2,p2,p3,p3,p89,p799014577,True.intro⟩ (by decide +kernel)

theorem p10240170902497 : Nat.Prime 10240170902497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,349,101880083])
    ⟨p2,p2,p2,p2,p2,p3,p3,p349,p101880083,True.intro⟩ (by decide +kernel)

theorem p10240170919499 : Nat.Prime 10240170919499 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,13,53,61,1871,65111])
    ⟨p2,p13,p53,p61,p1871,p65111,True.intro⟩ (by decide +kernel)

theorem p10240170937207 : Nat.Prime 10240170937207 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,3,7,1553,156995231])
    ⟨p2,p3,p7,p1553,p156995231,True.intro⟩ (by decide +kernel)

theorem p10240170941323 : Nat.Prime 10240170941323 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,81271197947])
    ⟨p2,p3,p3,p7,p81271197947,True.intro⟩ (by decide +kernel)

theorem p10240170947983 : Nat.Prime 10240170947983 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,3,277,684594929])
    ⟨p2,p3,p3,p3,p277,p684594929,True.intro⟩ (by decide +kernel)

theorem p10240170973787 : Nat.Prime 10240170973787 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,17,81157,285469])
    ⟨p2,p13,p17,p81157,p285469,True.intro⟩ (by decide +kernel)

theorem p10240170973789 : Nat.Prime 10240170973789 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,7,61,4483,445789])
    ⟨p2,p2,p3,p7,p61,p4483,p445789,True.intro⟩ (by decide +kernel)

theorem p10240170994477 : Nat.Prime 10240170994477 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,3,31,113,1319,20521])
    ⟨p2,p2,p3,p3,p3,p31,p113,p1319,p20521,True.intro⟩ (by decide +kernel)

theorem p10240171066751 : Nat.Prime 10240171066751 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,5,5,21713,1886459])
    ⟨p2,p5,p5,p5,p21713,p1886459,True.intro⟩ (by decide +kernel)

theorem p10240171082767 : Nat.Prime 10240171082767 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,211,898733639])
    ⟨p2,p3,p3,p3,p211,p898733639,True.intro⟩ (by decide +kernel)

theorem p10240171090273 : Nat.Prime 10240171090273 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,3,3,11527,342733])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p11527,p342733,True.intro⟩ (by decide +kernel)

theorem p10240171136809 : Nat.Prime 10240171136809 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3371,126571877])
    ⟨p2,p2,p2,p3,p3371,p126571877,True.intro⟩ (by decide +kernel)

theorem p10240171137089 : Nat.Prime 10240171137089 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,17,43,773,283159])
    ⟨p2,p2,p2,p2,p2,p2,p17,p43,p773,p283159,True.intro⟩ (by decide +kernel)

theorem p10240171138663 : Nat.Prime 10240171138663 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,37,19213,2400817])
    ⟨p2,p3,p37,p19213,p2400817,True.intro⟩ (by decide +kernel)

theorem p10240171138721 : Nat.Prime 10240171138721 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,17,3764768801])
    ⟨p2,p2,p2,p2,p2,p5,p17,p3764768801,True.intro⟩ (by decide +kernel)

theorem p10240171138763 : Nat.Prime 10240171138763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,79,509,6173,20627])
    ⟨p2,p79,p509,p6173,p20627,True.intro⟩ (by decide +kernel)

theorem p10240171138807 : Nat.Prime 10240171138807 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,23,29,151,2420779])
    ⟨p2,p3,p7,p23,p29,p151,p2420779,True.intro⟩ (by decide +kernel)

theorem p10240171138831 : Nat.Prime 10240171138831 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,5,39383,8667167])
    ⟨p2,p3,p5,p39383,p8667167,True.intro⟩ (by decide +kernel)

theorem p10240171139899 : Nat.Prime 10240171139899 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,7,577,3769,12457])
    ⟨p2,p3,p3,p3,p7,p577,p3769,p12457,True.intro⟩ (by decide +kernel)

theorem p10240171149469 : Nat.Prime 10240171149469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,61,73,14741101])
    ⟨p2,p2,p3,p13,p61,p73,p14741101,True.intro⟩ (by decide +kernel)

theorem p10240171192807 : Nat.Prime 10240171192807 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706695198801])
    ⟨p2,p3,p1706695198801,True.intro⟩ (by decide +kernel)

theorem p10240171196209 : Nat.Prime 10240171196209 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,107,1997,998399])
    ⟨p2,p2,p2,p2,p3,p107,p1997,p998399,True.intro⟩ (by decide +kernel)

theorem p10240171213687 : Nat.Prime 10240171213687 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,131,13028207651])
    ⟨p2,p3,p131,p13028207651,True.intro⟩ (by decide +kernel)

theorem p10240171220309 : Nat.Prime 10240171220309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,571,821,1201,4547])
    ⟨p2,p2,p571,p821,p1201,p4547,True.intro⟩ (by decide +kernel)

theorem p10240171223881 : Nat.Prime 10240171223881 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,2,2,3,5,13,6564212323])
    ⟨p2,p2,p2,p3,p5,p13,p6564212323,True.intro⟩ (by decide +kernel)

theorem p10240171224379 : Nat.Prime 10240171224379 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,43,43,59,15644693])
    ⟨p2,p3,p43,p43,p59,p15644693,True.intro⟩ (by decide +kernel)

theorem p10240171224463 : Nat.Prime 10240171224463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,3,19471,9739243])
    ⟨p2,p3,p3,p3,p19471,p9739243,True.intro⟩ (by decide +kernel)

theorem p10240171224499 : Nat.Prime 10240171224499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,61,86579,107719])
    ⟨p2,p3,p3,p61,p86579,p107719,True.intro⟩ (by decide +kernel)

theorem p10240171224509 : Nat.Prime 10240171224509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,14891,171918797])
    ⟨p2,p2,p14891,p171918797,True.intro⟩ (by decide +kernel)

theorem p10240171224557 : Nat.Prime 10240171224557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,79,356105551])
    ⟨p2,p2,p7,p13,p79,p356105551,True.intro⟩ (by decide +kernel)

theorem p10240171224721 : Nat.Prime 10240171224721 :=
  prime_packet (g:=43) (width:=45) (qs:=[2,2,2,2,3,5,1667,25595309])
    ⟨p2,p2,p2,p2,p3,p5,p1667,p25595309,True.intro⟩ (by decide +kernel)

theorem p10240171225099 : Nat.Prime 10240171225099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,67,107,607,392201])
    ⟨p2,p3,p67,p107,p607,p392201,True.intro⟩ (by decide +kernel)

theorem p10240171225387 : Nat.Prime 10240171225387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,1187,4783,17683])
    ⟨p2,p3,p17,p1187,p4783,p17683,True.intro⟩ (by decide +kernel)

theorem p10240171228669 : Nat.Prime 10240171228669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,691,12163,101533])
    ⟨p2,p2,p3,p691,p12163,p101533,True.intro⟩ (by decide +kernel)

theorem p10240171292749 : Nat.Prime 10240171292749 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,43,7307,2715929])
    ⟨p2,p2,p3,p43,p7307,p2715929,True.intro⟩ (by decide +kernel)

theorem p10240171324433 : Nat.Prime 10240171324433 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,91430101111])
    ⟨p2,p2,p2,p2,p7,p91430101111,True.intro⟩ (by decide +kernel)

theorem p10240171328171 : Nat.Prime 10240171328171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,7,4817,4338449])
    ⟨p2,p5,p7,p7,p4817,p4338449,True.intro⟩ (by decide +kernel)

theorem p10240171330483 : Nat.Prime 10240171330483 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568898407249])
    ⟨p2,p3,p3,p568898407249,True.intro⟩ (by decide +kernel)

theorem p10240171374539 : Nat.Prime 10240171374539 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,13691,53424937])
    ⟨p2,p7,p13691,p53424937,True.intro⟩ (by decide +kernel)

theorem p10240171472171 : Nat.Prime 10240171472171 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,293,52501,66569])
    ⟨p2,p5,p293,p52501,p66569,True.intro⟩ (by decide +kernel)

theorem p10240171483133 : Nat.Prime 10240171483133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,69190347859])
    ⟨p2,p2,p37,p69190347859,True.intro⟩ (by decide +kernel)

theorem p10240171483261 : Nat.Prime 10240171483261 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,61,2797861061])
    ⟨p2,p2,p3,p5,p61,p2797861061,True.intro⟩ (by decide +kernel)

theorem p10240171491751 : Nat.Prime 10240171491751 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,5,5,5,13653561989])
    ⟨p2,p3,p5,p5,p5,p13653561989,True.intro⟩ (by decide +kernel)

theorem p10240171508813 : Nat.Prime 10240171508813 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,365720411029])
    ⟨p2,p2,p7,p365720411029,True.intro⟩ (by decide +kernel)

theorem p10240171510241 : Nat.Prime 10240171510241 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,7,9143010277])
    ⟨p2,p2,p2,p2,p2,p5,p7,p9143010277,True.intro⟩ (by decide +kernel)

theorem p10240171519691 : Nat.Prime 10240171519691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,17,8605186151])
    ⟨p2,p5,p7,p17,p8605186151,True.intro⟩ (by decide +kernel)

theorem p10240171529509 : Nat.Prime 10240171529509 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,3,2789,33996559])
    ⟨p2,p2,p3,p3,p3,p2789,p33996559,True.intro⟩ (by decide +kernel)

theorem p10240171537397 : Nat.Prime 10240171537397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,23,79,127,11094011])
    ⟨p2,p2,p23,p79,p127,p11094011,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
