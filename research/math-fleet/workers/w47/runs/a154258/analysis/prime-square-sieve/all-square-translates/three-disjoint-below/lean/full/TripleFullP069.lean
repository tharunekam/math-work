import AllSquareTriples
import TripleFullP000
import TripleFullP034
import TripleFullP010
import TripleFullP012
import TripleFullP007
import TripleFullP047
import TripleFullP003
import TripleFullP061
import TripleFullP001
import TripleFullP052
import TripleFullP002
import TripleFullP038
import TripleFullP026
import TripleFullP004
import TripleFullP005
import TripleFullP053
import TripleFullP036
import TripleFullP011
import TripleFullP032
import TripleFullP020
import TripleFullP021
import TripleFullP017
import TripleFullP041
import TripleFullP015
import TripleFullP016
import TripleFullP008
import TripleFullP033
import TripleFullP039
import TripleFullP037
import TripleFullP027
import TripleFullP025

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p968729 : Nat.Prime 968729 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,17,17,419])
    ⟨p2,p2,p2,p17,p17,p419,True.intro⟩ (by decide +kernel)

theorem p969713 : Nat.Prime 969713 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,60607])
    ⟨p2,p2,p2,p2,p60607,True.intro⟩ (by decide +kernel)

theorem p970441 : Nat.Prime 970441 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,5,8087])
    ⟨p2,p2,p2,p3,p5,p8087,True.intro⟩ (by decide +kernel)

theorem p970633 : Nat.Prime 970633 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,3,3,13,17,61])
    ⟨p2,p2,p2,p3,p3,p13,p17,p61,True.intro⟩ (by decide +kernel)

theorem p971429 : Nat.Prime 971429 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,23,10559])
    ⟨p2,p2,p23,p10559,True.intro⟩ (by decide +kernel)

theorem p971821 : Nat.Prime 971821 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,3,3,5,5399])
    ⟨p2,p2,p3,p3,p5,p5399,True.intro⟩ (by decide +kernel)

theorem p971899 : Nat.Prime 971899 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,161983])
    ⟨p2,p3,p161983,True.intro⟩ (by decide +kernel)

theorem p973727 : Nat.Prime 973727 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,13,17,2203])
    ⟨p2,p13,p17,p2203,True.intro⟩ (by decide +kernel)

theorem p974147 : Nat.Prime 974147 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,487073])
    ⟨p2,p487073,True.intro⟩ (by decide +kernel)

theorem p974713 : Nat.Prime 974713 :=
  prime_packet (g:=15) (width:=21) (qs:=[2,2,2,3,17,2389])
    ⟨p2,p2,p2,p3,p17,p2389,True.intro⟩ (by decide +kernel)

theorem p975053 : Nat.Prime 975053 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,13,17,1103])
    ⟨p2,p2,p13,p17,p1103,True.intro⟩ (by decide +kernel)

theorem p975257 : Nat.Prime 975257 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,17,71,101])
    ⟨p2,p2,p2,p17,p71,p101,True.intro⟩ (by decide +kernel)

theorem p978269 : Nat.Prime 978269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,244567])
    ⟨p2,p2,p244567,True.intro⟩ (by decide +kernel)

theorem p979883 : Nat.Prime 979883 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,489941])
    ⟨p2,p489941,True.intro⟩ (by decide +kernel)

theorem p980173 : Nat.Prime 980173 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,19,1433])
    ⟨p2,p2,p3,p3,p19,p1433,True.intro⟩ (by decide +kernel)

theorem p981493 : Nat.Prime 981493 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,89,919])
    ⟨p2,p2,p3,p89,p919,True.intro⟩ (by decide +kernel)

theorem p983173 : Nat.Prime 983173 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,81931])
    ⟨p2,p2,p3,p81931,True.intro⟩ (by decide +kernel)

theorem p984667 : Nat.Prime 984667 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,29,5659])
    ⟨p2,p3,p29,p5659,True.intro⟩ (by decide +kernel)

theorem p984931 : Nat.Prime 984931 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,5,32831])
    ⟨p2,p3,p5,p32831,True.intro⟩ (by decide +kernel)

theorem p985487 : Nat.Prime 985487 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,149,3307])
    ⟨p2,p149,p3307,True.intro⟩ (by decide +kernel)

theorem p986369 : Nat.Prime 986369 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,2,3853])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3853,True.intro⟩ (by decide +kernel)

theorem p987101 : Nat.Prime 987101 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,5,9871])
    ⟨p2,p2,p5,p5,p9871,True.intro⟩ (by decide +kernel)

theorem p989477 : Nat.Prime 989477 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,247369])
    ⟨p2,p2,p247369,True.intro⟩ (by decide +kernel)

theorem p990397 : Nat.Prime 990397 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,3,3,11,41,61])
    ⟨p2,p2,p3,p3,p11,p41,p61,True.intro⟩ (by decide +kernel)

theorem p990767 : Nat.Prime 990767 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,70769])
    ⟨p2,p7,p70769,True.intro⟩ (by decide +kernel)

theorem p991127 : Nat.Prime 991127 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,495563])
    ⟨p2,p495563,True.intro⟩ (by decide +kernel)

theorem p991201 : Nat.Prime 991201 :=
  prime_packet (g:=29) (width:=21) (qs:=[2,2,2,2,2,3,5,5,7,59])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p7,p59,True.intro⟩ (by decide +kernel)

theorem p991871 : Nat.Prime 991871 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,11,71,127])
    ⟨p2,p5,p11,p71,p127,True.intro⟩ (by decide +kernel)

theorem p992357 : Nat.Prime 992357 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,248089])
    ⟨p2,p2,p248089,True.intro⟩ (by decide +kernel)

theorem p993493 : Nat.Prime 993493 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,3,9199])
    ⟨p2,p2,p3,p3,p3,p9199,True.intro⟩ (by decide +kernel)

theorem p993703 : Nat.Prime 993703 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,3,165617])
    ⟨p2,p3,p165617,True.intro⟩ (by decide +kernel)

theorem p994561 : Nat.Prime 994561 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,2,2,2,2,2,2,2,3,5,7,37])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p994657 : Nat.Prime 994657 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,13,797])
    ⟨p2,p2,p2,p2,p2,p3,p13,p797,True.intro⟩ (by decide +kernel)

theorem p995377 : Nat.Prime 995377 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,3,89,233])
    ⟨p2,p2,p2,p2,p3,p89,p233,True.intro⟩ (by decide +kernel)

theorem p996461 : Nat.Prime 996461 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,49823])
    ⟨p2,p2,p5,p49823,True.intro⟩ (by decide +kernel)

theorem p997589 : Nat.Prime 997589 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,249397])
    ⟨p2,p2,p249397,True.intro⟩ (by decide +kernel)

theorem p998213 : Nat.Prime 998213 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,163,1531])
    ⟨p2,p2,p163,p1531,True.intro⟩ (by decide +kernel)

theorem p998399 : Nat.Prime 998399 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,59,8461])
    ⟨p2,p59,p8461,True.intro⟩ (by decide +kernel)

theorem p998813 : Nat.Prime 998813 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,249703])
    ⟨p2,p2,p249703,True.intro⟩ (by decide +kernel)

theorem p999371 : Nat.Prime 999371 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,37,37,73])
    ⟨p2,p5,p37,p37,p73,True.intro⟩ (by decide +kernel)

theorem p999541 : Nat.Prime 999541 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,3,3,5,617])
    ⟨p2,p2,p3,p3,p3,p3,p5,p617,True.intro⟩ (by decide +kernel)

theorem p1000033 : Nat.Prime 1000033 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,11,947])
    ⟨p2,p2,p2,p2,p2,p3,p11,p947,True.intro⟩ (by decide +kernel)

theorem p1000679 : Nat.Prime 1000679 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,7,7,10211])
    ⟨p2,p7,p7,p10211,True.intro⟩ (by decide +kernel)

theorem p1001279 : Nat.Prime 1001279 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,683,733])
    ⟨p2,p683,p733,True.intro⟩ (by decide +kernel)

theorem p1001911 : Nat.Prime 1001911 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,3,5,7,13,367])
    ⟨p2,p3,p5,p7,p13,p367,True.intro⟩ (by decide +kernel)

theorem p1002577 : Nat.Prime 1002577 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,3,20887])
    ⟨p2,p2,p2,p2,p3,p20887,True.intro⟩ (by decide +kernel)

theorem p1004209 : Nat.Prime 1004209 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,2,2,2,3,20921])
    ⟨p2,p2,p2,p2,p3,p20921,True.intro⟩ (by decide +kernel)

theorem p1004687 : Nat.Prime 1004687 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,23,21841])
    ⟨p2,p23,p21841,True.intro⟩ (by decide +kernel)

theorem p1009901 : Nat.Prime 1009901 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,5,10099])
    ⟨p2,p2,p5,p5,p10099,True.intro⟩ (by decide +kernel)

theorem p1010579 : Nat.Prime 1010579 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,439,1151])
    ⟨p2,p439,p1151,True.intro⟩ (by decide +kernel)

theorem p1011917 : Nat.Prime 1011917 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,252979])
    ⟨p2,p2,p252979,True.intro⟩ (by decide +kernel)

theorem p1012159 : Nat.Prime 1012159 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,3,7,29,277])
    ⟨p2,p3,p3,p7,p29,p277,True.intro⟩ (by decide +kernel)

theorem p1012981 : Nat.Prime 1012981 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,5,16883])
    ⟨p2,p2,p3,p5,p16883,True.intro⟩ (by decide +kernel)

theorem p1016573 : Nat.Prime 1016573 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,79,3217])
    ⟨p2,p2,p79,p3217,True.intro⟩ (by decide +kernel)

theorem p1018817 : Nat.Prime 1018817 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,15919])
    ⟨p2,p2,p2,p2,p2,p2,p15919,True.intro⟩ (by decide +kernel)

theorem p1019069 : Nat.Prime 1019069 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,107,2381])
    ⟨p2,p2,p107,p2381,True.intro⟩ (by decide +kernel)

theorem p1019839 : Nat.Prime 1019839 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,31,5483])
    ⟨p2,p3,p31,p5483,True.intro⟩ (by decide +kernel)

theorem p1020431 : Nat.Prime 1020431 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,102043])
    ⟨p2,p5,p102043,True.intro⟩ (by decide +kernel)

theorem p1020967 : Nat.Prime 1020967 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,263,647])
    ⟨p2,p3,p263,p647,True.intro⟩ (by decide +kernel)

theorem p1022503 : Nat.Prime 1022503 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,13,13109])
    ⟨p2,p3,p13,p13109,True.intro⟩ (by decide +kernel)

theorem p1022929 : Nat.Prime 1022929 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,3,101,211])
    ⟨p2,p2,p2,p2,p3,p101,p211,True.intro⟩ (by decide +kernel)

theorem p1023499 : Nat.Prime 1023499 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,7,8123])
    ⟨p2,p3,p3,p7,p8123,True.intro⟩ (by decide +kernel)

theorem p1023947 : Nat.Prime 1023947 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,11,61,109])
    ⟨p2,p7,p11,p61,p109,True.intro⟩ (by decide +kernel)

theorem p1024031 : Nat.Prime 1024031 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,7,14629])
    ⟨p2,p5,p7,p14629,True.intro⟩ (by decide +kernel)

theorem p1024931 : Nat.Prime 1024931 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,17,6029])
    ⟨p2,p5,p17,p6029,True.intro⟩ (by decide +kernel)

theorem p1025551 : Nat.Prime 1025551 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,5,5,43,53])
    ⟨p2,p3,p3,p5,p5,p43,p53,True.intro⟩ (by decide +kernel)

theorem p1025767 : Nat.Prime 1025767 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,7,7,1163])
    ⟨p2,p3,p3,p7,p7,p1163,True.intro⟩ (by decide +kernel)

theorem p1026101 : Nat.Prime 1026101 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,5,31,331])
    ⟨p2,p2,p5,p5,p31,p331,True.intro⟩ (by decide +kernel)

theorem p1026847 : Nat.Prime 1026847 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,57047])
    ⟨p2,p3,p3,p57047,True.intro⟩ (by decide +kernel)

theorem p1026853 : Nat.Prime 1026853 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,85571])
    ⟨p2,p2,p3,p85571,True.intro⟩ (by decide +kernel)

theorem p1028023 : Nat.Prime 1028023 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,31,5527])
    ⟨p2,p3,p31,p5527,True.intro⟩ (by decide +kernel)

theorem p1032221 : Nat.Prime 1032221 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,7,73,101])
    ⟨p2,p2,p5,p7,p73,p101,True.intro⟩ (by decide +kernel)

theorem p1032497 : Nat.Prime 1032497 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,47,1373])
    ⟨p2,p2,p2,p2,p47,p1373,True.intro⟩ (by decide +kernel)

theorem p1037401 : Nat.Prime 1037401 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,3,5,5,7,13,19])
    ⟨p2,p2,p2,p3,p5,p5,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p1039607 : Nat.Prime 1039607 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,519803])
    ⟨p2,p519803,True.intro⟩ (by decide +kernel)

theorem p1040747 : Nat.Prime 1040747 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,79,941])
    ⟨p2,p7,p79,p941,True.intro⟩ (by decide +kernel)

theorem p1041737 : Nat.Prime 1041737 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,197,661])
    ⟨p2,p2,p2,p197,p661,True.intro⟩ (by decide +kernel)

theorem p1042577 : Nat.Prime 1042577 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,17,3833])
    ⟨p2,p2,p2,p2,p17,p3833,True.intro⟩ (by decide +kernel)

theorem p1044739 : Nat.Prime 1044739 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,3,6449])
    ⟨p2,p3,p3,p3,p3,p6449,True.intro⟩ (by decide +kernel)

theorem p1047989 : Nat.Prime 1047989 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,37,73,97])
    ⟨p2,p2,p37,p73,p97,True.intro⟩ (by decide +kernel)

theorem p1050713 : Nat.Prime 1050713 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,13,10103])
    ⟨p2,p2,p2,p13,p10103,True.intro⟩ (by decide +kernel)

theorem p1053071 : Nat.Prime 1053071 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,5,31,43,79])
    ⟨p2,p5,p31,p43,p79,True.intro⟩ (by decide +kernel)

theorem p1054267 : Nat.Prime 1054267 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,29,73,83])
    ⟨p2,p3,p29,p73,p83,True.intro⟩ (by decide +kernel)

theorem p1055303 : Nat.Prime 1055303 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,31,17021])
    ⟨p2,p31,p17021,True.intro⟩ (by decide +kernel)

theorem p1056353 : Nat.Prime 1056353 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,11,3001])
    ⟨p2,p2,p2,p2,p2,p11,p3001,True.intro⟩ (by decide +kernel)

theorem p1057033 : Nat.Prime 1057033 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,3,53,277])
    ⟨p2,p2,p2,p3,p3,p53,p277,True.intro⟩ (by decide +kernel)

theorem p1058639 : Nat.Prime 1058639 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,7,75617])
    ⟨p2,p7,p75617,True.intro⟩ (by decide +kernel)

theorem p1058731 : Nat.Prime 1058731 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,35291])
    ⟨p2,p3,p5,p35291,True.intro⟩ (by decide +kernel)

theorem p1059467 : Nat.Prime 1059467 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,197,2689])
    ⟨p2,p197,p2689,True.intro⟩ (by decide +kernel)

theorem p1060427 : Nat.Prime 1060427 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,17,31189])
    ⟨p2,p17,p31189,True.intro⟩ (by decide +kernel)

theorem p1063351 : Nat.Prime 1063351 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,3,5,5,17,139])
    ⟨p2,p3,p3,p5,p5,p17,p139,True.intro⟩ (by decide +kernel)

theorem p1066343 : Nat.Prime 1066343 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,17,79,397])
    ⟨p2,p17,p79,p397,True.intro⟩ (by decide +kernel)

theorem p1067207 : Nat.Prime 1067207 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,7,31,2459])
    ⟨p2,p7,p31,p2459,True.intro⟩ (by decide +kernel)

theorem p1067491 : Nat.Prime 1067491 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,5,29,409])
    ⟨p2,p3,p3,p5,p29,p409,True.intro⟩ (by decide +kernel)

theorem p1068019 : Nat.Prime 1068019 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,7,59,431])
    ⟨p2,p3,p7,p59,p431,True.intro⟩ (by decide +kernel)

theorem p1069303 : Nat.Prime 1069303 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,13,13709])
    ⟨p2,p3,p13,p13709,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
