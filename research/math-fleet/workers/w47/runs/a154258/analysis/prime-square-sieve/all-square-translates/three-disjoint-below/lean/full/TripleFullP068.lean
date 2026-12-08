import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP029
import TripleFullP042
import TripleFullP003
import TripleFullP060
import TripleFullP015
import TripleFullP037
import TripleFullP046
import TripleFullP040
import TripleFullP004
import TripleFullP043
import TripleFullP010
import TripleFullP026
import TripleFullP021
import TripleFullP006
import TripleFullP032
import TripleFullP007
import TripleFullP016
import TripleFullP002
import TripleFullP019
import TripleFullP052
import TripleFullP009
import TripleFullP038
import TripleFullP005
import TripleFullP061
import TripleFullP031
import TripleFullP014
import TripleFullP047

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p873721 : Nat.Prime 873721 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,3,3,3,5,809])
    ⟨p2,p2,p2,p3,p3,p3,p5,p809,True.intro⟩ (by decide +kernel)

theorem p876079 : Nat.Prime 876079 :=
  prime_packet (g:=14) (width:=21) (qs:=[2,3,3,7,17,409])
    ⟨p2,p3,p3,p7,p17,p409,True.intro⟩ (by decide +kernel)

theorem p878041 : Nat.Prime 878041 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,2,2,3,3,3,3,5,271])
    ⟨p2,p2,p2,p3,p3,p3,p3,p5,p271,True.intro⟩ (by decide +kernel)

theorem p878191 : Nat.Prime 878191 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,5,73,401])
    ⟨p2,p3,p5,p73,p401,True.intro⟩ (by decide +kernel)

theorem p879113 : Nat.Prime 879113 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,13,79,107])
    ⟨p2,p2,p2,p13,p79,p107,True.intro⟩ (by decide +kernel)

theorem p879539 : Nat.Prime 879539 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,39979])
    ⟨p2,p11,p39979,True.intro⟩ (by decide +kernel)

theorem p879689 : Nat.Prime 879689 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,109961])
    ⟨p2,p2,p2,p109961,True.intro⟩ (by decide +kernel)

theorem p881449 : Nat.Prime 881449 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,3,19,1933])
    ⟨p2,p2,p2,p3,p19,p1933,True.intro⟩ (by decide +kernel)

theorem p882083 : Nat.Prime 882083 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,441041])
    ⟨p2,p441041,True.intro⟩ (by decide +kernel)

theorem p882913 : Nat.Prime 882913 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,17,541])
    ⟨p2,p2,p2,p2,p2,p3,p17,p541,True.intro⟩ (by decide +kernel)

theorem p883061 : Nat.Prime 883061 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,67,659])
    ⟨p2,p2,p5,p67,p659,True.intro⟩ (by decide +kernel)

theorem p884353 : Nat.Prime 884353 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,2,3,7,7,47])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,p7,p47,True.intro⟩ (by decide +kernel)

theorem p884791 : Nat.Prime 884791 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,3,5,29,113])
    ⟨p2,p3,p3,p3,p5,p29,p113,True.intro⟩ (by decide +kernel)

theorem p886807 : Nat.Prime 886807 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,19,2593])
    ⟨p2,p3,p3,p19,p2593,True.intro⟩ (by decide +kernel)

theorem p887333 : Nat.Prime 887333 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,17,13049])
    ⟨p2,p2,p17,p13049,True.intro⟩ (by decide +kernel)

theorem p887659 : Nat.Prime 887659 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,337,439])
    ⟨p2,p3,p337,p439,True.intro⟩ (by decide +kernel)

theorem p888397 : Nat.Prime 888397 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,3,101,733])
    ⟨p2,p2,p3,p101,p733,True.intro⟩ (by decide +kernel)

theorem p890063 : Nat.Prime 890063 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,445031])
    ⟨p2,p445031,True.intro⟩ (by decide +kernel)

theorem p893653 : Nat.Prime 893653 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,74471])
    ⟨p2,p2,p3,p74471,True.intro⟩ (by decide +kernel)

theorem p894209 : Nat.Prime 894209 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,2,7,499])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p7,p499,True.intro⟩ (by decide +kernel)

theorem p894541 : Nat.Prime 894541 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,5,17,877])
    ⟨p2,p2,p3,p5,p17,p877,True.intro⟩ (by decide +kernel)

theorem p896263 : Nat.Prime 896263 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,149377])
    ⟨p2,p3,p149377,True.intro⟩ (by decide +kernel)

theorem p896771 : Nat.Prime 896771 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,7,23,557])
    ⟨p2,p5,p7,p23,p557,True.intro⟩ (by decide +kernel)

theorem p899183 : Nat.Prime 899183 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,449591])
    ⟨p2,p449591,True.intro⟩ (by decide +kernel)

theorem p899831 : Nat.Prime 899831 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,89983])
    ⟨p2,p5,p89983,True.intro⟩ (by decide +kernel)

theorem p900551 : Nat.Prime 900551 :=
  prime_packet (g:=14) (width:=21) (qs:=[2,5,5,7,31,83])
    ⟨p2,p5,p5,p7,p31,p83,True.intro⟩ (by decide +kernel)

theorem p900607 : Nat.Prime 900607 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,7,41,523])
    ⟨p2,p3,p7,p41,p523,True.intro⟩ (by decide +kernel)

theorem p900719 : Nat.Prime 900719 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,7,7,7,13,101])
    ⟨p2,p7,p7,p7,p13,p101,True.intro⟩ (by decide +kernel)

theorem p900803 : Nat.Prime 900803 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,37,37,47])
    ⟨p2,p7,p37,p37,p47,True.intro⟩ (by decide +kernel)

theorem p900821 : Nat.Prime 900821 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,73,617])
    ⟨p2,p2,p5,p73,p617,True.intro⟩ (by decide +kernel)

theorem p901489 : Nat.Prime 901489 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,2,2,2,3,7,2683])
    ⟨p2,p2,p2,p2,p3,p7,p2683,True.intro⟩ (by decide +kernel)

theorem p901931 : Nat.Prime 901931 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,19,47,101])
    ⟨p2,p5,p19,p47,p101,True.intro⟩ (by decide +kernel)

theorem p903017 : Nat.Prime 903017 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,112877])
    ⟨p2,p2,p2,p112877,True.intro⟩ (by decide +kernel)

theorem p903073 : Nat.Prime 903073 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,2,3,23,409])
    ⟨p2,p2,p2,p2,p2,p3,p23,p409,True.intro⟩ (by decide +kernel)

theorem p904073 : Nat.Prime 904073 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,13,8693])
    ⟨p2,p2,p2,p13,p8693,True.intro⟩ (by decide +kernel)

theorem p904489 : Nat.Prime 904489 :=
  prime_packet (g:=14) (width:=21) (qs:=[2,2,2,3,13,13,223])
    ⟨p2,p2,p2,p3,p13,p13,p223,True.intro⟩ (by decide +kernel)

theorem p906371 : Nat.Prime 906371 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,233,389])
    ⟨p2,p5,p233,p389,True.intro⟩ (by decide +kernel)

theorem p907229 : Nat.Prime 907229 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,32401])
    ⟨p2,p2,p7,p32401,True.intro⟩ (by decide +kernel)

theorem p907447 : Nat.Prime 907447 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,151241])
    ⟨p2,p3,p151241,True.intro⟩ (by decide +kernel)

theorem p908129 : Nat.Prime 908129 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,13,37,59])
    ⟨p2,p2,p2,p2,p2,p13,p37,p59,True.intro⟩ (by decide +kernel)

theorem p911201 : Nat.Prime 911201 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,5,5,17,67])
    ⟨p2,p2,p2,p2,p2,p5,p5,p17,p67,True.intro⟩ (by decide +kernel)

theorem p911321 : Nat.Prime 911321 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,22783])
    ⟨p2,p2,p2,p5,p22783,True.intro⟩ (by decide +kernel)

theorem p912061 : Nat.Prime 912061 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,3,3,3,3,5,563])
    ⟨p2,p2,p3,p3,p3,p3,p5,p563,True.intro⟩ (by decide +kernel)

theorem p912089 : Nat.Prime 912089 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,23,4957])
    ⟨p2,p2,p2,p23,p4957,True.intro⟩ (by decide +kernel)

theorem p912911 : Nat.Prime 912911 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,5,91291])
    ⟨p2,p5,p91291,True.intro⟩ (by decide +kernel)

theorem p915659 : Nat.Prime 915659 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,457829])
    ⟨p2,p457829,True.intro⟩ (by decide +kernel)

theorem p916057 : Nat.Prime 916057 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,3,3,3,4241])
    ⟨p2,p2,p2,p3,p3,p3,p4241,True.intro⟩ (by decide +kernel)

theorem p917327 : Nat.Prime 917327 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,458663])
    ⟨p2,p458663,True.intro⟩ (by decide +kernel)

theorem p919871 : Nat.Prime 919871 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,7,17,773])
    ⟨p2,p5,p7,p17,p773,True.intro⟩ (by decide +kernel)

theorem p920209 : Nat.Prime 920209 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,3,19,1009])
    ⟨p2,p2,p2,p2,p3,p19,p1009,True.intro⟩ (by decide +kernel)

theorem p922043 : Nat.Prime 922043 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,41911])
    ⟨p2,p11,p41911,True.intro⟩ (by decide +kernel)

theorem p922123 : Nat.Prime 922123 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,51229])
    ⟨p2,p3,p3,p51229,True.intro⟩ (by decide +kernel)

theorem p922261 : Nat.Prime 922261 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,5,19,809])
    ⟨p2,p2,p3,p5,p19,p809,True.intro⟩ (by decide +kernel)

theorem p923053 : Nat.Prime 923053 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,3,13,61,97])
    ⟨p2,p2,p3,p13,p61,p97,True.intro⟩ (by decide +kernel)

theorem p923141 : Nat.Prime 923141 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,5,101,457])
    ⟨p2,p2,p5,p101,p457,True.intro⟩ (by decide +kernel)

theorem p923617 : Nat.Prime 923617 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,3,3,1069])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p1069,True.intro⟩ (by decide +kernel)

theorem p924641 : Nat.Prime 924641 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,5,5779])
    ⟨p2,p2,p2,p2,p2,p5,p5779,True.intro⟩ (by decide +kernel)

theorem p925901 : Nat.Prime 925901 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,5,47,197])
    ⟨p2,p2,p5,p5,p47,p197,True.intro⟩ (by decide +kernel)

theorem p926689 : Nat.Prime 926689 :=
  prime_packet (g:=23) (width:=21) (qs:=[2,2,2,2,2,3,7,7,197])
    ⟨p2,p2,p2,p2,p2,p3,p7,p7,p197,True.intro⟩ (by decide +kernel)

theorem p926963 : Nat.Prime 926963 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,31,14951])
    ⟨p2,p31,p14951,True.intro⟩ (by decide +kernel)

theorem p927161 : Nat.Prime 927161 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,13,1783])
    ⟨p2,p2,p2,p5,p13,p1783,True.intro⟩ (by decide +kernel)

theorem p927313 : Nat.Prime 927313 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,3,19319])
    ⟨p2,p2,p2,p2,p3,p19319,True.intro⟩ (by decide +kernel)

theorem p927671 : Nat.Prime 927671 :=
  prime_packet (g:=23) (width:=21) (qs:=[2,5,92767])
    ⟨p2,p5,p92767,True.intro⟩ (by decide +kernel)

theorem p928651 : Nat.Prime 928651 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,3,5,5,41,151])
    ⟨p2,p3,p5,p5,p41,p151,True.intro⟩ (by decide +kernel)

theorem p930079 : Nat.Prime 930079 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,163,317])
    ⟨p2,p3,p3,p163,p317,True.intro⟩ (by decide +kernel)

theorem p931013 : Nat.Prime 931013 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,232753])
    ⟨p2,p2,p232753,True.intro⟩ (by decide +kernel)

theorem p932441 : Nat.Prime 932441 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,23311])
    ⟨p2,p2,p2,p5,p23311,True.intro⟩ (by decide +kernel)

theorem p933269 : Nat.Prime 933269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,33331])
    ⟨p2,p2,p7,p33331,True.intro⟩ (by decide +kernel)

theorem p935443 : Nat.Prime 935443 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,3,17,1019])
    ⟨p2,p3,p3,p3,p17,p1019,True.intro⟩ (by decide +kernel)

theorem p938369 : Nat.Prime 938369 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,7331])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7331,True.intro⟩ (by decide +kernel)

theorem p938537 : Nat.Prime 938537 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,17,67,103])
    ⟨p2,p2,p2,p17,p67,p103,True.intro⟩ (by decide +kernel)

theorem p940157 : Nat.Prime 940157 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,33577])
    ⟨p2,p2,p7,p33577,True.intro⟩ (by decide +kernel)

theorem p940553 : Nat.Prime 940553 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,89,1321])
    ⟨p2,p2,p2,p89,p1321,True.intro⟩ (by decide +kernel)

theorem p940781 : Nat.Prime 940781 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,17,2767])
    ⟨p2,p2,p5,p17,p2767,True.intro⟩ (by decide +kernel)

theorem p941513 : Nat.Prime 941513 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,11,13,823])
    ⟨p2,p2,p2,p11,p13,p823,True.intro⟩ (by decide +kernel)

theorem p944803 : Nat.Prime 944803 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,52489])
    ⟨p2,p3,p3,p52489,True.intro⟩ (by decide +kernel)

theorem p950269 : Nat.Prime 950269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,11,23,313])
    ⟨p2,p2,p3,p11,p23,p313,True.intro⟩ (by decide +kernel)

theorem p950723 : Nat.Prime 950723 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,19,127,197])
    ⟨p2,p19,p127,p197,True.intro⟩ (by decide +kernel)

theorem p951193 : Nat.Prime 951193 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,3,11,1201])
    ⟨p2,p2,p2,p3,p3,p11,p1201,True.intro⟩ (by decide +kernel)

theorem p951277 : Nat.Prime 951277 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,79273])
    ⟨p2,p2,p3,p79273,True.intro⟩ (by decide +kernel)

theorem p951647 : Nat.Prime 951647 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,475823])
    ⟨p2,p475823,True.intro⟩ (by decide +kernel)

theorem p952291 : Nat.Prime 952291 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,5,3527])
    ⟨p2,p3,p3,p3,p5,p3527,True.intro⟩ (by decide +kernel)

theorem p952741 : Nat.Prime 952741 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,5,67,79])
    ⟨p2,p2,p3,p3,p5,p67,p79,True.intro⟩ (by decide +kernel)

theorem p953039 : Nat.Prime 953039 :=
  prime_packet (g:=29) (width:=21) (qs:=[2,476519])
    ⟨p2,p476519,True.intro⟩ (by decide +kernel)

theorem p954221 : Nat.Prime 954221 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,5,47711])
    ⟨p2,p2,p5,p47711,True.intro⟩ (by decide +kernel)

theorem p956341 : Nat.Prime 956341 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,3,3,5,7,11,23])
    ⟨p2,p2,p3,p3,p3,p5,p7,p11,p23,True.intro⟩ (by decide +kernel)

theorem p958481 : Nat.Prime 958481 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,5,11981])
    ⟨p2,p2,p2,p2,p5,p11981,True.intro⟩ (by decide +kernel)

theorem p958973 : Nat.Prime 958973 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,29,1181])
    ⟨p2,p2,p7,p29,p1181,True.intro⟩ (by decide +kernel)

theorem p959227 : Nat.Prime 959227 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,159871])
    ⟨p2,p3,p159871,True.intro⟩ (by decide +kernel)

theorem p960053 : Nat.Prime 960053 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,389,617])
    ⟨p2,p2,p389,p617,True.intro⟩ (by decide +kernel)

theorem p963461 : Nat.Prime 963461 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,5,67,719])
    ⟨p2,p2,p5,p67,p719,True.intro⟩ (by decide +kernel)

theorem p964507 : Nat.Prime 964507 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,160751])
    ⟨p2,p3,p160751,True.intro⟩ (by decide +kernel)

theorem p965249 : Nat.Prime 965249 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,7541])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7541,True.intro⟩ (by decide +kernel)

theorem p966157 : Nat.Prime 966157 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,80513])
    ⟨p2,p2,p3,p80513,True.intro⟩ (by decide +kernel)

theorem p966379 : Nat.Prime 966379 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,7,7,19,173])
    ⟨p2,p3,p7,p7,p19,p173,True.intro⟩ (by decide +kernel)

theorem p966991 : Nat.Prime 966991 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,5,32233])
    ⟨p2,p3,p5,p32233,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
