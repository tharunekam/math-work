import AllSquareTriples
import TripleFullP000
import TripleFullP056
import TripleFullP057
import TripleFullP009
import TripleFullP047
import TripleFullP027
import TripleFullP085
import TripleFullP091
import TripleFullP063
import TripleFullP005
import TripleFullP001
import TripleFullP007
import TripleFullP040
import TripleFullP011
import TripleFullP075
import TripleFullP046
import TripleFullP031
import TripleFullP093
import TripleFullP002
import TripleFullP081
import TripleFullP003
import TripleFullP019
import TripleFullP048
import TripleFullP004
import TripleFullP035
import TripleFullP014
import TripleFullP016
import TripleFullP090
import TripleFullP079
import TripleFullP076
import TripleFullP050
import TripleFullP097
import TripleFullP029
import TripleFullP037
import TripleFullP043
import TripleFullP103
import TripleFullP044
import TripleFullP051
import TripleFullP022
import TripleFullP023
import TripleFullP010
import TripleFullP028
import TripleFullP104
import TripleFullP094
import TripleFullP092
import TripleFullP012
import TripleFullP080
import TripleFullP067
import TripleFullP064
import TripleFullP070
import TripleFullP071
import TripleFullP095
import TripleFullP060
import TripleFullP087
import TripleFullP032
import TripleFullP068
import TripleFullP084
import TripleFullP058
import TripleFullP073
import TripleFullP098
import TripleFullP034
import TripleFullP042
import TripleFullP017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p192664669 : Nat.Prime 192664669 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,3,7,7,327661])
    ⟨p2,p2,p3,p7,p7,p327661,True.intro⟩ (by decide +kernel)

theorem p192771437 : Nat.Prime 192771437 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,11,13,337013])
    ⟨p2,p2,p11,p13,p337013,True.intro⟩ (by decide +kernel)

theorem p193714117 : Nat.Prime 193714117 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,17,127,7477])
    ⟨p2,p2,p3,p17,p127,p7477,True.intro⟩ (by decide +kernel)

theorem p193861049 : Nat.Prime 193861049 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,151,160481])
    ⟨p2,p2,p2,p151,p160481,True.intro⟩ (by decide +kernel)

theorem p193958087 : Nat.Prime 193958087 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,7,401,34549])
    ⟨p2,p7,p401,p34549,True.intro⟩ (by decide +kernel)

theorem p194591909 : Nat.Prime 194591909 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,7,6949711])
    ⟨p2,p2,p7,p6949711,True.intro⟩ (by decide +kernel)

theorem p194825311 : Nat.Prime 194825311 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,5,6494177])
    ⟨p2,p3,p5,p6494177,True.intro⟩ (by decide +kernel)

theorem p194829709 : Nat.Prime 194829709 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,16235809])
    ⟨p2,p2,p3,p16235809,True.intro⟩ (by decide +kernel)

theorem p194923403 : Nat.Prime 194923403 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,167,583603])
    ⟨p2,p167,p583603,True.intro⟩ (by decide +kernel)

theorem p195072853 : Nat.Prime 195072853 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,13,349,3583])
    ⟨p2,p2,p3,p13,p349,p3583,True.intro⟩ (by decide +kernel)

theorem p195454451 : Nat.Prime 195454451 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,5,5,733,5333])
    ⟨p2,p5,p5,p733,p5333,True.intro⟩ (by decide +kernel)

theorem p195797521 : Nat.Prime 195797521 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,2,2,2,3,3,3,5,90647])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p90647,True.intro⟩ (by decide +kernel)

theorem p196021421 : Nat.Prime 196021421 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,5,7,149,9397])
    ⟨p2,p2,p5,p7,p149,p9397,True.intro⟩ (by decide +kernel)

theorem p196247083 : Nat.Prime 196247083 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,17,1923991])
    ⟨p2,p3,p17,p1923991,True.intro⟩ (by decide +kernel)

theorem p196608799 : Nat.Prime 196608799 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,71,153841])
    ⟨p2,p3,p3,p71,p153841,True.intro⟩ (by decide +kernel)

theorem p196929353 : Nat.Prime 196929353 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,499,49331])
    ⟨p2,p2,p2,p499,p49331,True.intro⟩ (by decide +kernel)

theorem p198129431 : Nat.Prime 198129431 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,19812943])
    ⟨p2,p5,p19812943,True.intro⟩ (by decide +kernel)

theorem p198649831 : Nat.Prime 198649831 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,5,53,101,1237])
    ⟨p2,p3,p5,p53,p101,p1237,True.intro⟩ (by decide +kernel)

theorem p198662351 : Nat.Prime 198662351 :=
  prime_packet (g:=17) (width:=29) (qs:=[2,5,5,3973247])
    ⟨p2,p5,p5,p3973247,True.intro⟩ (by decide +kernel)

theorem p199247381 : Nat.Prime 199247381 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,5,43,191,1213])
    ⟨p2,p2,p5,p43,p191,p1213,True.intro⟩ (by decide +kernel)

theorem p199504609 : Nat.Prime 199504609 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,2,2,2,2,3,929,2237])
    ⟨p2,p2,p2,p2,p2,p3,p929,p2237,True.intro⟩ (by decide +kernel)

theorem p200246611 : Nat.Prime 200246611 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,5,359,18593])
    ⟨p2,p3,p5,p359,p18593,True.intro⟩ (by decide +kernel)

theorem p200457071 : Nat.Prime 200457071 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,11,11,165667])
    ⟨p2,p5,p11,p11,p165667,True.intro⟩ (by decide +kernel)

theorem p200774533 : Nat.Prime 200774533 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,7,857,2789])
    ⟨p2,p2,p3,p7,p857,p2789,True.intro⟩ (by decide +kernel)

theorem p201650389 : Nat.Prime 201650389 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,251,66949])
    ⟨p2,p2,p3,p251,p66949,True.intro⟩ (by decide +kernel)

theorem p201741751 : Nat.Prime 201741751 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,3,5,5,5,7,12809])
    ⟨p2,p3,p3,p5,p5,p5,p7,p12809,True.intro⟩ (by decide +kernel)

theorem p201865049 : Nat.Prime 201865049 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,7,11,43,7621])
    ⟨p2,p2,p2,p7,p11,p43,p7621,True.intro⟩ (by decide +kernel)

theorem p202735553 : Nat.Prime 202735553 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,2,211,15013])
    ⟨p2,p2,p2,p2,p2,p2,p211,p15013,True.intro⟩ (by decide +kernel)

theorem p203566523 : Nat.Prime 203566523 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,31,103,127,251])
    ⟨p2,p31,p103,p127,p251,True.intro⟩ (by decide +kernel)

theorem p203687249 : Nat.Prime 203687249 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,12730453])
    ⟨p2,p2,p2,p2,p12730453,True.intro⟩ (by decide +kernel)

theorem p203960357 : Nat.Prime 203960357 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,17,2999417])
    ⟨p2,p2,p17,p2999417,True.intro⟩ (by decide +kernel)

theorem p204147113 : Nat.Prime 204147113 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,13,1962953])
    ⟨p2,p2,p2,p13,p1962953,True.intro⟩ (by decide +kernel)

theorem p204347237 : Nat.Prime 204347237 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,139,367531])
    ⟨p2,p2,p139,p367531,True.intro⟩ (by decide +kernel)

theorem p204348763 : Nat.Prime 204348763 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3,3,19,47,12713])
    ⟨p2,p3,p3,p19,p47,p12713,True.intro⟩ (by decide +kernel)

theorem p205157077 : Nat.Prime 205157077 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,3,83,205981])
    ⟨p2,p2,p3,p83,p205981,True.intro⟩ (by decide +kernel)

theorem p205622639 : Nat.Prime 205622639 :=
  prime_packet (g:=17) (width:=29) (qs:=[2,13,13,773,787])
    ⟨p2,p13,p13,p773,p787,True.intro⟩ (by decide +kernel)

theorem p205748579 : Nat.Prime 205748579 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,7,41,358447])
    ⟨p2,p7,p41,p358447,True.intro⟩ (by decide +kernel)

theorem p206852353 : Nat.Prime 206852353 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,2,2,2,2,2,3,7,109,353])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p7,p109,p353,True.intro⟩ (by decide +kernel)

theorem p206948983 : Nat.Prime 206948983 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3,34491497])
    ⟨p2,p3,p34491497,True.intro⟩ (by decide +kernel)

theorem p207455953 : Nat.Prime 207455953 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,2,3,11,11,23,1553])
    ⟨p2,p2,p2,p2,p3,p11,p11,p23,p1553,True.intro⟩ (by decide +kernel)

theorem p207925409 : Nat.Prime 207925409 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,163,39863])
    ⟨p2,p2,p2,p2,p2,p163,p39863,True.intro⟩ (by decide +kernel)

theorem p208033627 : Nat.Prime 208033627 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,461,75211])
    ⟨p2,p3,p461,p75211,True.intro⟩ (by decide +kernel)

theorem p208698691 : Nat.Prime 208698691 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,5,61,114043])
    ⟨p2,p3,p5,p61,p114043,True.intro⟩ (by decide +kernel)

theorem p209153663 : Nat.Prime 209153663 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,104576831])
    ⟨p2,p104576831,True.intro⟩ (by decide +kernel)

theorem p209439289 : Nat.Prime 209439289 :=
  prime_packet (g:=13) (width:=29) (qs:=[2,2,2,3,3,23,126473])
    ⟨p2,p2,p2,p3,p3,p23,p126473,True.intro⟩ (by decide +kernel)

theorem p209975539 : Nat.Prime 209975539 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,34995923])
    ⟨p2,p3,p34995923,True.intro⟩ (by decide +kernel)

theorem p209975657 : Nat.Prime 209975657 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,11,11,216917])
    ⟨p2,p2,p2,p11,p11,p216917,True.intro⟩ (by decide +kernel)

theorem p210703099 : Nat.Prime 210703099 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,1471,23873])
    ⟨p2,p3,p1471,p23873,True.intro⟩ (by decide +kernel)

theorem p210960427 : Nat.Prime 210960427 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,35160071])
    ⟨p2,p3,p35160071,True.intro⟩ (by decide +kernel)

theorem p213231911 : Nat.Prime 213231911 :=
  prime_packet (g:=14) (width:=29) (qs:=[2,5,21323191])
    ⟨p2,p5,p21323191,True.intro⟩ (by decide +kernel)

theorem p213932441 : Nat.Prime 213932441 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,2,5,347,15413])
    ⟨p2,p2,p2,p5,p347,p15413,True.intro⟩ (by decide +kernel)

theorem p214253233 : Nat.Prime 214253233 :=
  prime_packet (g:=10) (width:=29) (qs:=[2,2,2,2,3,619,7211])
    ⟨p2,p2,p2,p2,p3,p619,p7211,True.intro⟩ (by decide +kernel)

theorem p215166643 : Nat.Prime 215166643 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,61,587887])
    ⟨p2,p3,p61,p587887,True.intro⟩ (by decide +kernel)

theorem p215529751 : Nat.Prime 215529751 :=
  prime_packet (g:=15) (width:=29) (qs:=[2,3,3,5,5,5,95791])
    ⟨p2,p3,p3,p5,p5,p5,p95791,True.intro⟩ (by decide +kernel)

theorem p215746907 : Nat.Prime 215746907 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,4013,26881])
    ⟨p2,p4013,p26881,True.intro⟩ (by decide +kernel)

theorem p215891651 : Nat.Prime 215891651 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,5,5,13,41,8101])
    ⟨p2,p5,p5,p13,p41,p8101,True.intro⟩ (by decide +kernel)

theorem p216293747 : Nat.Prime 216293747 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,108146873])
    ⟨p2,p108146873,True.intro⟩ (by decide +kernel)

theorem p216477413 : Nat.Prime 216477413 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,19,73,39019])
    ⟨p2,p2,p19,p73,p39019,True.intro⟩ (by decide +kernel)

theorem p216802541 : Nat.Prime 216802541 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,5,19,47,61,199])
    ⟨p2,p2,p5,p19,p47,p61,p199,True.intro⟩ (by decide +kernel)

theorem p219783853 : Nat.Prime 219783853 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,3,3,67,91121])
    ⟨p2,p2,p3,p3,p67,p91121,True.intro⟩ (by decide +kernel)

theorem p220998203 : Nat.Prime 220998203 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,110499101])
    ⟨p2,p110499101,True.intro⟩ (by decide +kernel)

theorem p221133443 : Nat.Prime 221133443 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,110566721])
    ⟨p2,p110566721,True.intro⟩ (by decide +kernel)

theorem p221236871 : Nat.Prime 221236871 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,5,22123687])
    ⟨p2,p5,p22123687,True.intro⟩ (by decide +kernel)

theorem p221243173 : Nat.Prime 221243173 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,18436931])
    ⟨p2,p2,p3,p18436931,True.intro⟩ (by decide +kernel)

theorem p222168949 : Nat.Prime 222168949 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,18514079])
    ⟨p2,p2,p3,p18514079,True.intro⟩ (by decide +kernel)

theorem p222930119 : Nat.Prime 222930119 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,47,239,9923])
    ⟨p2,p47,p239,p9923,True.intro⟩ (by decide +kernel)

theorem p223631167 : Nat.Prime 223631167 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,3,11,3388351])
    ⟨p2,p3,p11,p3388351,True.intro⟩ (by decide +kernel)

theorem p224248181 : Nat.Prime 224248181 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,5,13,862493])
    ⟨p2,p2,p5,p13,p862493,True.intro⟩ (by decide +kernel)

theorem p225754213 : Nat.Prime 225754213 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,29,648719])
    ⟨p2,p2,p3,p29,p648719,True.intro⟩ (by decide +kernel)

theorem p225869489 : Nat.Prime 225869489 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,13,1085911])
    ⟨p2,p2,p2,p2,p13,p1085911,True.intro⟩ (by decide +kernel)

theorem p226595989 : Nat.Prime 226595989 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,3,31,53,1277])
    ⟨p2,p2,p3,p3,p3,p31,p53,p1277,True.intro⟩ (by decide +kernel)

theorem p227197583 : Nat.Prime 227197583 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,113598791])
    ⟨p2,p113598791,True.intro⟩ (by decide +kernel)

theorem p227762189 : Nat.Prime 227762189 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,47,1211501])
    ⟨p2,p2,p47,p1211501,True.intro⟩ (by decide +kernel)

theorem p228593177 : Nat.Prime 228593177 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,7,4082021])
    ⟨p2,p2,p2,p7,p4082021,True.intro⟩ (by decide +kernel)

theorem p228961193 : Nat.Prime 228961193 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,28620149])
    ⟨p2,p2,p2,p28620149,True.intro⟩ (by decide +kernel)

theorem p229395409 : Nat.Prime 229395409 :=
  prime_packet (g:=17) (width:=29) (qs:=[2,2,2,2,3,11,434461])
    ⟨p2,p2,p2,p2,p3,p11,p434461,True.intro⟩ (by decide +kernel)

theorem p229705919 : Nat.Prime 229705919 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,13,8834843])
    ⟨p2,p13,p8834843,True.intro⟩ (by decide +kernel)

theorem p230858921 : Nat.Prime 230858921 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,5,107,53939])
    ⟨p2,p2,p2,p5,p107,p53939,True.intro⟩ (by decide +kernel)

theorem p231102973 : Nat.Prime 231102973 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,3,3,29,181,1223])
    ⟨p2,p2,p3,p3,p29,p181,p1223,True.intro⟩ (by decide +kernel)

theorem p231407609 : Nat.Prime 231407609 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,2,41,691,1021])
    ⟨p2,p2,p2,p41,p691,p1021,True.intro⟩ (by decide +kernel)

theorem p232146311 : Nat.Prime 232146311 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,11,569,3709])
    ⟨p2,p5,p11,p569,p3709,True.intro⟩ (by decide +kernel)

theorem p232409773 : Nat.Prime 232409773 :=
  prime_packet (g:=6) (width:=29) (qs:=[2,2,3,3,7,922261])
    ⟨p2,p2,p3,p3,p7,p922261,True.intro⟩ (by decide +kernel)

theorem p233156867 : Nat.Prime 233156867 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,19,6135707])
    ⟨p2,p19,p6135707,True.intro⟩ (by decide +kernel)

theorem p234708367 : Nat.Prime 234708367 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,3,103,379787])
    ⟨p2,p3,p103,p379787,True.intro⟩ (by decide +kernel)

theorem p236418719 : Nat.Prime 236418719 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,79,1496321])
    ⟨p2,p79,p1496321,True.intro⟩ (by decide +kernel)

theorem p236944039 : Nat.Prime 236944039 :=
  prime_packet (g:=13) (width:=29) (qs:=[2,3,39490673])
    ⟨p2,p3,p39490673,True.intro⟩ (by decide +kernel)

theorem p237602929 : Nat.Prime 237602929 :=
  prime_packet (g:=13) (width:=29) (qs:=[2,2,2,2,3,79,62659])
    ⟨p2,p2,p2,p2,p3,p79,p62659,True.intro⟩ (by decide +kernel)

theorem p237807811 : Nat.Prime 237807811 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,3,3,5,23,114883])
    ⟨p2,p3,p3,p5,p23,p114883,True.intro⟩ (by decide +kernel)

theorem p238032833 : Nat.Prime 238032833 :=
  prime_packet (g:=3) (width:=29) (qs:=[2,2,2,2,2,2,509,7307])
    ⟨p2,p2,p2,p2,p2,p2,p509,p7307,True.intro⟩ (by decide +kernel)

theorem p238431889 : Nat.Prime 238431889 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,2,2,2,3,3,509,3253])
    ⟨p2,p2,p2,p2,p3,p3,p509,p3253,True.intro⟩ (by decide +kernel)

theorem p238943737 : Nat.Prime 238943737 :=
  prime_packet (g:=5) (width:=29) (qs:=[2,2,2,3,3,3,41,26981])
    ⟨p2,p2,p2,p3,p3,p3,p41,p26981,True.intro⟩ (by decide +kernel)

theorem p239331551 : Nat.Prime 239331551 :=
  prime_packet (g:=7) (width:=29) (qs:=[2,5,5,43,111317])
    ⟨p2,p5,p5,p43,p111317,True.intro⟩ (by decide +kernel)

theorem p239795837 : Nat.Prime 239795837 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,7,683,12539])
    ⟨p2,p2,p7,p683,p12539,True.intro⟩ (by decide +kernel)

theorem p239914307 : Nat.Prime 239914307 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,7331,16363])
    ⟨p2,p7331,p16363,True.intro⟩ (by decide +kernel)

theorem p240272693 : Nat.Prime 240272693 :=
  prime_packet (g:=2) (width:=29) (qs:=[2,2,11,31,176153])
    ⟨p2,p2,p11,p31,p176153,True.intro⟩ (by decide +kernel)

theorem p241806431 : Nat.Prime 241806431 :=
  prime_packet (g:=11) (width:=29) (qs:=[2,5,24180643])
    ⟨p2,p5,p24180643,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
