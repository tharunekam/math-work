import AllSquareTriples
import TripleFullP000
import TripleFullP021
import TripleFullP037
import TripleFullP115
import TripleFullP015
import TripleFullP029
import TripleFullP058
import TripleFullP090
import TripleFullP003
import TripleFullP107
import TripleFullP139
import TripleFullP109
import TripleFullP012
import TripleFullP055
import TripleFullP011
import TripleFullP102
import TripleFullP094
import TripleFullP132
import TripleFullP004
import TripleFullP069
import TripleFullP092
import TripleFullP127
import TripleFullP068
import TripleFullP075
import TripleFullP013
import TripleFullP033
import TripleFullP017
import TripleFullP072
import TripleFullP006
import TripleFullP056
import TripleFullP099
import TripleFullP014
import TripleFullP049
import TripleFullP062
import TripleFullP129
import TripleFullP085
import TripleFullP120
import TripleFullP001
import TripleFullP114
import TripleFullP002
import TripleFullP043
import TripleFullP091
import TripleFullP142
import TripleFullP133
import TripleFullP040
import TripleFullP053
import TripleFullP079
import TripleFullP116
import TripleFullP061
import TripleFullP007
import TripleFullP098
import TripleFullP027
import TripleFullP081
import TripleFullP050
import TripleFullP095
import TripleFullP039
import TripleFullP064
import TripleFullP093
import TripleFullP071
import TripleFullP041
import TripleFullP046
import TripleFullP048
import TripleFullP125
import TripleFullP024
import TripleFullP035
import TripleFullP057
import TripleFullP124
import TripleFullP136
import TripleFullP123
import TripleFullP131
import TripleFullP118
import TripleFullP031
import TripleFullP135
import TripleFullP045
import TripleFullP134
import TripleFullP119
import TripleFullP089
import TripleFullP030
import TripleFullP104
import TripleFullP105
import TripleFullP103
import TripleFullP059
import TripleFullP130
import TripleFullP141
import TripleFullP023
import TripleFullP084
import TripleFullP010
import TripleFullP022
import TripleFullP111
import TripleFullP096
import TripleFullP097

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240420315163 : Nat.Prime 10240420315163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,83,21937,76003])
    ⟨p2,p37,p83,p21937,p76003,True.intro⟩ (by decide +kernel)

theorem p10240420511413 : Nat.Prime 10240420511413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,7,13,1041963829])
    ⟨p2,p2,p3,p3,p3,p7,p13,p1041963829,True.intro⟩ (by decide +kernel)

theorem p10240420599397 : Nat.Prime 10240420599397 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,13,37,13931,42451])
    ⟨p2,p2,p3,p3,p13,p37,p13931,p42451,True.intro⟩ (by decide +kernel)

theorem p10240420599863 : Nat.Prime 10240420599863 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,385433,13284307])
    ⟨p2,p385433,p13284307,True.intro⟩ (by decide +kernel)

theorem p10240422175661 : Nat.Prime 10240422175661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,2131,240272693])
    ⟨p2,p2,p5,p2131,p240272693,True.intro⟩ (by decide +kernel)

theorem p10240422183583 : Nat.Prime 10240422183583 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706737030597])
    ⟨p2,p3,p1706737030597,True.intro⟩ (by decide +kernel)

theorem p10240422229951 : Nat.Prime 10240422229951 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,5,5,11,19,326648237])
    ⟨p2,p3,p5,p5,p11,p19,p326648237,True.intro⟩ (by decide +kernel)

theorem p10240422919873 : Nat.Prime 10240422919873 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,17,10273,305401])
    ⟨p2,p2,p2,p2,p2,p2,p3,p17,p10273,p305401,True.intro⟩ (by decide +kernel)

theorem p10240423149839 : Nat.Prime 10240423149839 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,9403,77789939])
    ⟨p2,p7,p9403,p77789939,True.intro⟩ (by decide +kernel)

theorem p10240424115197 : Nat.Prime 10240424115197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,10429,22316321])
    ⟨p2,p2,p11,p10429,p22316321,True.intro⟩ (by decide +kernel)

theorem p10240424141503 : Nat.Prime 10240424141503 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,89828281943])
    ⟨p2,p3,p19,p89828281943,True.intro⟩ (by decide +kernel)

theorem p10240424144791 : Nat.Prime 10240424144791 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,7,17,2797,1025551])
    ⟨p2,p3,p5,p7,p17,p2797,p1025551,True.intro⟩ (by decide +kernel)

theorem p10240424173393 : Nat.Prime 10240424173393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,7,79,373,379,2729])
    ⟨p2,p2,p2,p2,p3,p7,p79,p373,p379,p2729,True.intro⟩ (by decide +kernel)

theorem p10240424178521 : Nat.Prime 10240424178521 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,13879,18445897])
    ⟨p2,p2,p2,p5,p13879,p18445897,True.intro⟩ (by decide +kernel)

theorem p10240424299681 : Nat.Prime 10240424299681 :=
  prime_packet (g:=43) (width:=45) (qs:=[2,2,2,2,2,3,5,21334217291])
    ⟨p2,p2,p2,p2,p2,p3,p5,p21334217291,True.intro⟩ (by decide +kernel)

theorem p10240424767543 : Nat.Prime 10240424767543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,911321,1872817])
    ⟨p2,p3,p911321,p1872817,True.intro⟩ (by decide +kernel)

theorem p10240424855383 : Nat.Prime 10240424855383 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,2833,10861,55469])
    ⟨p2,p3,p2833,p10861,p55469,True.intro⟩ (by decide +kernel)

theorem p10240425080461 : Nat.Prime 10240425080461 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,3,5,67,16747,16901])
    ⟨p2,p2,p3,p3,p3,p5,p67,p16747,p16901,True.intro⟩ (by decide +kernel)

theorem p10240425093989 : Nat.Prime 10240425093989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,191,9787,1369541])
    ⟨p2,p2,p191,p9787,p1369541,True.intro⟩ (by decide +kernel)

theorem p10240425094043 : Nat.Prime 10240425094043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,13,23,4649,334861])
    ⟨p2,p11,p13,p23,p4649,p334861,True.intro⟩ (by decide +kernel)

theorem p10240425099101 : Nat.Prime 10240425099101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,7,283,51693211])
    ⟨p2,p2,p5,p5,p7,p283,p51693211,True.intro⟩ (by decide +kernel)

theorem p10240425102337 : Nat.Prime 10240425102337 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,3,11,11,13,179,11839])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p11,p11,p13,p179,p11839,True.intro⟩ (by decide +kernel)

theorem p10240425104929 : Nat.Prime 10240425104929 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,193073,552491])
    ⟨p2,p2,p2,p2,p2,p3,p193073,p552491,True.intro⟩ (by decide +kernel)

theorem p10240425470417 : Nat.Prime 10240425470417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,17,37648623053])
    ⟨p2,p2,p2,p2,p17,p37648623053,True.intro⟩ (by decide +kernel)

theorem p10240425470477 : Nat.Prime 10240425470477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,113,173,6892549])
    ⟨p2,p2,p19,p113,p173,p6892549,True.intro⟩ (by decide +kernel)

theorem p10240425477203 : Nat.Prime 10240425477203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,89,3027920011])
    ⟨p2,p19,p89,p3027920011,True.intro⟩ (by decide +kernel)

theorem p10240425522961 : Nat.Prime 10240425522961 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,2,2,2,3,5,3253,13116643])
    ⟨p2,p2,p2,p2,p3,p5,p3253,p13116643,True.intro⟩ (by decide +kernel)

theorem p10240425611411 : Nat.Prime 10240425611411 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,1093,936909937])
    ⟨p2,p5,p1093,p936909937,True.intro⟩ (by decide +kernel)

theorem p10240426302229 : Nat.Prime 10240426302229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,101,1567,1797319])
    ⟨p2,p2,p3,p3,p101,p1567,p1797319,True.intro⟩ (by decide +kernel)

theorem p10240426302307 : Nat.Prime 10240426302307 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,118913,14352827])
    ⟨p2,p3,p118913,p14352827,True.intro⟩ (by decide +kernel)

theorem p10240426302373 : Nat.Prime 10240426302373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,7,19,389,1832707])
    ⟨p2,p2,p3,p3,p3,p7,p19,p389,p1832707,True.intro⟩ (by decide +kernel)

theorem p10240426302389 : Nat.Prime 10240426302389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,131,19542798287])
    ⟨p2,p2,p131,p19542798287,True.intro⟩ (by decide +kernel)

theorem p10240426303463 : Nat.Prime 10240426303463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120213151731])
    ⟨p2,p5120213151731,True.intro⟩ (by decide +kernel)

theorem p10240426304957 : Nat.Prime 10240426304957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134742451381])
    ⟨p2,p2,p19,p134742451381,True.intro⟩ (by decide +kernel)

theorem p10240426355611 : Nat.Prime 10240426355611 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,11,19,19,85960097])
    ⟨p2,p3,p5,p11,p19,p19,p85960097,True.intro⟩ (by decide +kernel)

theorem p10240426477999 : Nat.Prime 10240426477999 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,23,96001,257657])
    ⟨p2,p3,p3,p23,p96001,p257657,True.intro⟩ (by decide +kernel)

theorem p10240426553393 : Nat.Prime 10240426553393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,7,7,23,31,18319451])
    ⟨p2,p2,p2,p2,p7,p7,p23,p31,p18319451,True.intro⟩ (by decide +kernel)

theorem p10240426656787 : Nat.Prime 10240426656787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,553961,3080971])
    ⟨p2,p3,p553961,p3080971,True.intro⟩ (by decide +kernel)

theorem p10240426663463 : Nat.Prime 10240426663463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,59,61,1422676669])
    ⟨p2,p59,p61,p1422676669,True.intro⟩ (by decide +kernel)

theorem p10240426674391 : Nat.Prime 10240426674391 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,11,17,53,67,514049])
    ⟨p2,p3,p5,p11,p17,p53,p67,p514049,True.intro⟩ (by decide +kernel)

theorem p10240426674419 : Nat.Prime 10240426674419 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,5557,40060819])
    ⟨p2,p23,p5557,p40060819,True.intro⟩ (by decide +kernel)

theorem p10240426674551 : Nat.Prime 10240426674551 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,5,5,223,659,1393663])
    ⟨p2,p5,p5,p223,p659,p1393663,True.intro⟩ (by decide +kernel)

theorem p10240426674641 : Nat.Prime 10240426674641 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,5,34819,3676307])
    ⟨p2,p2,p2,p2,p5,p34819,p3676307,True.intro⟩ (by decide +kernel)

theorem p10240426675307 : Nat.Prime 10240426675307 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,199207,25702979])
    ⟨p2,p199207,p25702979,True.intro⟩ (by decide +kernel)

theorem p10240426676003 : Nat.Prime 10240426676003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120213338001])
    ⟨p2,p5120213338001,True.intro⟩ (by decide +kernel)

theorem p10240426676959 : Nat.Prime 10240426676959 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,31,86179,638857])
    ⟨p2,p3,p31,p86179,p638857,True.intro⟩ (by decide +kernel)

theorem p10240426676993 : Nat.Prime 10240426676993 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,40001666707])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p40001666707,True.intro⟩ (by decide +kernel)

theorem p10240426680797 : Nat.Prime 10240426680797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,9241,21310603])
    ⟨p2,p2,p13,p9241,p21310603,True.intro⟩ (by decide +kernel)

theorem p10240426696301 : Nat.Prime 10240426696301 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,113,751,1206701])
    ⟨p2,p2,p5,p5,p113,p751,p1206701,True.intro⟩ (by decide +kernel)

theorem p10240426749431 : Nat.Prime 10240426749431 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,67,100183,152563])
    ⟨p2,p5,p67,p100183,p152563,True.intro⟩ (by decide +kernel)

theorem p10240426795801 : Nat.Prime 10240426795801 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,5,102929,165817])
    ⟨p2,p2,p2,p3,p5,p5,p102929,p165817,True.intro⟩ (by decide +kernel)

theorem p10240426816547 : Nat.Prime 10240426816547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,443,11558043811])
    ⟨p2,p443,p11558043811,True.intro⟩ (by decide +kernel)

theorem p10240426819121 : Nat.Prime 10240426819121 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,73,27847,62969])
    ⟨p2,p2,p2,p2,p5,p73,p27847,p62969,True.intro⟩ (by decide +kernel)

theorem p10240426870819 : Nat.Prime 10240426870819 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706737811803])
    ⟨p2,p3,p1706737811803,True.intro⟩ (by decide +kernel)

theorem p10240426991843 : Nat.Prime 10240426991843 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,362333,14131237])
    ⟨p2,p362333,p14131237,True.intro⟩ (by decide +kernel)

theorem p10240427047937 : Nat.Prime 10240427047937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,10000417039])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p10000417039,True.intro⟩ (by decide +kernel)

theorem p10240427188633 : Nat.Prime 10240427188633 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426684466193])
    ⟨p2,p2,p2,p3,p426684466193,True.intro⟩ (by decide +kernel)

theorem p10240427276473 : Nat.Prime 10240427276473 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,59,7231940167])
    ⟨p2,p2,p2,p3,p59,p7231940167,True.intro⟩ (by decide +kernel)

theorem p10240427364151 : Nat.Prime 10240427364151 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,5,68269515761])
    ⟨p2,p3,p5,p5,p68269515761,True.intro⟩ (by decide +kernel)

theorem p10240427452601 : Nat.Prime 10240427452601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,23,2226179881])
    ⟨p2,p2,p2,p5,p5,p23,p2226179881,True.intro⟩ (by decide +kernel)

theorem p10240427506457 : Nat.Prime 10240427506457 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,31,23371,252401])
    ⟨p2,p2,p2,p7,p31,p23371,p252401,True.intro⟩ (by decide +kernel)

theorem p10240427594323 : Nat.Prime 10240427594323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,61,3108812263])
    ⟨p2,p3,p3,p3,p61,p3108812263,True.intro⟩ (by decide +kernel)

theorem p10240427648411 : Nat.Prime 10240427648411 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,41,48953,510217])
    ⟨p2,p5,p41,p48953,p510217,True.intro⟩ (by decide +kernel)

theorem p10240427649019 : Nat.Prime 10240427649019 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,243819705929])
    ⟨p2,p3,p7,p243819705929,True.intro⟩ (by decide +kernel)

theorem p10240427651161 : Nat.Prime 10240427651161 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,3,5,7,86399,141101])
    ⟨p2,p2,p2,p3,p5,p7,p86399,p141101,True.intro⟩ (by decide +kernel)

theorem p10240427651569 : Nat.Prime 10240427651569 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,631,338101811])
    ⟨p2,p2,p2,p2,p3,p631,p338101811,True.intro⟩ (by decide +kernel)

theorem p10240427702257 : Nat.Prime 10240427702257 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,2,3,213342243797])
    ⟨p2,p2,p2,p2,p3,p213342243797,True.intro⟩ (by decide +kernel)

theorem p10240427702867 : Nat.Prime 10240427702867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,43,43,2769180017])
    ⟨p2,p43,p43,p2769180017,True.intro⟩ (by decide +kernel)

theorem p10240427790097 : Nat.Prime 10240427790097 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,7,2753,11070637])
    ⟨p2,p2,p2,p2,p3,p7,p2753,p11070637,True.intro⟩ (by decide +kernel)

theorem p10240427790707 : Nat.Prime 10240427790707 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,44059,116212667])
    ⟨p2,p44059,p116212667,True.intro⟩ (by decide +kernel)

theorem p10240428017717 : Nat.Prime 10240428017717 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,1399,140765767])
    ⟨p2,p2,p13,p1399,p140765767,True.intro⟩ (by decide +kernel)

theorem p10240428019691 : Nat.Prime 10240428019691 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,11,43,10331,209563])
    ⟨p2,p5,p11,p43,p10331,p209563,True.intro⟩ (by decide +kernel)

theorem p10240428021833 : Nat.Prime 10240428021833 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,12743,100451503])
    ⟨p2,p2,p2,p12743,p100451503,True.intro⟩ (by decide +kernel)

theorem p10240428852341 : Nat.Prime 10240428852341 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,113,10799,419591])
    ⟨p2,p2,p5,p113,p10799,p419591,True.intro⟩ (by decide +kernel)

theorem p10240429216931 : Nat.Prime 10240429216931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,11,23,2207,1833983])
    ⟨p2,p5,p11,p23,p2207,p1833983,True.intro⟩ (by decide +kernel)

theorem p10240429217507 : Nat.Prime 10240429217507 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,107,47852472979])
    ⟨p2,p107,p47852472979,True.intro⟩ (by decide +kernel)

theorem p10240429219481 : Nat.Prime 10240429219481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,19,13474248973])
    ⟨p2,p2,p2,p5,p19,p13474248973,True.intro⟩ (by decide +kernel)

theorem p10240429224793 : Nat.Prime 10240429224793 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,13,13,2699,935443])
    ⟨p2,p2,p2,p3,p13,p13,p2699,p935443,True.intro⟩ (by decide +kernel)

theorem p10240429224953 : Nat.Prime 10240429224953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,19,67371244901])
    ⟨p2,p2,p2,p19,p67371244901,True.intro⟩ (by decide +kernel)

theorem p10240429421227 : Nat.Prime 10240429421227 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706738236871])
    ⟨p2,p3,p1706738236871,True.intro⟩ (by decide +kernel)

theorem p10240429614629 : Nat.Prime 10240429614629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560107403657])
    ⟨p2,p2,p2560107403657,True.intro⟩ (by decide +kernel)

theorem p10240429826069 : Nat.Prime 10240429826069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,61,137,911,25867])
    ⟨p2,p2,p13,p61,p137,p911,p25867,True.intro⟩ (by decide +kernel)

theorem p10240429826833 : Nat.Prime 10240429826833 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,163,1308848393])
    ⟨p2,p2,p2,p2,p3,p163,p1308848393,True.intro⟩ (by decide +kernel)

theorem p10240429826857 : Nat.Prime 10240429826857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,311,1371976129])
    ⟨p2,p2,p2,p3,p311,p1371976129,True.intro⟩ (by decide +kernel)

theorem p10240429827239 : Nat.Prime 10240429827239 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,13,43,1583,5786227])
    ⟨p2,p13,p43,p1583,p5786227,True.intro⟩ (by decide +kernel)

theorem p10240429829909 : Nat.Prime 10240429829909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,271,9446890987])
    ⟨p2,p2,p271,p9446890987,True.intro⟩ (by decide +kernel)

theorem p10240429834807 : Nat.Prime 10240429834807 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,43,193,8171,25169])
    ⟨p2,p3,p43,p193,p8171,p25169,True.intro⟩ (by decide +kernel)

theorem p10240429836677 : Nat.Prime 10240429836677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,19,269,38530883])
    ⟨p2,p2,p13,p19,p269,p38530883,True.intro⟩ (by decide +kernel)

theorem p10240430145139 : Nat.Prime 10240430145139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,26183,21728327])
    ⟨p2,p3,p3,p26183,p21728327,True.intro⟩ (by decide +kernel)

theorem p10240430198819 : Nat.Prime 10240430198819 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11159,458841751])
    ⟨p2,p11159,p458841751,True.intro⟩ (by decide +kernel)

theorem p10240430201843 : Nat.Prime 10240430201843 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120215100921])
    ⟨p2,p5120215100921,True.intro⟩ (by decide +kernel)

theorem p10240430206883 : Nat.Prime 10240430206883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,103,49710826247])
    ⟨p2,p103,p49710826247,True.intro⟩ (by decide +kernel)

theorem p10240430253107 : Nat.Prime 10240430253107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,171671,29825743])
    ⟨p2,p171671,p29825743,True.intro⟩ (by decide +kernel)

theorem p10240431170131 : Nat.Prime 10240431170131 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,7,449,2203,16433])
    ⟨p2,p3,p3,p5,p7,p449,p2203,p16433,True.intro⟩ (by decide +kernel)

theorem p10240432255903 : Nat.Prime 10240432255903 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,44501,38352817])
    ⟨p2,p3,p44501,p38352817,True.intro⟩ (by decide +kernel)

theorem p10240432377191 : Nat.Prime 10240432377191 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,53,40487,477229])
    ⟨p2,p5,p53,p40487,p477229,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
