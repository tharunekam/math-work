import AllSquareTriples
import TripleFullP000
import TripleFullP124
import TripleFullP028
import TripleFullP053
import TripleFullP026
import TripleFullP071
import TripleFullP136
import TripleFullP133
import TripleFullP001
import TripleFullP003
import TripleFullP027
import TripleFullP009
import TripleFullP011
import TripleFullP002
import TripleFullP109
import TripleFullP079
import TripleFullP035
import TripleFullP036
import TripleFullP091
import TripleFullP137
import TripleFullP114
import TripleFullP008
import TripleFullP094
import TripleFullP005
import TripleFullP082
import TripleFullP102
import TripleFullP132
import TripleFullP113
import TripleFullP127
import TripleFullP129
import TripleFullP040
import TripleFullP095
import TripleFullP006
import TripleFullP049
import TripleFullP024
import TripleFullP047
import TripleFullP125
import TripleFullP118
import TripleFullP121
import TripleFullP073
import TripleFullP139
import TripleFullP130
import TripleFullP019
import TripleFullP098
import TripleFullP123
import TripleFullP112
import TripleFullP013
import TripleFullP062
import TripleFullP117
import TripleFullP066
import TripleFullP033
import TripleFullP023
import TripleFullP120
import TripleFullP122
import TripleFullP032
import TripleFullP043
import TripleFullP142
import TripleFullP072
import TripleFullP051
import TripleFullP004
import TripleFullP107
import TripleFullP084
import TripleFullP134
import TripleFullP046
import TripleFullP070
import TripleFullP103
import TripleFullP140
import TripleFullP007
import TripleFullP100
import TripleFullP025
import TripleFullP138
import TripleFullP115
import TripleFullP061
import TripleFullP092
import TripleFullP075
import TripleFullP106
import TripleFullP126
import TripleFullP135

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240249546181 : Nat.Prime 10240249546181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,61,8393647169])
    ⟨p2,p2,p5,p61,p8393647169,True.intro⟩ (by decide +kernel)

theorem p10240249546453 : Nat.Prime 10240249546453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,89,37633,254783])
    ⟨p2,p2,p3,p89,p37633,p254783,True.intro⟩ (by decide +kernel)

theorem p10240249547147 : Nat.Prime 10240249547147 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,127,33037,1220327])
    ⟨p2,p127,p33037,p1220327,True.intro⟩ (by decide +kernel)

theorem p10240249547257 : Nat.Prime 10240249547257 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426677064469])
    ⟨p2,p2,p2,p3,p426677064469,True.intro⟩ (by decide +kernel)

theorem p10240249547399 : Nat.Prime 10240249547399 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,13,393855751823])
    ⟨p2,p13,p393855751823,True.intro⟩ (by decide +kernel)

theorem p10240249547419 : Nat.Prime 10240249547419 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,155155296173])
    ⟨p2,p3,p11,p155155296173,True.intro⟩ (by decide +kernel)

theorem p10240249547681 : Nat.Prime 10240249547681 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,811,2179,36217])
    ⟨p2,p2,p2,p2,p2,p5,p811,p2179,p36217,True.intro⟩ (by decide +kernel)

theorem p10240249547809 : Nat.Prime 10240249547809 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,3,3,7,83,7019,8719])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p83,p7019,p8719,True.intro⟩ (by decide +kernel)

theorem p10240249547867 : Nat.Prime 10240249547867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,1193,330138937])
    ⟨p2,p13,p1193,p330138937,True.intro⟩ (by decide +kernel)

theorem p10240249548131 : Nat.Prime 10240249548131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,146289279259])
    ⟨p2,p5,p7,p146289279259,True.intro⟩ (by decide +kernel)

theorem p10240249548647 : Nat.Prime 10240249548647 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393855751871])
    ⟨p2,p13,p393855751871,True.intro⟩ (by decide +kernel)

theorem p10240249549373 : Nat.Prime 10240249549373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,691,1229,3014537])
    ⟨p2,p2,p691,p1229,p3014537,True.intro⟩ (by decide +kernel)

theorem p10240249549681 : Nat.Prime 10240249549681 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,3,3,5,66751,71023])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p66751,p71023,True.intro⟩ (by decide +kernel)

theorem p10240249550257 : Nat.Prime 10240249550257 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,11,421,15355829])
    ⟨p2,p2,p2,p2,p3,p3,p11,p421,p15355829,True.intro⟩ (by decide +kernel)

theorem p10240249550261 : Nat.Prime 10240249550261 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,512012477513])
    ⟨p2,p2,p5,p512012477513,True.intro⟩ (by decide +kernel)

theorem p10240249550393 : Nat.Prime 10240249550393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1607,796534657])
    ⟨p2,p2,p2,p1607,p796534657,True.intro⟩ (by decide +kernel)

theorem p10240249552331 : Nat.Prime 10240249552331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,5879,24883361])
    ⟨p2,p5,p7,p5879,p24883361,True.intro⟩ (by decide +kernel)

theorem p10240249552571 : Nat.Prime 10240249552571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,68539,14940763])
    ⟨p2,p5,p68539,p14940763,True.intro⟩ (by decide +kernel)

theorem p10240249552807 : Nat.Prime 10240249552807 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,13,4217,4447483])
    ⟨p2,p3,p7,p13,p4217,p4447483,True.intro⟩ (by decide +kernel)

theorem p10240249553297 : Nat.Prime 10240249553297 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,1063,86012041])
    ⟨p2,p2,p2,p2,p7,p1063,p86012041,True.intro⟩ (by decide +kernel)

theorem p10240249553773 : Nat.Prime 10240249553773 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,121907732783])
    ⟨p2,p2,p3,p7,p121907732783,True.intro⟩ (by decide +kernel)

theorem p10240249553999 : Nat.Prime 10240249553999 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,19,389,692751289])
    ⟨p2,p19,p389,p692751289,True.intro⟩ (by decide +kernel)

theorem p10240249555177 : Nat.Prime 10240249555177 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,19,22456687621])
    ⟨p2,p2,p2,p3,p19,p22456687621,True.intro⟩ (by decide +kernel)

theorem p10240249555229 : Nat.Prime 10240249555229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,11,33247563491])
    ⟨p2,p2,p7,p11,p33247563491,True.intro⟩ (by decide +kernel)

theorem p10240249555373 : Nat.Prime 10240249555373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,95857,26707099])
    ⟨p2,p2,p95857,p26707099,True.intro⟩ (by decide +kernel)

theorem p10240249556143 : Nat.Prime 10240249556143 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,568902753119])
    ⟨p2,p3,p3,p568902753119,True.intro⟩ (by decide +kernel)

theorem p10240249557287 : Nat.Prime 10240249557287 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,809,4639,194899])
    ⟨p2,p7,p809,p4639,p194899,True.intro⟩ (by decide +kernel)

theorem p10240249558321 : Nat.Prime 10240249558321 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,3,5,28867,164231])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p28867,p164231,True.intro⟩ (by decide +kernel)

theorem p10240249560041 : Nat.Prime 10240249560041 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,19,13474012579])
    ⟨p2,p2,p2,p5,p19,p13474012579,True.intro⟩ (by decide +kernel)

theorem p10240249560049 : Nat.Prime 10240249560049 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,3,23704281389])
    ⟨p2,p2,p2,p2,p3,p3,p3,p23704281389,True.intro⟩ (by decide +kernel)

theorem p10240249562363 : Nat.Prime 10240249562363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2459,2082197959])
    ⟨p2,p2459,p2082197959,True.intro⟩ (by decide +kernel)

theorem p10240249562633 : Nat.Prime 10240249562633 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,347,3688850707])
    ⟨p2,p2,p2,p347,p3688850707,True.intro⟩ (by decide +kernel)

theorem p10240249563073 : Nat.Prime 10240249563073 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,3,3,3,3,3,151,1453537])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p151,p1453537,True.intro⟩ (by decide +kernel)

theorem p10240249564879 : Nat.Prime 10240249564879 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706708260813])
    ⟨p2,p3,p1706708260813,True.intro⟩ (by decide +kernel)

theorem p10240249564931 : Nat.Prime 10240249564931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,11,13299025409])
    ⟨p2,p5,p7,p11,p13299025409,True.intro⟩ (by decide +kernel)

theorem p10240249565107 : Nat.Prime 10240249565107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,11,51718432147])
    ⟨p2,p3,p3,p11,p51718432147,True.intro⟩ (by decide +kernel)

theorem p10240249565389 : Nat.Prime 10240249565389 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,18427,46309987])
    ⟨p2,p2,p3,p18427,p46309987,True.intro⟩ (by decide +kernel)

theorem p10240249565489 : Nat.Prime 10240249565489 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,151,4238513893])
    ⟨p2,p2,p2,p2,p151,p4238513893,True.intro⟩ (by decide +kernel)

theorem p10240249565939 : Nat.Prime 10240249565939 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,97,7540684511])
    ⟨p2,p7,p97,p7540684511,True.intro⟩ (by decide +kernel)

theorem p10240249566259 : Nat.Prime 10240249566259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,367,516714581])
    ⟨p2,p3,p3,p3,p367,p516714581,True.intro⟩ (by decide +kernel)

theorem p10240249567259 : Nat.Prime 10240249567259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,53,96606127993])
    ⟨p2,p53,p96606127993,True.intro⟩ (by decide +kernel)

theorem p10240249567967 : Nat.Prime 10240249567967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,73,11633,548117])
    ⟨p2,p11,p73,p11633,p548117,True.intro⟩ (by decide +kernel)

theorem p10240249567973 : Nat.Prime 10240249567973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,29,88278013517])
    ⟨p2,p2,p29,p88278013517,True.intro⟩ (by decide +kernel)

theorem p10240249568023 : Nat.Prime 10240249568023 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,313,1817580683])
    ⟨p2,p3,p3,p313,p1817580683,True.intro⟩ (by decide +kernel)

theorem p10240249569853 : Nat.Prime 10240249569853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,17,66041,760093])
    ⟨p2,p2,p3,p17,p66041,p760093,True.intro⟩ (by decide +kernel)

theorem p10240249571879 : Nat.Prime 10240249571879 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,83,311,3529,56207])
    ⟨p2,p83,p311,p3529,p56207,True.intro⟩ (by decide +kernel)

theorem p10240249572479 : Nat.Prime 10240249572479 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,71,25589,2818181])
    ⟨p2,p71,p25589,p2818181,True.intro⟩ (by decide +kernel)

theorem p10240249572809 : Nat.Prime 10240249572809 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,19,23,2929133173])
    ⟨p2,p2,p2,p19,p23,p2929133173,True.intro⟩ (by decide +kernel)

theorem p10240249572859 : Nat.Prime 10240249572859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,439,3887718137])
    ⟨p2,p3,p439,p3887718137,True.intro⟩ (by decide +kernel)

theorem p10240249572937 : Nat.Prime 10240249572937 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,3,3,47,3026078479])
    ⟨p2,p2,p2,p3,p3,p47,p3026078479,True.intro⟩ (by decide +kernel)

theorem p10240249572977 : Nat.Prime 10240249572977 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,137,4671646703])
    ⟨p2,p2,p2,p2,p137,p4671646703,True.intro⟩ (by decide +kernel)

theorem p10240249573249 : Nat.Prime 10240249573249 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,2,2,3,50683,526159])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p50683,p526159,True.intro⟩ (by decide +kernel)

theorem p10240249574021 : Nat.Prime 10240249574021 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,31,31,532791341])
    ⟨p2,p2,p5,p31,p31,p532791341,True.intro⟩ (by decide +kernel)

theorem p10240249575011 : Nat.Prime 10240249575011 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,13,93407,120473])
    ⟨p2,p5,p7,p13,p93407,p120473,True.intro⟩ (by decide +kernel)

theorem p10240249575469 : Nat.Prime 10240249575469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,19,4083034121])
    ⟨p2,p2,p3,p11,p19,p4083034121,True.intro⟩ (by decide +kernel)

theorem p10240249575503 : Nat.Prime 10240249575503 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124787751])
    ⟨p2,p5120124787751,True.intro⟩ (by decide +kernel)

theorem p10240249575833 : Nat.Prime 10240249575833 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,97,9319,1416053])
    ⟨p2,p2,p2,p97,p9319,p1416053,True.intro⟩ (by decide +kernel)

theorem p10240249575859 : Nat.Prime 10240249575859 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,197,8663493719])
    ⟨p2,p3,p197,p8663493719,True.intro⟩ (by decide +kernel)

theorem p10240249575883 : Nat.Prime 10240249575883 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,43,184337,215317])
    ⟨p2,p3,p43,p184337,p215317,True.intro⟩ (by decide +kernel)

theorem p10240249575953 : Nat.Prime 10240249575953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,58183236227])
    ⟨p2,p2,p2,p2,p11,p58183236227,True.intro⟩ (by decide +kernel)

theorem p10240249576807 : Nat.Prime 10240249576807 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,2749,206948983])
    ⟨p2,p3,p3,p2749,p206948983,True.intro⟩ (by decide +kernel)

theorem p10240249576877 : Nat.Prime 10240249576877 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,211,811,1360049])
    ⟨p2,p2,p11,p211,p811,p1360049,True.intro⟩ (by decide +kernel)

theorem p10240249577317 : Nat.Prime 10240249577317 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,11,23,223,1117,1231])
    ⟨p2,p2,p3,p11,p11,p23,p223,p1117,p1231,True.intro⟩ (by decide +kernel)

theorem p10240249577849 : Nat.Prime 10240249577849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,37,5981,5784223])
    ⟨p2,p2,p2,p37,p5981,p5784223,True.intro⟩ (by decide +kernel)

theorem p10240249578197 : Nat.Prime 10240249578197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,232732944959])
    ⟨p2,p2,p11,p232732944959,True.intro⟩ (by decide +kernel)

theorem p10240249578893 : Nat.Prime 10240249578893 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,43,101,589468661])
    ⟨p2,p2,p43,p101,p589468661,True.intro⟩ (by decide +kernel)

theorem p10240249579621 : Nat.Prime 10240249579621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,145063,1176529])
    ⟨p2,p2,p3,p5,p145063,p1176529,True.intro⟩ (by decide +kernel)

theorem p10240249579663 : Nat.Prime 10240249579663 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,23,23,31,104073923])
    ⟨p2,p3,p23,p23,p31,p104073923,True.intro⟩ (by decide +kernel)

theorem p10240249580357 : Nat.Prime 10240249580357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560062395089])
    ⟨p2,p2,p2560062395089,True.intro⟩ (by decide +kernel)

theorem p10240249580621 : Nat.Prime 10240249580621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,991,5717,90373])
    ⟨p2,p2,p5,p991,p5717,p90373,True.intro⟩ (by decide +kernel)

theorem p10240249580831 : Nat.Prime 10240249580831 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,163601,6259283])
    ⟨p2,p5,p163601,p6259283,True.intro⟩ (by decide +kernel)

theorem p10240249580837 : Nat.Prime 10240249580837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,3943,59024333])
    ⟨p2,p2,p11,p3943,p59024333,True.intro⟩ (by decide +kernel)

theorem p10240249581043 : Nat.Prime 10240249581043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,13,23,43,241,550811])
    ⟨p2,p3,p13,p23,p43,p241,p550811,True.intro⟩ (by decide +kernel)

theorem p10240249581139 : Nat.Prime 10240249581139 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,29,103,571378729])
    ⟨p2,p3,p29,p103,p571378729,True.intro⟩ (by decide +kernel)

theorem p10240249581383 : Nat.Prime 10240249581383 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124790691])
    ⟨p2,p5120124790691,True.intro⟩ (by decide +kernel)

theorem p10240249581923 : Nat.Prime 10240249581923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,101,19013,156841])
    ⟨p2,p17,p101,p19013,p156841,True.intro⟩ (by decide +kernel)

theorem p10240249581941 : Nat.Prime 10240249581941 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,211,11551,30011])
    ⟨p2,p2,p5,p7,p211,p11551,p30011,True.intro⟩ (by decide +kernel)

theorem p10240249581949 : Nat.Prime 10240249581949 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,853354131829])
    ⟨p2,p2,p3,p853354131829,True.intro⟩ (by decide +kernel)

theorem p10240249581953 : Nat.Prime 10240249581953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,13,6153996143])
    ⟨p2,p2,p2,p2,p2,p2,p2,p13,p6153996143,True.intro⟩ (by decide +kernel)

theorem p10240249581959 : Nat.Prime 10240249581959 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,11,449,1036672361])
    ⟨p2,p11,p449,p1036672361,True.intro⟩ (by decide +kernel)

theorem p10240249582027 : Nat.Prime 10240249582027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,3,3,3,4523,517613])
    ⟨p2,p3,p3,p3,p3,p3,p3,p3,p4523,p517613,True.intro⟩ (by decide +kernel)

theorem p10240249582373 : Nat.Prime 10240249582373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,619,4135803547])
    ⟨p2,p2,p619,p4135803547,True.intro⟩ (by decide +kernel)

theorem p10240249582967 : Nat.Prime 10240249582967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,613,642505307])
    ⟨p2,p13,p613,p642505307,True.intro⟩ (by decide +kernel)

theorem p10240249583339 : Nat.Prime 10240249583339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,107,2833,16890799])
    ⟨p2,p107,p2833,p16890799,True.intro⟩ (by decide +kernel)

theorem p10240249583357 : Nat.Prime 10240249583357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,109,3607,500881])
    ⟨p2,p2,p13,p109,p3607,p500881,True.intro⟩ (by decide +kernel)

theorem p10240249583383 : Nat.Prime 10240249583383 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,13,31,317,1908521])
    ⟨p2,p3,p7,p13,p31,p317,p1908521,True.intro⟩ (by decide +kernel)

theorem p10240249583533 : Nat.Prime 10240249583533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853354131961])
    ⟨p2,p2,p3,p853354131961,True.intro⟩ (by decide +kernel)

theorem p10240249583813 : Nat.Prime 10240249583813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,59,43390888067])
    ⟨p2,p2,p59,p43390888067,True.intro⟩ (by decide +kernel)

theorem p10240249583831 : Nat.Prime 10240249583831 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,83,1762521443])
    ⟨p2,p5,p7,p83,p1762521443,True.intro⟩ (by decide +kernel)

theorem p10240249583891 : Nat.Prime 10240249583891 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024024958389])
    ⟨p2,p5,p1024024958389,True.intro⟩ (by decide +kernel)

theorem p10240249584407 : Nat.Prime 10240249584407 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,71,401,179836493])
    ⟨p2,p71,p401,p179836493,True.intro⟩ (by decide +kernel)

theorem p10240249585681 : Nat.Prime 10240249585681 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,3,3,5,14222568869])
    ⟨p2,p2,p2,p2,p3,p3,p5,p14222568869,True.intro⟩ (by decide +kernel)

theorem p10240249586117 : Nat.Prime 10240249586117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,43,251,2393,9011])
    ⟨p2,p2,p11,p43,p251,p2393,p9011,True.intro⟩ (by decide +kernel)

theorem p10240249586339 : Nat.Prime 10240249586339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,53,541,6053,29501])
    ⟨p2,p53,p541,p6053,p29501,True.intro⟩ (by decide +kernel)

theorem p10240249586407 : Nat.Prime 10240249586407 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,243815466343])
    ⟨p2,p3,p7,p243815466343,True.intro⟩ (by decide +kernel)

theorem p10240249586857 : Nat.Prime 10240249586857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426677066119])
    ⟨p2,p2,p2,p3,p426677066119,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
