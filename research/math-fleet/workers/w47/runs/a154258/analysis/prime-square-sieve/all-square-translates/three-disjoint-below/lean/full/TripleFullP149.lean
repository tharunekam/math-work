import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP027
import TripleFullP015
import TripleFullP128
import TripleFullP093
import TripleFullP005
import TripleFullP107
import TripleFullP004
import TripleFullP007
import TripleFullP138
import TripleFullP038
import TripleFullP090
import TripleFullP119
import TripleFullP105
import TripleFullP140
import TripleFullP139
import TripleFullP111
import TripleFullP055
import TripleFullP063
import TripleFullP024
import TripleFullP082
import TripleFullP123
import TripleFullP040
import TripleFullP127
import TripleFullP001
import TripleFullP100
import TripleFullP094
import TripleFullP114
import TripleFullP103
import TripleFullP115
import TripleFullP110
import TripleFullP042
import TripleFullP076
import TripleFullP131
import TripleFullP003
import TripleFullP116
import TripleFullP126
import TripleFullP085
import TripleFullP122
import TripleFullP017
import TripleFullP087
import TripleFullP141
import TripleFullP125
import TripleFullP008
import TripleFullP018
import TripleFullP056
import TripleFullP102
import TripleFullP012
import TripleFullP041
import TripleFullP051
import TripleFullP081
import TripleFullP077
import TripleFullP130
import TripleFullP117
import TripleFullP057
import TripleFullP083
import TripleFullP109
import TripleFullP134
import TripleFullP020
import TripleFullP025
import TripleFullP137
import TripleFullP120
import TripleFullP052
import TripleFullP009
import TripleFullP006
import TripleFullP021
import TripleFullP101
import TripleFullP135
import TripleFullP060
import TripleFullP065
import TripleFullP071
import TripleFullP098
import TripleFullP099
import TripleFullP014
import TripleFullP070
import TripleFullP039

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240018732169 : Nat.Prime 10240018732169 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,139,181,1423,35753])
    ⟨p2,p2,p2,p139,p181,p1423,p35753,True.intro⟩ (by decide +kernel)

theorem p10240018732381 : Nat.Prime 10240018732381 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,29,251,1747,13421])
    ⟨p2,p2,p3,p5,p29,p251,p1747,p13421,True.intro⟩ (by decide +kernel)

theorem p10240018738031 : Nat.Prime 10240018738031 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,37,27675726319])
    ⟨p2,p5,p37,p27675726319,True.intro⟩ (by decide +kernel)

theorem p10240018739641 : Nat.Prime 10240018739641 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,3,3,5,151,20930461])
    ⟨p2,p2,p2,p3,p3,p3,p3,p5,p151,p20930461,True.intro⟩ (by decide +kernel)

theorem p10240018739989 : Nat.Prime 10240018739989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3529,241806431])
    ⟨p2,p2,p3,p3529,p241806431,True.intro⟩ (by decide +kernel)

theorem p10240018740071 : Nat.Prime 10240018740071 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,23,389,2969,5507])
    ⟨p2,p5,p7,p23,p389,p2969,p5507,True.intro⟩ (by decide +kernel)

theorem p10240018740089 : Nat.Prime 10240018740089 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280002342511])
    ⟨p2,p2,p2,p1280002342511,True.intro⟩ (by decide +kernel)

theorem p10240018740131 : Nat.Prime 10240018740131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,78901,12978313])
    ⟨p2,p5,p78901,p12978313,True.intro⟩ (by decide +kernel)

theorem p10240018743809 : Nat.Prime 10240018743809 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,7,2857148087])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p7,p2857148087,True.intro⟩ (by decide +kernel)

theorem p10240018747757 : Nat.Prime 10240018747757 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,373,140067007])
    ⟨p2,p2,p7,p7,p373,p140067007,True.intro⟩ (by decide +kernel)

theorem p10240018757069 : Nat.Prime 10240018757069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560004689267])
    ⟨p2,p2,p2560004689267,True.intro⟩ (by decide +kernel)

theorem p10240018757779 : Nat.Prime 10240018757779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706669792963])
    ⟨p2,p3,p1706669792963,True.intro⟩ (by decide +kernel)

theorem p10240018760813 : Nat.Prime 10240018760813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5281,484757563])
    ⟨p2,p2,p5281,p484757563,True.intro⟩ (by decide +kernel)

theorem p10240018760821 : Nat.Prime 10240018760821 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,290209,588083])
    ⟨p2,p2,p3,p5,p290209,p588083,True.intro⟩ (by decide +kernel)

theorem p10240018763389 : Nat.Prime 10240018763389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,53,27751,580183])
    ⟨p2,p2,p3,p53,p27751,p580183,True.intro⟩ (by decide +kernel)

theorem p10240018786441 : Nat.Prime 10240018786441 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,5,28444496629])
    ⟨p2,p2,p2,p3,p3,p5,p28444496629,True.intro⟩ (by decide +kernel)

theorem p10240018794337 : Nat.Prime 10240018794337 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,67,349,4561727])
    ⟨p2,p2,p2,p2,p2,p3,p67,p349,p4561727,True.intro⟩ (by decide +kernel)

theorem p10240018794361 : Nat.Prime 10240018794361 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,2,2,3,3,5,41,211,1231,2671])
    ⟨p2,p2,p2,p3,p3,p5,p41,p211,p1231,p2671,True.intro⟩ (by decide +kernel)

theorem p10240018806733 : Nat.Prime 10240018806733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,13,5967376927])
    ⟨p2,p2,p3,p11,p13,p5967376927,True.intro⟩ (by decide +kernel)

theorem p10240018810207 : Nat.Prime 10240018810207 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,31,95803,574657])
    ⟨p2,p3,p31,p95803,p574657,True.intro⟩ (by decide +kernel)

theorem p10240018824169 : Nat.Prime 10240018824169 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,7,20317497667])
    ⟨p2,p2,p2,p3,p3,p7,p20317497667,True.intro⟩ (by decide +kernel)

theorem p10240018824719 : Nat.Prime 10240018824719 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,673,7607740583])
    ⟨p2,p673,p7607740583,True.intro⟩ (by decide +kernel)

theorem p10240018826371 : Nat.Prime 10240018826371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,17,347,57863021])
    ⟨p2,p3,p5,p17,p347,p57863021,True.intro⟩ (by decide +kernel)

theorem p10240018827481 : Nat.Prime 10240018827481 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,2,2,3,3,5,13,89,24584699])
    ⟨p2,p2,p2,p3,p3,p5,p13,p89,p24584699,True.intro⟩ (by decide +kernel)

theorem p10240018827937 : Nat.Prime 10240018827937 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,131,814250861])
    ⟨p2,p2,p2,p2,p2,p3,p131,p814250861,True.intro⟩ (by decide +kernel)

theorem p10240018828727 : Nat.Prime 10240018828727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,71,89,810256277])
    ⟨p2,p71,p89,p810256277,True.intro⟩ (by decide +kernel)

theorem p10240018830931 : Nat.Prime 10240018830931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,523,93235171])
    ⟨p2,p3,p5,p7,p523,p93235171,True.intro⟩ (by decide +kernel)

theorem p10240018831649 : Nat.Prime 10240018831649 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,311,1028940799])
    ⟨p2,p2,p2,p2,p2,p311,p1028940799,True.intro⟩ (by decide +kernel)

theorem p10240018832089 : Nat.Prime 10240018832089 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,3,3,127,373287359])
    ⟨p2,p2,p2,p3,p3,p3,p127,p373287359,True.intro⟩ (by decide +kernel)

theorem p10240018835597 : Nat.Prime 10240018835597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,110641,2103449])
    ⟨p2,p2,p11,p110641,p2103449,True.intro⟩ (by decide +kernel)

theorem p10240018835749 : Nat.Prime 10240018835749 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,13,65641146383])
    ⟨p2,p2,p3,p13,p65641146383,True.intro⟩ (by decide +kernel)

theorem p10240018838393 : Nat.Prime 10240018838393 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,7,1753,104311169])
    ⟨p2,p2,p2,p7,p1753,p104311169,True.intro⟩ (by decide +kernel)

theorem p10240018844477 : Nat.Prime 10240018844477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2039,1255519721])
    ⟨p2,p2,p2039,p1255519721,True.intro⟩ (by decide +kernel)

theorem p10240018845619 : Nat.Prime 10240018845619 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,97,17594534099])
    ⟨p2,p3,p97,p17594534099,True.intro⟩ (by decide +kernel)

theorem p10240018845629 : Nat.Prime 10240018845629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,13,17902130849])
    ⟨p2,p2,p11,p13,p17902130849,True.intro⟩ (by decide +kernel)

theorem p10240018848289 : Nat.Prime 10240018848289 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,3,3,43,43,6409883])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p43,p43,p6409883,True.intro⟩ (by decide +kernel)

theorem p10240018848733 : Nat.Prime 10240018848733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,181,4714557481])
    ⟨p2,p2,p3,p181,p4714557481,True.intro⟩ (by decide +kernel)

theorem p10240018848967 : Nat.Prime 10240018848967 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,107,15950185123])
    ⟨p2,p3,p107,p15950185123,True.intro⟩ (by decide +kernel)

theorem p10240018849399 : Nat.Prime 10240018849399 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,13,16547,7933903])
    ⟨p2,p3,p13,p16547,p7933903,True.intro⟩ (by decide +kernel)

theorem p10240018855643 : Nat.Prime 10240018855643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120009427821])
    ⟨p2,p5120009427821,True.intro⟩ (by decide +kernel)

theorem p10240018861463 : Nat.Prime 10240018861463 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,13,37,10644510251])
    ⟨p2,p13,p37,p10644510251,True.intro⟩ (by decide +kernel)

theorem p10240018861547 : Nat.Prime 10240018861547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,29,1481,6274283])
    ⟨p2,p19,p29,p1481,p6274283,True.intro⟩ (by decide +kernel)

theorem p10240018865369 : Nat.Prime 10240018865369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,2029,5717,6491])
    ⟨p2,p2,p2,p17,p2029,p5717,p6491,True.intro⟩ (by decide +kernel)

theorem p10240018868231 : Nat.Prime 10240018868231 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,5,173,17681,334771])
    ⟨p2,p5,p173,p17681,p334771,True.intro⟩ (by decide +kernel)

theorem p10240018873901 : Nat.Prime 10240018873901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,29,41,86122951])
    ⟨p2,p2,p5,p5,p29,p41,p86122951,True.intro⟩ (by decide +kernel)

theorem p10240018874299 : Nat.Prime 10240018874299 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,23,23,10513,102293])
    ⟨p2,p3,p3,p23,p23,p10513,p102293,True.intro⟩ (by decide +kernel)

theorem p10240018874443 : Nat.Prime 10240018874443 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,7,81269991067])
    ⟨p2,p3,p3,p7,p81269991067,True.intro⟩ (by decide +kernel)

theorem p10240018874629 : Nat.Prime 10240018874629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,218417,3906907])
    ⟨p2,p2,p3,p218417,p3906907,True.intro⟩ (by decide +kernel)

theorem p10240018877299 : Nat.Prime 10240018877299 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,37,2903,2269879])
    ⟨p2,p3,p7,p37,p2903,p2269879,True.intro⟩ (by decide +kernel)

theorem p10240018879177 : Nat.Prime 10240018879177 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,47407494811])
    ⟨p2,p2,p2,p3,p3,p3,p47407494811,True.intro⟩ (by decide +kernel)

theorem p10240018881973 : Nat.Prime 10240018881973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,67,1157849263])
    ⟨p2,p2,p3,p11,p67,p1157849263,True.intro⟩ (by decide +kernel)

theorem p10240018882109 : Nat.Prime 10240018882109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,53,1305458807])
    ⟨p2,p2,p37,p53,p1305458807,True.intro⟩ (by decide +kernel)

theorem p10240018882913 : Nat.Prime 10240018882913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,7,13,17,206852353])
    ⟨p2,p2,p2,p2,p2,p7,p13,p17,p206852353,True.intro⟩ (by decide +kernel)

theorem p10240018883803 : Nat.Prime 10240018883803 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,331,1718700719])
    ⟨p2,p3,p3,p331,p1718700719,True.intro⟩ (by decide +kernel)

theorem p10240018884779 : Nat.Prime 10240018884779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,389,13161978001])
    ⟨p2,p389,p13161978001,True.intro⟩ (by decide +kernel)

theorem p10240018885219 : Nat.Prime 10240018885219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,336361,5073923])
    ⟨p2,p3,p336361,p5073923,True.intro⟩ (by decide +kernel)

theorem p10240018885303 : Nat.Prime 10240018885303 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706669814217])
    ⟨p2,p3,p1706669814217,True.intro⟩ (by decide +kernel)

theorem p10240018885963 : Nat.Prime 10240018885963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,1237,459894857])
    ⟨p2,p3,p3,p1237,p459894857,True.intro⟩ (by decide +kernel)

theorem p10240018886107 : Nat.Prime 10240018886107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,1723,330174079])
    ⟨p2,p3,p3,p1723,p330174079,True.intro⟩ (by decide +kernel)

theorem p10240018886371 : Nat.Prime 10240018886371 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,13,13,29,709,14033])
    ⟨p2,p3,p5,p7,p13,p13,p29,p709,p14033,True.intro⟩ (by decide +kernel)

theorem p10240018890097 : Nat.Prime 10240018890097 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,213333726877])
    ⟨p2,p2,p2,p2,p3,p213333726877,True.intro⟩ (by decide +kernel)

theorem p10240018891979 : Nat.Prime 10240018891979 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,857,20063,297779])
    ⟨p2,p857,p20063,p297779,True.intro⟩ (by decide +kernel)

theorem p10240018901341 : Nat.Prime 10240018901341 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,17,31259,321163])
    ⟨p2,p2,p3,p5,p17,p31259,p321163,True.intro⟩ (by decide +kernel)

theorem p10240018901779 : Nat.Prime 10240018901779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706669816963])
    ⟨p2,p3,p1706669816963,True.intro⟩ (by decide +kernel)

theorem p10240018911127 : Nat.Prime 10240018911127 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568889939507])
    ⟨p2,p3,p3,p568889939507,True.intro⟩ (by decide +kernel)

theorem p10240018913167 : Nat.Prime 10240018913167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,29,53,107,401,3697])
    ⟨p2,p3,p7,p29,p53,p107,p401,p3697,True.intro⟩ (by decide +kernel)

theorem p10240018915759 : Nat.Prime 10240018915759 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,577,2957833309])
    ⟨p2,p3,p577,p2957833309,True.intro⟩ (by decide +kernel)

theorem p10240018920641 : Nat.Prime 10240018920641 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,5,41,780489247])
    ⟨p2,p2,p2,p2,p2,p2,p5,p41,p780489247,True.intro⟩ (by decide +kernel)

theorem p10240018936319 : Nat.Prime 10240018936319 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,10321,16843,29453])
    ⟨p2,p10321,p16843,p29453,True.intro⟩ (by decide +kernel)

theorem p10240018936331 : Nat.Prime 10240018936331 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,19,241,953,234659])
    ⟨p2,p5,p19,p241,p953,p234659,True.intro⟩ (by decide +kernel)

theorem p10240018936373 : Nat.Prime 10240018936373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560004734093])
    ⟨p2,p2,p2560004734093,True.intro⟩ (by decide +kernel)

theorem p10240018936457 : Nat.Prime 10240018936457 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,271,4723255967])
    ⟨p2,p2,p2,p271,p4723255967,True.intro⟩ (by decide +kernel)

theorem p10240018952329 : Nat.Prime 10240018952329 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,3,11,19,107,6359723])
    ⟨p2,p2,p2,p3,p3,p11,p19,p107,p6359723,True.intro⟩ (by decide +kernel)

theorem p10240018957247 : Nat.Prime 10240018957247 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,13,29,761,2521,7079])
    ⟨p2,p13,p29,p761,p2521,p7079,True.intro⟩ (by decide +kernel)

theorem p10240018957367 : Nat.Prime 10240018957367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,11,37,1143625079])
    ⟨p2,p11,p11,p37,p1143625079,True.intro⟩ (by decide +kernel)

theorem p10240018960247 : Nat.Prime 10240018960247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,31,41,59,107,131,4871])
    ⟨p2,p31,p41,p59,p107,p131,p4871,True.intro⟩ (by decide +kernel)

theorem p10240018972619 : Nat.Prime 10240018972619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,163,31411101143])
    ⟨p2,p163,p31411101143,True.intro⟩ (by decide +kernel)

theorem p10240018980929 : Nat.Prime 10240018980929 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,11,311,419,111623])
    ⟨p2,p2,p2,p2,p2,p2,p11,p311,p419,p111623,True.intro⟩ (by decide +kernel)

theorem p10240019003759 : Nat.Prime 10240019003759 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2347,22807,95651])
    ⟨p2,p2347,p22807,p95651,True.intro⟩ (by decide +kernel)

theorem p10240019004557 : Nat.Prime 10240019004557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,11,317,66741527])
    ⟨p2,p2,p11,p11,p317,p66741527,True.intro⟩ (by decide +kernel)

theorem p10240019004599 : Nat.Prime 10240019004599 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,17,301177029547])
    ⟨p2,p17,p301177029547,True.intro⟩ (by decide +kernel)

theorem p10240019005903 : Nat.Prime 10240019005903 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,1009,13367,18077])
    ⟨p2,p3,p7,p1009,p13367,p18077,True.intro⟩ (by decide +kernel)

theorem p10240019010359 : Nat.Prime 10240019010359 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,79,757,2389,35837])
    ⟨p2,p79,p757,p2389,p35837,True.intro⟩ (by decide +kernel)

theorem p10240019014681 : Nat.Prime 10240019014681 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,2,2,3,3,5,7,13,312576893])
    ⟨p2,p2,p2,p3,p3,p5,p7,p13,p312576893,True.intro⟩ (by decide +kernel)

theorem p10240019014969 : Nat.Prime 10240019014969 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,2,2,3,3,17,127,149,442109])
    ⟨p2,p2,p2,p3,p3,p17,p127,p149,p442109,True.intro⟩ (by decide +kernel)

theorem p10240019018003 : Nat.Prime 10240019018003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,1039,214253233])
    ⟨p2,p23,p1039,p214253233,True.intro⟩ (by decide +kernel)

theorem p10240019022017 : Nat.Prime 10240019022017 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,7,31379,728423])
    ⟨p2,p2,p2,p2,p2,p2,p7,p31379,p728423,True.intro⟩ (by decide +kernel)

theorem p10240019024159 : Nat.Prime 10240019024159 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,11,43,109,1289711])
    ⟨p2,p7,p11,p11,p43,p109,p1289711,True.intro⟩ (by decide +kernel)

theorem p10240019024161 : Nat.Prime 10240019024161 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,5,347,61479461])
    ⟨p2,p2,p2,p2,p2,p3,p5,p347,p61479461,True.intro⟩ (by decide +kernel)

theorem p10240019024351 : Nat.Prime 10240019024351 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,5,23,211,42200779])
    ⟨p2,p5,p5,p23,p211,p42200779,True.intro⟩ (by decide +kernel)

theorem p10240019024551 : Nat.Prime 10240019024551 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,5,7,191,51059681])
    ⟨p2,p3,p5,p5,p7,p191,p51059681,True.intro⟩ (by decide +kernel)

theorem p10240019024933 : Nat.Prime 10240019024933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,29,43,191,367,29287])
    ⟨p2,p2,p29,p43,p191,p367,p29287,True.intro⟩ (by decide +kernel)

theorem p10240019026847 : Nat.Prime 10240019026847 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,7,19,29,1327459039])
    ⟨p2,p7,p19,p29,p1327459039,True.intro⟩ (by decide +kernel)

theorem p10240019027263 : Nat.Prime 10240019027263 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568889945959])
    ⟨p2,p3,p3,p568889945959,True.intro⟩ (by decide +kernel)

theorem p10240019031533 : Nat.Prime 10240019031533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,199,12011,1071047])
    ⟨p2,p2,p199,p12011,p1071047,True.intro⟩ (by decide +kernel)

theorem p10240019032247 : Nat.Prime 10240019032247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,97,379,1571,88651])
    ⟨p2,p97,p379,p1571,p88651,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
