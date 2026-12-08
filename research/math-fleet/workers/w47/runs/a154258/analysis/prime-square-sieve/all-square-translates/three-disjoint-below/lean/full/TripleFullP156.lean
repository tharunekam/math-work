import AllSquareTriples
import TripleFullP000
import TripleFullP141
import TripleFullP103
import TripleFullP093
import TripleFullP087
import TripleFullP011
import TripleFullP101
import TripleFullP133
import TripleFullP003
import TripleFullP055
import TripleFullP111
import TripleFullP134
import TripleFullP054
import TripleFullP073
import TripleFullP061
import TripleFullP130
import TripleFullP001
import TripleFullP033
import TripleFullP047
import TripleFullP105
import TripleFullP002
import TripleFullP060
import TripleFullP028
import TripleFullP046
import TripleFullP085
import TripleFullP131
import TripleFullP041
import TripleFullP030
import TripleFullP042
import TripleFullP037
import TripleFullP119
import TripleFullP140
import TripleFullP132
import TripleFullP088
import TripleFullP115
import TripleFullP045
import TripleFullP099
import TripleFullP024
import TripleFullP106
import TripleFullP015
import TripleFullP036
import TripleFullP114
import TripleFullP059
import TripleFullP078
import TripleFullP108
import TripleFullP118
import TripleFullP100
import TripleFullP026
import TripleFullP068
import TripleFullP006
import TripleFullP110
import TripleFullP070
import TripleFullP136
import TripleFullP004
import TripleFullP022
import TripleFullP027
import TripleFullP113
import TripleFullP023
import TripleFullP098
import TripleFullP069
import TripleFullP063
import TripleFullP072
import TripleFullP117
import TripleFullP039
import TripleFullP137
import TripleFullP126
import TripleFullP102
import TripleFullP014
import TripleFullP122
import TripleFullP025
import TripleFullP121
import TripleFullP065
import TripleFullP138
import TripleFullP135
import TripleFullP007
import TripleFullP052
import TripleFullP012
import TripleFullP086
import TripleFullP092
import TripleFullP125
import TripleFullP129
import TripleFullP049
import TripleFullP021
import TripleFullP018
import TripleFullP107
import TripleFullP040

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240166441459 : Nat.Prime 10240166441459 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120083220729])
    ⟨p2,p5120083220729,True.intro⟩ (by decide +kernel)

theorem p10240166525779 : Nat.Prime 10240166525779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,7,113,102744833])
    ⟨p2,p3,p3,p7,p7,p113,p102744833,True.intro⟩ (by decide +kernel)

theorem p10240166570797 : Nat.Prime 10240166570797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,3,3,181,19401751])
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p181,p19401751,True.intro⟩ (by decide +kernel)

theorem p10240166629981 : Nat.Prime 10240166629981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,7,17,19,8387117])
    ⟨p2,p2,p3,p3,p3,p5,p7,p17,p19,p8387117,True.intro⟩ (by decide +kernel)

theorem p10240166639057 : Nat.Prime 10240166639057 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,9241,69257701])
    ⟨p2,p2,p2,p2,p9241,p69257701,True.intro⟩ (by decide +kernel)

theorem p10240166728769 : Nat.Prime 10240166728769 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,160002605137])
    ⟨p2,p2,p2,p2,p2,p2,p160002605137,True.intro⟩ (by decide +kernel)

theorem p10240166744609 : Nat.Prime 10240166744609 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,421,2531,300319])
    ⟨p2,p2,p2,p2,p2,p421,p2531,p300319,True.intro⟩ (by decide +kernel)

theorem p10240166955721 : Nat.Prime 10240166955721 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,13,13,504939199])
    ⟨p2,p2,p2,p3,p5,p13,p13,p504939199,True.intro⟩ (by decide +kernel)

theorem p10240166962037 : Nat.Prime 10240166962037 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,232731067319])
    ⟨p2,p2,p11,p232731067319,True.intro⟩ (by decide +kernel)

theorem p10240167009769 : Nat.Prime 10240167009769 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,278329,1532983])
    ⟨p2,p2,p2,p3,p278329,p1532983,True.intro⟩ (by decide +kernel)

theorem p10240167080131 : Nat.Prime 10240167080131 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,13,181,281,516247])
    ⟨p2,p3,p5,p13,p181,p281,p516247,True.intro⟩ (by decide +kernel)

theorem p10240167097981 : Nat.Prime 10240167097981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,56889817211])
    ⟨p2,p2,p3,p3,p5,p56889817211,True.intro⟩ (by decide +kernel)

theorem p10240167098219 : Nat.Prime 10240167098219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,557,56443,162859])
    ⟨p2,p557,p56443,p162859,True.intro⟩ (by decide +kernel)

theorem p10240167098431 : Nat.Prime 10240167098431 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,5,83,152315441])
    ⟨p2,p3,p3,p3,p3,p5,p83,p152315441,True.intro⟩ (by decide +kernel)

theorem p10240167106369 : Nat.Prime 10240167106369 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,3,3,3,3,1511,435769])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p1511,p435769,True.intro⟩ (by decide +kernel)

theorem p10240167143977 : Nat.Prime 10240167143977 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,11,37097,149371])
    ⟨p2,p2,p2,p3,p7,p11,p37097,p149371,True.intro⟩ (by decide +kernel)

theorem p10240167151691 : Nat.Prime 10240167151691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,37,557,7098263])
    ⟨p2,p5,p7,p37,p557,p7098263,True.intro⟩ (by decide +kernel)

theorem p10240167239947 : Nat.Prime 10240167239947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,81271168571])
    ⟨p2,p3,p3,p7,p81271168571,True.intro⟩ (by decide +kernel)

theorem p10240167240577 : Nat.Prime 10240167240577 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3,7,13,983,99371])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p13,p983,p99371,True.intro⟩ (by decide +kernel)

theorem p10240167241463 : Nat.Prime 10240167241463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,401,1979,6451889])
    ⟨p2,p401,p1979,p6451889,True.intro⟩ (by decide +kernel)

theorem p10240167257681 : Nat.Prime 10240167257681 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,128002090721])
    ⟨p2,p2,p2,p2,p5,p128002090721,True.intro⟩ (by decide +kernel)

theorem p10240167294257 : Nat.Prime 10240167294257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,139,43103,106823])
    ⟨p2,p2,p2,p2,p139,p43103,p106823,True.intro⟩ (by decide +kernel)

theorem p10240167415381 : Nat.Prime 10240167415381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,7,17,29,641,77153])
    ⟨p2,p2,p3,p5,p7,p17,p29,p641,p77153,True.intro⟩ (by decide +kernel)

theorem p10240167449219 : Nat.Prime 10240167449219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,311,2351898817])
    ⟨p2,p7,p311,p2351898817,True.intro⟩ (by decide +kernel)

theorem p10240167471077 : Nat.Prime 10240167471077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560041867769])
    ⟨p2,p2,p2560041867769,True.intro⟩ (by decide +kernel)

theorem p10240167557791 : Nat.Prime 10240167557791 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,113779639531])
    ⟨p2,p3,p3,p5,p113779639531,True.intro⟩ (by decide +kernel)

theorem p10240167560807 : Nat.Prime 10240167560807 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,502409,10191067])
    ⟨p2,p502409,p10191067,True.intro⟩ (by decide +kernel)

theorem p10240167567809 : Nat.Prime 10240167567809 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,139,1151097973])
    ⟨p2,p2,p2,p2,p2,p2,p139,p1151097973,True.intro⟩ (by decide +kernel)

theorem p10240167593437 : Nat.Prime 10240167593437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,293,1879,140909])
    ⟨p2,p2,p3,p11,p293,p1879,p140909,True.intro⟩ (by decide +kernel)

theorem p10240167610979 : Nat.Prime 10240167610979 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,104803,48854363])
    ⟨p2,p104803,p48854363,True.intro⟩ (by decide +kernel)

theorem p10240167611903 : Nat.Prime 10240167611903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,29101,175941851])
    ⟨p2,p29101,p175941851,True.intro⟩ (by decide +kernel)

theorem p10240167614197 : Nat.Prime 10240167614197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,71,13009,71069])
    ⟨p2,p2,p3,p13,p71,p13009,p71069,True.intro⟩ (by decide +kernel)

theorem p10240167614609 : Nat.Prime 10240167614609 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,23,31,897630401])
    ⟨p2,p2,p2,p2,p23,p31,p897630401,True.intro⟩ (by decide +kernel)

theorem p10240167614927 : Nat.Prime 10240167614927 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,17,163,108690509])
    ⟨p2,p17,p17,p163,p108690509,True.intro⟩ (by decide +kernel)

theorem p10240167699911 : Nat.Prime 10240167699911 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,401593,2549887])
    ⟨p2,p5,p401593,p2549887,True.intro⟩ (by decide +kernel)

theorem p10240167699913 : Nat.Prime 10240167699913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,967,441234389])
    ⟨p2,p2,p2,p3,p967,p441234389,True.intro⟩ (by decide +kernel)

theorem p10240167746279 : Nat.Prime 10240167746279 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,61,347,241889917])
    ⟨p2,p61,p347,p241889917,True.intro⟩ (by decide +kernel)

theorem p10240167767017 : Nat.Prime 10240167767017 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,11,19,2041500751])
    ⟨p2,p2,p2,p3,p11,p19,p2041500751,True.intro⟩ (by decide +kernel)

theorem p10240167808489 : Nat.Prime 10240167808489 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,17,457,54920023])
    ⟨p2,p2,p2,p3,p17,p457,p54920023,True.intro⟩ (by decide +kernel)

theorem p10240167929843 : Nat.Prime 10240167929843 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,163,33773,930079])
    ⟨p2,p163,p33773,p930079,True.intro⟩ (by decide +kernel)

theorem p10240167929879 : Nat.Prime 10240167929879 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,31,165163998869])
    ⟨p2,p31,p165163998869,True.intro⟩ (by decide +kernel)

theorem p10240167997219 : Nat.Prime 10240167997219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,4397,388149799])
    ⟨p2,p3,p4397,p388149799,True.intro⟩ (by decide +kernel)

theorem p10240168017727 : Nat.Prime 10240168017727 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,311,523,1165873])
    ⟨p2,p3,p3,p3,p311,p523,p1165873,True.intro⟩ (by decide +kernel)

theorem p10240168062221 : Nat.Prime 10240168062221 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,512008403111])
    ⟨p2,p2,p5,p512008403111,True.intro⟩ (by decide +kernel)

theorem p10240168072997 : Nat.Prime 10240168072997 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2843,25339,35537])
    ⟨p2,p2,p2843,p25339,p35537,True.intro⟩ (by decide +kernel)

theorem p10240168076191 : Nat.Prime 10240168076191 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,13,13,673252339])
    ⟨p2,p3,p3,p5,p13,p13,p673252339,True.intro⟩ (by decide +kernel)

theorem p10240168302041 : Nat.Prime 10240168302041 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,47,53,102771661])
    ⟨p2,p2,p2,p5,p47,p53,p102771661,True.intro⟩ (by decide +kernel)

theorem p10240168303049 : Nat.Prime 10240168303049 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,27481,46578401])
    ⟨p2,p2,p2,p27481,p46578401,True.intro⟩ (by decide +kernel)

theorem p10240168356881 : Nat.Prime 10240168356881 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,5,7,11,43,38659651])
    ⟨p2,p2,p2,p2,p5,p7,p11,p43,p38659651,True.intro⟩ (by decide +kernel)

theorem p10240168443671 : Nat.Prime 10240168443671 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,11,11,8719,970633])
    ⟨p2,p5,p11,p11,p8719,p970633,True.intro⟩ (by decide +kernel)

theorem p10240168444171 : Nat.Prime 10240168444171 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,3,5,7,43,1931,587269])
    ⟨p2,p3,p5,p7,p43,p1931,p587269,True.intro⟩ (by decide +kernel)

theorem p10240168578319 : Nat.Prime 10240168578319 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,61,947,1406879])
    ⟨p2,p3,p3,p7,p61,p947,p1406879,True.intro⟩ (by decide +kernel)

theorem p10240168648009 : Nat.Prime 10240168648009 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,13,19,1727423861])
    ⟨p2,p2,p2,p3,p13,p19,p1727423861,True.intro⟩ (by decide +kernel)

theorem p10240168674061 : Nat.Prime 10240168674061 :=
  prime_packet (g:=24) (width:=45) (qs:=[2,2,3,3,5,13,17,2879,89413])
    ⟨p2,p2,p3,p3,p5,p13,p17,p2879,p89413,True.intro⟩ (by decide +kernel)

theorem p10240168674223 : Nat.Prime 10240168674223 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568898259679])
    ⟨p2,p3,p3,p568898259679,True.intro⟩ (by decide +kernel)

theorem p10240168684939 : Nat.Prime 10240168684939 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,103,16569852241])
    ⟨p2,p3,p103,p16569852241,True.intro⟩ (by decide +kernel)

theorem p10240168720429 : Nat.Prime 10240168720429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,1151,82377391])
    ⟨p2,p2,p3,p3,p3,p1151,p82377391,True.intro⟩ (by decide +kernel)

theorem p10240168816147 : Nat.Prime 10240168816147 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,17,100393811923])
    ⟨p2,p3,p17,p100393811923,True.intro⟩ (by decide +kernel)

theorem p10240168870123 : Nat.Prime 10240168870123 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,11923,143143069])
    ⟨p2,p3,p11923,p143143069,True.intro⟩ (by decide +kernel)

theorem p10240168958027 : Nat.Prime 10240168958027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,127,5759375117])
    ⟨p2,p7,p127,p5759375117,True.intro⟩ (by decide +kernel)

theorem p10240168967753 : Nat.Prime 10240168967753 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,1181,2081,30637])
    ⟨p2,p2,p2,p17,p1181,p2081,p30637,True.intro⟩ (by decide +kernel)

theorem p10240169012147 : Nat.Prime 10240169012147 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120084506073])
    ⟨p2,p5120084506073,True.intro⟩ (by decide +kernel)

theorem p10240169047777 : Nat.Prime 10240169047777 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,3,3,3950682503])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p3950682503,True.intro⟩ (by decide +kernel)

theorem p10240169134031 : Nat.Prime 10240169134031 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,11,293,461,689201])
    ⟨p2,p5,p11,p293,p461,p689201,True.intro⟩ (by decide +kernel)

theorem p10240169222303 : Nat.Prime 10240169222303 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,19,1399,192621971])
    ⟨p2,p19,p1399,p192621971,True.intro⟩ (by decide +kernel)

theorem p10240169276153 : Nat.Prime 10240169276153 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280021159519])
    ⟨p2,p2,p2,p1280021159519,True.intro⟩ (by decide +kernel)

theorem p10240169279009 : Nat.Prime 10240169279009 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,320005289969])
    ⟨p2,p2,p2,p2,p2,p320005289969,True.intro⟩ (by decide +kernel)

theorem p10240169295731 : Nat.Prime 10240169295731 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,11,93092448143])
    ⟨p2,p5,p11,p93092448143,True.intro⟩ (by decide +kernel)

theorem p10240169330609 : Nat.Prime 10240169330609 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,136099,671791])
    ⟨p2,p2,p2,p2,p7,p136099,p671791,True.intro⟩ (by decide +kernel)

theorem p10240169398259 : Nat.Prime 10240169398259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222612378223])
    ⟨p2,p23,p222612378223,True.intro⟩ (by decide +kernel)

theorem p10240169410969 : Nat.Prime 10240169410969 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,7,61,27953,35747])
    ⟨p2,p2,p2,p3,p7,p61,p27953,p35747,True.intro⟩ (by decide +kernel)

theorem p10240169417839 : Nat.Prime 10240169417839 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,137,5711,242371])
    ⟨p2,p3,p3,p3,p137,p5711,p242371,True.intro⟩ (by decide +kernel)

theorem p10240169418257 : Nat.Prime 10240169418257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640010588641])
    ⟨p2,p2,p2,p2,p640010588641,True.intro⟩ (by decide +kernel)

theorem p10240169506117 : Nat.Prime 10240169506117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,10607,7313759])
    ⟨p2,p2,p3,p11,p10607,p7313759,True.intro⟩ (by decide +kernel)

theorem p10240169560553 : Nat.Prime 10240169560553 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,25643,49916983])
    ⟨p2,p2,p2,p25643,p49916983,True.intro⟩ (by decide +kernel)

theorem p10240169593967 : Nat.Prime 10240169593967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393852676691])
    ⟨p2,p13,p393852676691,True.intro⟩ (by decide +kernel)

theorem p10240169640419 : Nat.Prime 10240169640419 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120084820209])
    ⟨p2,p5120084820209,True.intro⟩ (by decide +kernel)

theorem p10240169644511 : Nat.Prime 10240169644511 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,13,13,151,40127629])
    ⟨p2,p5,p13,p13,p151,p40127629,True.intro⟩ (by decide +kernel)

theorem p10240169645239 : Nat.Prime 10240169645239 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,13,67,1959466063])
    ⟨p2,p3,p13,p67,p1959466063,True.intro⟩ (by decide +kernel)

theorem p10240169646823 : Nat.Prime 10240169646823 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,37,46126890301])
    ⟨p2,p3,p37,p46126890301,True.intro⟩ (by decide +kernel)

theorem p10240169647289 : Nat.Prime 10240169647289 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,9803,18653491])
    ⟨p2,p2,p2,p7,p9803,p18653491,True.intro⟩ (by decide +kernel)

theorem p10240169648251 : Nat.Prime 10240169648251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,5,13653559531])
    ⟨p2,p3,p5,p5,p5,p13653559531,True.intro⟩ (by decide +kernel)

theorem p10240169648281 : Nat.Prime 10240169648281 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,5,11,13,1487,401309])
    ⟨p2,p2,p2,p3,p5,p11,p13,p1487,p401309,True.intro⟩ (by decide +kernel)

theorem p10240169648459 : Nat.Prime 10240169648459 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1949,2627031721])
    ⟨p2,p1949,p2627031721,True.intro⟩ (by decide +kernel)

theorem p10240169651273 : Nat.Prime 10240169651273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,461,1087,232217])
    ⟨p2,p2,p2,p11,p461,p1087,p232217,True.intro⟩ (by decide +kernel)

theorem p10240169656117 : Nat.Prime 10240169656117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,17,941,53344219])
    ⟨p2,p2,p3,p17,p941,p53344219,True.intro⟩ (by decide +kernel)

theorem p10240169658041 : Nat.Prime 10240169658041 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,7,36572034493])
    ⟨p2,p2,p2,p5,p7,p36572034493,True.intro⟩ (by decide +kernel)

theorem p10240169665961 : Nat.Prime 10240169665961 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,13,197,547,182747])
    ⟨p2,p2,p2,p5,p13,p197,p547,p182747,True.intro⟩ (by decide +kernel)

theorem p10240169673883 : Nat.Prime 10240169673883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,267941,6369667])
    ⟨p2,p3,p267941,p6369667,True.intro⟩ (by decide +kernel)

theorem p10240169790359 : Nat.Prime 10240169790359 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5120084895179])
    ⟨p2,p5120084895179,True.intro⟩ (by decide +kernel)

theorem p10240169790377 : Nat.Prime 10240169790377 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,151,373,1021,22259])
    ⟨p2,p2,p2,p151,p373,p1021,p22259,True.intro⟩ (by decide +kernel)

theorem p10240169790443 : Nat.Prime 10240169790443 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,59,107,17791,45587])
    ⟨p2,p59,p107,p17791,p45587,True.intro⟩ (by decide +kernel)

theorem p10240169811107 : Nat.Prime 10240169811107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23143,221236871])
    ⟨p2,p23143,p221236871,True.intro⟩ (by decide +kernel)

theorem p10240169966053 : Nat.Prime 10240169966053 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,103,637302089])
    ⟨p2,p2,p3,p13,p103,p637302089,True.intro⟩ (by decide +kernel)

theorem p10240170056927 : Nat.Prime 10240170056927 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,47,109133,998213])
    ⟨p2,p47,p109133,p998213,True.intro⟩ (by decide +kernel)

theorem p10240170100439 : Nat.Prime 10240170100439 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,991,55681,92789])
    ⟨p2,p991,p55681,p92789,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
