import AllSquareTriples
import TripleFullP000
import TripleFullP006
import TripleFullP078
import TripleFullP002
import TripleFullP004
import TripleFullP007
import TripleFullP119
import TripleFullP125
import TripleFullP131
import TripleFullP100
import TripleFullP082
import TripleFullP008
import TripleFullP098
import TripleFullP108
import TripleFullP059
import TripleFullP106
import TripleFullP110
import TripleFullP001
import TripleFullP122
import TripleFullP017
import TripleFullP083
import TripleFullP114
import TripleFullP101
import TripleFullP019
import TripleFullP046
import TripleFullP120
import TripleFullP031
import TripleFullP041
import TripleFullP105
import TripleFullP063
import TripleFullP066
import TripleFullP005
import TripleFullP020
import TripleFullP086
import TripleFullP060
import TripleFullP056
import TripleFullP026
import TripleFullP036
import TripleFullP044
import TripleFullP127
import TripleFullP117
import TripleFullP092
import TripleFullP142
import TripleFullP104
import TripleFullP018
import TripleFullP012
import TripleFullP058
import TripleFullP003
import TripleFullP048
import TripleFullP030
import TripleFullP134
import TripleFullP071
import TripleFullP138
import TripleFullP069
import TripleFullP132
import TripleFullP010
import TripleFullP021
import TripleFullP039
import TripleFullP137
import TripleFullP102
import TripleFullP118
import TripleFullP109
import TripleFullP028
import TripleFullP079
import TripleFullP129
import TripleFullP074
import TripleFullP099
import TripleFullP091
import TripleFullP139
import TripleFullP072
import TripleFullP009
import TripleFullP052
import TripleFullP065
import TripleFullP121
import TripleFullP097
import TripleFullP049
import TripleFullP057
import TripleFullP042
import TripleFullP081
import TripleFullP130
import TripleFullP090
import TripleFullP095
import TripleFullP014
import TripleFullP067
import TripleFullP062
import TripleFullP135

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240326086447 : Nat.Prime 10240326086447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,409,4793,2611879])
    ⟨p2,p409,p4793,p2611879,True.intro⟩ (by decide +kernel)

theorem p10240326087811 : Nat.Prime 10240326087811 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,7,13,13,53,487,1597])
    ⟨p2,p3,p5,p7,p7,p13,p13,p53,p487,p1597,True.intro⟩ (by decide +kernel)

theorem p10240326089687 : Nat.Prime 10240326089687 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,11,2663,4691,5323])
    ⟨p2,p7,p11,p2663,p4691,p5323,True.intro⟩ (by decide +kernel)

theorem p10240326091547 : Nat.Prime 10240326091547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,109,2472314363])
    ⟨p2,p19,p109,p2472314363,True.intro⟩ (by decide +kernel)

theorem p10240326093689 : Nat.Prime 10240326093689 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,107,11962997773])
    ⟨p2,p2,p2,p107,p11962997773,True.intro⟩ (by decide +kernel)

theorem p10240326094589 : Nat.Prime 10240326094589 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,69191392531])
    ⟨p2,p2,p37,p69191392531,True.intro⟩ (by decide +kernel)

theorem p10240326095647 : Nat.Prime 10240326095647 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,167,179,57094337])
    ⟨p2,p3,p167,p179,p57094337,True.intro⟩ (by decide +kernel)

theorem p10240326096883 : Nat.Prime 10240326096883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,17,37,83,4670203])
    ⟨p2,p3,p7,p17,p37,p83,p4670203,True.intro⟩ (by decide +kernel)

theorem p10240326104543 : Nat.Prime 10240326104543 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,19,6607,40787387])
    ⟨p2,p19,p6607,p40787387,True.intro⟩ (by decide +kernel)

theorem p10240326105589 : Nat.Prime 10240326105589 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,349,271684339])
    ⟨p2,p2,p3,p3,p3,p349,p271684339,True.intro⟩ (by decide +kernel)

theorem p10240326105899 : Nat.Prime 10240326105899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,281,6113,425819])
    ⟨p2,p7,p281,p6113,p425819,True.intro⟩ (by decide +kernel)

theorem p10240326107119 : Nat.Prime 10240326107119 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,3,3037,187325323])
    ⟨p2,p3,p3,p3037,p187325323,True.intro⟩ (by decide +kernel)

theorem p10240326110591 : Nat.Prime 10240326110591 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,2683,381674473])
    ⟨p2,p5,p2683,p381674473,True.intro⟩ (by decide +kernel)

theorem p10240326113387 : Nat.Prime 10240326113387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,41,439,677,420191])
    ⟨p2,p41,p439,p677,p420191,True.intro⟩ (by decide +kernel)

theorem p10240326124393 : Nat.Prime 10240326124393 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,7,13,4688794013])
    ⟨p2,p2,p2,p3,p7,p13,p4688794013,True.intro⟩ (by decide +kernel)

theorem p10240326136057 : Nat.Prime 10240326136057 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,4903,5227,16649])
    ⟨p2,p2,p2,p3,p4903,p5227,p16649,True.intro⟩ (by decide +kernel)

theorem p10240326139447 : Nat.Prime 10240326139447 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,13,43,71,4778041])
    ⟨p2,p3,p3,p3,p13,p43,p71,p4778041,True.intro⟩ (by decide +kernel)

theorem p10240326141599 : Nat.Prime 10240326141599 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,953,767525569])
    ⟨p2,p7,p953,p767525569,True.intro⟩ (by decide +kernel)

theorem p10240326142337 : Nat.Prime 10240326142337 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,1061,75402967])
    ⟨p2,p2,p2,p2,p2,p2,p2,p1061,p75402967,True.intro⟩ (by decide +kernel)

theorem p10240326143261 : Nat.Prime 10240326143261 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,179,19709,145133])
    ⟨p2,p2,p5,p179,p19709,p145133,True.intro⟩ (by decide +kernel)

theorem p10240326143981 : Nat.Prime 10240326143981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,29,29,131,4647469])
    ⟨p2,p2,p5,p29,p29,p131,p4647469,True.intro⟩ (by decide +kernel)

theorem p10240326150361 : Nat.Prime 10240326150361 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,29,2942622457])
    ⟨p2,p2,p2,p3,p5,p29,p2942622457,True.intro⟩ (by decide +kernel)

theorem p10240326151921 : Nat.Prime 10240326151921 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,3,3,5,46447,102071])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p46447,p102071,True.intro⟩ (by decide +kernel)

theorem p10240326156799 : Nat.Prime 10240326156799 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,29,137,143193307])
    ⟨p2,p3,p3,p29,p137,p143193307,True.intro⟩ (by decide +kernel)

theorem p10240326158723 : Nat.Prime 10240326158723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,597593,778907])
    ⟨p2,p11,p597593,p778907,True.intro⟩ (by decide +kernel)

theorem p10240326159983 : Nat.Prime 10240326159983 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,311,3823,4306447])
    ⟨p2,p311,p3823,p4306447,True.intro⟩ (by decide +kernel)

theorem p10240326165899 : Nat.Prime 10240326165899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1093,4684504193])
    ⟨p2,p1093,p4684504193,True.intro⟩ (by decide +kernel)

theorem p10240326172397 : Nat.Prime 10240326172397 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,17,20899,7205753])
    ⟨p2,p2,p17,p20899,p7205753,True.intro⟩ (by decide +kernel)

theorem p10240326173239 : Nat.Prime 10240326173239 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,137,4057,438671])
    ⟨p2,p3,p7,p137,p4057,p438671,True.intro⟩ (by decide +kernel)

theorem p10240326175657 : Nat.Prime 10240326175657 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,71,19237,312397])
    ⟨p2,p2,p2,p3,p71,p19237,p312397,True.intro⟩ (by decide +kernel)

theorem p10240326180547 : Nat.Prime 10240326180547 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,11,83,267050701])
    ⟨p2,p3,p7,p11,p83,p267050701,True.intro⟩ (by decide +kernel)

theorem p10240326192221 : Nat.Prime 10240326192221 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,53,79,3617,33809])
    ⟨p2,p2,p5,p53,p79,p3617,p33809,True.intro⟩ (by decide +kernel)

theorem p10240326206023 : Nat.Prime 10240326206023 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,17,70999,128549])
    ⟨p2,p3,p11,p17,p70999,p128549,True.intro⟩ (by decide +kernel)

theorem p10240326206419 : Nat.Prime 10240326206419 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,11,22165208239])
    ⟨p2,p3,p7,p11,p22165208239,True.intro⟩ (by decide +kernel)

theorem p10240326206657 : Nat.Prime 10240326206657 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,7,13,1758297769])
    ⟨p2,p2,p2,p2,p2,p2,p7,p13,p1758297769,True.intro⟩ (by decide +kernel)

theorem p10240326209207 : Nat.Prime 10240326209207 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,73,167,419995333])
    ⟨p2,p73,p167,p419995333,True.intro⟩ (by decide +kernel)

theorem p10240326211079 : Nat.Prime 10240326211079 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,103,2909,17088457])
    ⟨p2,p103,p2909,p17088457,True.intro⟩ (by decide +kernel)

theorem p10240326212927 : Nat.Prime 10240326212927 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120163106463])
    ⟨p2,p5120163106463,True.intro⟩ (by decide +kernel)

theorem p10240326214273 : Nat.Prime 10240326214273 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3,7,11,115443793])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p7,p11,p115443793,True.intro⟩ (by decide +kernel)

theorem p10240326214883 : Nat.Prime 10240326214883 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,18257,280449313])
    ⟨p2,p18257,p280449313,True.intro⟩ (by decide +kernel)

theorem p10240326218909 : Nat.Prime 10240326218909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,37,10391,391693])
    ⟨p2,p2,p17,p37,p10391,p391693,True.intro⟩ (by decide +kernel)

theorem p10240326218999 : Nat.Prime 10240326218999 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,19,677,2311,172243])
    ⟨p2,p19,p677,p2311,p172243,True.intro⟩ (by decide +kernel)

theorem p10240326225907 : Nat.Prime 10240326225907 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,167,33767,43237])
    ⟨p2,p3,p7,p167,p33767,p43237,True.intro⟩ (by decide +kernel)

theorem p10240326226373 : Nat.Prime 10240326226373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,232734686963])
    ⟨p2,p2,p11,p232734686963,True.intro⟩ (by decide +kernel)

theorem p10240326226831 : Nat.Prime 10240326226831 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,7,17,2399,1195681])
    ⟨p2,p3,p5,p7,p17,p2399,p1195681,True.intro⟩ (by decide +kernel)

theorem p10240326226927 : Nat.Prime 10240326226927 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,3,3121,60761189])
    ⟨p2,p3,p3,p3,p3121,p60761189,True.intro⟩ (by decide +kernel)

theorem p10240326226931 : Nat.Prime 10240326226931 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024032622693])
    ⟨p2,p5,p1024032622693,True.intro⟩ (by decide +kernel)

theorem p10240326227101 : Nat.Prime 10240326227101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,31,1087,1012981])
    ⟨p2,p2,p3,p5,p5,p31,p1087,p1012981,True.intro⟩ (by decide +kernel)

theorem p10240326231997 : Nat.Prime 10240326231997 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,121908645619])
    ⟨p2,p2,p3,p7,p121908645619,True.intro⟩ (by decide +kernel)

theorem p10240326233243 : Nat.Prime 10240326233243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,7,29,53,67985117])
    ⟨p2,p7,p7,p29,p53,p67985117,True.intro⟩ (by decide +kernel)

theorem p10240326233693 : Nat.Prime 10240326233693 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,8377,16699,18301])
    ⟨p2,p2,p8377,p16699,p18301,True.intro⟩ (by decide +kernel)

theorem p10240326250771 : Nat.Prime 10240326250771 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,11,67,66164801])
    ⟨p2,p3,p5,p7,p11,p67,p66164801,True.intro⟩ (by decide +kernel)

theorem p10240326252119 : Nat.Prime 10240326252119 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,1877,2727843967])
    ⟨p2,p1877,p2727843967,True.intro⟩ (by decide +kernel)

theorem p10240326252553 : Nat.Prime 10240326252553 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,11,19,23339,87473])
    ⟨p2,p2,p2,p3,p11,p19,p23339,p87473,True.intro⟩ (by decide +kernel)

theorem p10240326258329 : Nat.Prime 10240326258329 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,19,67370567489])
    ⟨p2,p2,p2,p19,p67370567489,True.intro⟩ (by decide +kernel)

theorem p10240326259321 : Nat.Prime 10240326259321 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,3,5,85336052161])
    ⟨p2,p2,p2,p3,p5,p85336052161,True.intro⟩ (by decide +kernel)

theorem p10240326259421 : Nat.Prime 10240326259421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512016312971])
    ⟨p2,p2,p5,p512016312971,True.intro⟩ (by decide +kernel)

theorem p10240326259549 : Nat.Prime 10240326259549 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,7,11,137,80894921])
    ⟨p2,p2,p3,p7,p11,p137,p80894921,True.intro⟩ (by decide +kernel)

theorem p10240326260429 : Nat.Prime 10240326260429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,2039,114141583])
    ⟨p2,p2,p11,p2039,p114141583,True.intro⟩ (by decide +kernel)

theorem p10240326260639 : Nat.Prime 10240326260639 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2267,2258563357])
    ⟨p2,p2267,p2258563357,True.intro⟩ (by decide +kernel)

theorem p10240326260851 : Nat.Prime 10240326260851 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,7,29,336299713])
    ⟨p2,p3,p5,p5,p7,p29,p336299713,True.intro⟩ (by decide +kernel)

theorem p10240326261631 : Nat.Prime 10240326261631 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,39581,2874647])
    ⟨p2,p3,p3,p5,p39581,p2874647,True.intro⟩ (by decide +kernel)

theorem p10240326262447 : Nat.Prime 10240326262447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,7,34831041709])
    ⟨p2,p3,p7,p7,p34831041709,True.intro⟩ (by decide +kernel)

theorem p10240326262937 : Nat.Prime 10240326262937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,7,11,31,76607863])
    ⟨p2,p2,p2,p7,p7,p11,p31,p76607863,True.intro⟩ (by decide +kernel)

theorem p10240326264709 : Nat.Prime 10240326264709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,83,3427150691])
    ⟨p2,p2,p3,p3,p83,p3427150691,True.intro⟩ (by decide +kernel)

theorem p10240326266861 : Nat.Prime 10240326266861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,23,37,373,1613041])
    ⟨p2,p2,p5,p23,p37,p373,p1613041,True.intro⟩ (by decide +kernel)

theorem p10240326267029 : Nat.Prime 10240326267029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,13,31,107,5397247])
    ⟨p2,p2,p11,p13,p31,p107,p5397247,True.intro⟩ (by decide +kernel)

theorem p10240326267403 : Nat.Prime 10240326267403 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,11,421,52648951])
    ⟨p2,p3,p7,p11,p421,p52648951,True.intro⟩ (by decide +kernel)

theorem p10240326268019 : Nat.Prime 10240326268019 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,11,19,233,15020471])
    ⟨p2,p7,p11,p19,p233,p15020471,True.intro⟩ (by decide +kernel)

theorem p10240326268387 : Nat.Prime 10240326268387 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,1706721044731])
    ⟨p2,p3,p1706721044731,True.intro⟩ (by decide +kernel)

theorem p10240326269359 : Nat.Prime 10240326269359 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,3,73,113,149,1388593])
    ⟨p2,p3,p73,p113,p149,p1388593,True.intro⟩ (by decide +kernel)

theorem p10240326270257 : Nat.Prime 10240326270257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7639,83783269])
    ⟨p2,p2,p2,p2,p7639,p83783269,True.intro⟩ (by decide +kernel)

theorem p10240326270833 : Nat.Prime 10240326270833 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,59,6779,228601])
    ⟨p2,p2,p2,p2,p7,p59,p6779,p228601,True.intro⟩ (by decide +kernel)

theorem p10240326271393 : Nat.Prime 10240326271393 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,2,2,3,7,113,193,698729])
    ⟨p2,p2,p2,p2,p2,p3,p7,p113,p193,p698729,True.intro⟩ (by decide +kernel)

theorem p10240326273283 : Nat.Prime 10240326273283 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,7,67,67,139,390751])
    ⟨p2,p3,p7,p67,p67,p139,p390751,True.intro⟩ (by decide +kernel)

theorem p10240326274441 : Nat.Prime 10240326274441 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,19,4491371173])
    ⟨p2,p2,p2,p3,p5,p19,p4491371173,True.intro⟩ (by decide +kernel)

theorem p10240326274781 : Nat.Prime 10240326274781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,1987,36811871])
    ⟨p2,p2,p5,p7,p1987,p36811871,True.intro⟩ (by decide +kernel)

theorem p10240326274909 : Nat.Prime 10240326274909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,61,72823,192103])
    ⟨p2,p2,p3,p61,p72823,p192103,True.intro⟩ (by decide +kernel)

theorem p10240326276611 : Nat.Prime 10240326276611 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,346261,2957401])
    ⟨p2,p5,p346261,p2957401,True.intro⟩ (by decide +kernel)

theorem p10240326277477 : Nat.Prime 10240326277477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,43,19845593561])
    ⟨p2,p2,p3,p43,p19845593561,True.intro⟩ (by decide +kernel)

theorem p10240326278339 : Nat.Prime 10240326278339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,106649,3693037])
    ⟨p2,p13,p106649,p3693037,True.intro⟩ (by decide +kernel)

theorem p10240326278417 : Nat.Prime 10240326278417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,13,49232337877])
    ⟨p2,p2,p2,p2,p13,p49232337877,True.intro⟩ (by decide +kernel)

theorem p10240326278857 : Nat.Prime 10240326278857 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,59,2410622947])
    ⟨p2,p2,p2,p3,p3,p59,p2410622947,True.intro⟩ (by decide +kernel)

theorem p10240326281177 : Nat.Prime 10240326281177 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,328249,3899603])
    ⟨p2,p2,p2,p328249,p3899603,True.intro⟩ (by decide +kernel)

theorem p10240326281321 : Nat.Prime 10240326281321 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,5,20789,12314597])
    ⟨p2,p2,p2,p5,p20789,p12314597,True.intro⟩ (by decide +kernel)

theorem p10240326282821 : Nat.Prime 10240326282821 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512016314141])
    ⟨p2,p2,p5,p512016314141,True.intro⟩ (by decide +kernel)

theorem p10240326283897 : Nat.Prime 10240326283897 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,3,719,65937299])
    ⟨p2,p2,p2,p3,p3,p3,p719,p65937299,True.intro⟩ (by decide +kernel)

theorem p10240326284779 : Nat.Prime 10240326284779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,38593,14741197])
    ⟨p2,p3,p3,p38593,p14741197,True.intro⟩ (by decide +kernel)

theorem p10240326286103 : Nat.Prime 10240326286103 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,179,2600387579])
    ⟨p2,p11,p179,p2600387579,True.intro⟩ (by decide +kernel)

theorem p10240326287363 : Nat.Prime 10240326287363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,167,1051,29171893])
    ⟨p2,p167,p1051,p29171893,True.intro⟩ (by decide +kernel)

theorem p10240326288583 : Nat.Prime 10240326288583 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,13,12577,802969])
    ⟨p2,p3,p13,p13,p12577,p802969,True.intro⟩ (by decide +kernel)

theorem p10240326289117 : Nat.Prime 10240326289117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,7,11,7043,524521])
    ⟨p2,p2,p3,p3,p7,p11,p7043,p524521,True.intro⟩ (by decide +kernel)

theorem p10240326289159 : Nat.Prime 10240326289159 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,243817292599])
    ⟨p2,p3,p7,p243817292599,True.intro⟩ (by decide +kernel)

theorem p10240326292591 : Nat.Prime 10240326292591 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,3,5,12642378139])
    ⟨p2,p3,p3,p3,p3,p5,p12642378139,True.intro⟩ (by decide +kernel)

theorem p10240326297139 : Nat.Prime 10240326297139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,34831041827])
    ⟨p2,p3,p7,p7,p34831041827,True.intro⟩ (by decide +kernel)

theorem p10240326298751 : Nat.Prime 10240326298751 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,5,5,5,5,53,6803,22721])
    ⟨p2,p5,p5,p5,p5,p53,p6803,p22721,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
