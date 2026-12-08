import AllSquareTriples
import TripleFullP000
import TripleFullP044
import TripleFullP061
import TripleFullP105
import TripleFullP102
import TripleFullP001
import TripleFullP004
import TripleFullP131
import TripleFullP006
import TripleFullP027
import TripleFullP120
import TripleFullP116
import TripleFullP134
import TripleFullP114
import TripleFullP011
import TripleFullP045
import TripleFullP048
import TripleFullP081
import TripleFullP002
import TripleFullP010
import TripleFullP133
import TripleFullP129
import TripleFullP023
import TripleFullP128
import TripleFullP052
import TripleFullP012
import TripleFullP121
import TripleFullP100
import TripleFullP024
import TripleFullP096
import TripleFullP137
import TripleFullP028
import TripleFullP106
import TripleFullP127
import TripleFullP110
import TripleFullP005
import TripleFullP122
import TripleFullP086
import TripleFullP118
import TripleFullP068
import TripleFullP053
import TripleFullP132
import TripleFullP123
import TripleFullP084
import TripleFullP097
import TripleFullP007
import TripleFullP062
import TripleFullP054
import TripleFullP073
import TripleFullP126
import TripleFullP138
import TripleFullP041
import TripleFullP089
import TripleFullP071
import TripleFullP030
import TripleFullP046
import TripleFullP050
import TripleFullP057
import TripleFullP003
import TripleFullP018
import TripleFullP008
import TripleFullP020
import TripleFullP113
import TripleFullP065
import TripleFullP031
import TripleFullP095
import TripleFullP022
import TripleFullP051
import TripleFullP019
import TripleFullP055
import TripleFullP049
import TripleFullP067
import TripleFullP069
import TripleFullP135
import TripleFullP037
import TripleFullP087
import TripleFullP094
import TripleFullP013
import TripleFullP058
import TripleFullP083
import TripleFullP016
import TripleFullP085
import TripleFullP039

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1280031183461 : Nat.Prime 1280031183461 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,5,129403,494591])
    ⟨p2,p2,p5,p129403,p494591,True.intro⟩ (by decide +kernel)

theorem p1280040632921 : Nat.Prime 1280040632921 :=
  prime_packet (g:=11) (width:=42) (qs:=[2,2,2,5,7,31,147470119])
    ⟨p2,p2,p2,p5,p7,p31,p147470119,True.intro⟩ (by decide +kernel)

theorem p1280040696313 : Nat.Prime 1280040696313 :=
  prime_packet (g:=13) (width:=42) (qs:=[2,2,2,3,7,83,91798673])
    ⟨p2,p2,p2,p3,p7,p83,p91798673,True.intro⟩ (by decide +kernel)

theorem p1280040696317 : Nat.Prime 1280040696317 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,17,19,331,919,3257])
    ⟨p2,p2,p17,p19,p331,p919,p3257,True.intro⟩ (by decide +kernel)

theorem p1280040737861 : Nat.Prime 1280040737861 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,5,64002036893])
    ⟨p2,p2,p5,p64002036893,True.intro⟩ (by decide +kernel)

theorem p1280040790709 : Nat.Prime 1280040790709 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,19,107,4457,35317])
    ⟨p2,p2,p19,p107,p4457,p35317,True.intro⟩ (by decide +kernel)

theorem p1280054165729 : Nat.Prime 1280054165729 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,2,13,3077053283])
    ⟨p2,p2,p2,p2,p2,p13,p3077053283,True.intro⟩ (by decide +kernel)

theorem p1280055095621 : Nat.Prime 1280055095621 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,5,7,7,1306178669])
    ⟨p2,p2,p5,p7,p7,p1306178669,True.intro⟩ (by decide +kernel)

theorem p1280055127927 : Nat.Prime 1280055127927 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,213342521321])
    ⟨p2,p3,p213342521321,True.intro⟩ (by decide +kernel)

theorem p1280055200267 : Nat.Prime 1280055200267 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,733,873161801])
    ⟨p2,p733,p873161801,True.intro⟩ (by decide +kernel)

theorem p1280055200579 : Nat.Prime 1280055200579 :=
  prime_packet (g:=6) (width:=42) (qs:=[2,7,7,11,8783,135197])
    ⟨p2,p7,p7,p11,p8783,p135197,True.intro⟩ (by decide +kernel)

theorem p1280064586007 : Nat.Prime 1280064586007 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,175141,3654383])
    ⟨p2,p175141,p3654383,True.intro⟩ (by decide +kernel)

theorem p1280064708407 : Nat.Prime 1280064708407 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,11,23,197,1559,8237])
    ⟨p2,p11,p23,p197,p1559,p8237,True.intro⟩ (by decide +kernel)

theorem p1280064785711 : Nat.Prime 1280064785711 :=
  prime_packet (g:=19) (width:=42) (qs:=[2,5,128006478571])
    ⟨p2,p5,p128006478571,True.intro⟩ (by decide +kernel)

theorem p1280064798539 : Nat.Prime 1280064798539 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,19,33685915751])
    ⟨p2,p19,p33685915751,True.intro⟩ (by decide +kernel)

theorem p1706643220487 : Nat.Prime 1706643220487 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,19,44911663697])
    ⟨p2,p19,p44911663697,True.intro⟩ (by decide +kernel)

theorem p1706643229507 : Nat.Prime 1706643229507 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,97,163,659,27299])
    ⟨p2,p3,p97,p163,p659,p27299,True.intro⟩ (by decide +kernel)

theorem p1706666965621 : Nat.Prime 1706666965621 :=
  prime_packet (g:=11) (width:=42) (qs:=[2,2,3,5,28444449427])
    ⟨p2,p2,p3,p5,p28444449427,True.intro⟩ (by decide +kernel)

theorem p1706667539323 : Nat.Prime 1706667539323 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,3,281,4339,233293])
    ⟨p2,p3,p281,p4339,p233293,True.intro⟩ (by decide +kernel)

theorem p1706669785231 : Nat.Prime 1706669785231 :=
  prime_packet (g:=6) (width:=42) (qs:=[2,3,5,47,1210404103])
    ⟨p2,p3,p5,p47,p1210404103,True.intro⟩ (by decide +kernel)

theorem p1706669792963 : Nat.Prime 1706669792963 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,10079,84664639])
    ⟨p2,p10079,p84664639,True.intro⟩ (by decide +kernel)

theorem p1706669814217 : Nat.Prime 1706669814217 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,2,2,3,19,3742696961])
    ⟨p2,p2,p2,p3,p19,p3742696961,True.intro⟩ (by decide +kernel)

theorem p1706669816963 : Nat.Prime 1706669816963 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,11,1367,56749013])
    ⟨p2,p11,p1367,p56749013,True.intro⟩ (by decide +kernel)

theorem p1706669845667 : Nat.Prime 1706669845667 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,28031,30442543])
    ⟨p2,p28031,p30442543,True.intro⟩ (by decide +kernel)

theorem p1706669862083 : Nat.Prime 1706669862083 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,853334931041])
    ⟨p2,p853334931041,True.intro⟩ (by decide +kernel)

theorem p1706669863937 : Nat.Prime 1706669863937 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,2,2,2,2,2,2,73,593,38501])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p73,p593,p38501,True.intro⟩ (by decide +kernel)

theorem p1706669864533 : Nat.Prime 1706669864533 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,3,251,188874487])
    ⟨p2,p2,p3,p3,p251,p188874487,True.intro⟩ (by decide +kernel)

theorem p1706669866171 : Nat.Prime 1706669866171 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,3,5,18962998513])
    ⟨p2,p3,p3,p5,p18962998513,True.intro⟩ (by decide +kernel)

theorem p1706688264053 : Nat.Prime 1706688264053 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,19,61,368138107])
    ⟨p2,p2,p19,p61,p368138107,True.intro⟩ (by decide +kernel)

theorem p1706695042427 : Nat.Prime 1706695042427 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,11,11,11,43,3491,4271])
    ⟨p2,p11,p11,p11,p43,p3491,p4271,True.intro⟩ (by decide +kernel)

theorem p1706695198801 : Nat.Prime 1706695198801 :=
  prime_packet (g:=13) (width:=42) (qs:=[2,2,2,2,3,5,5,1422245999])
    ⟨p2,p2,p2,p2,p3,p5,p5,p1422245999,True.intro⟩ (by decide +kernel)

theorem p1706695407853 : Nat.Prime 1706695407853 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,29,4904297149])
    ⟨p2,p2,p3,p29,p4904297149,True.intro⟩ (by decide +kernel)

theorem p1706695456777 : Nat.Prime 1706695456777 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,2,2,3,9587,7417577])
    ⟨p2,p2,p2,p3,p9587,p7417577,True.intro⟩ (by decide +kernel)

theorem p1706695458011 : Nat.Prime 1706695458011 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,5,139,1227838459])
    ⟨p2,p5,p139,p1227838459,True.intro⟩ (by decide +kernel)

theorem p1706695463827 : Nat.Prime 1706695463827 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,3,43,2205032899])
    ⟨p2,p3,p3,p43,p2205032899,True.intro⟩ (by decide +kernel)

theorem p1706695464403 : Nat.Prime 1706695464403 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,3,3,29,1201,907447])
    ⟨p2,p3,p3,p3,p29,p1201,p907447,True.intro⟩ (by decide +kernel)

theorem p1706695466381 : Nat.Prime 1706695466381 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,5,491,653,266153])
    ⟨p2,p2,p5,p491,p653,p266153,True.intro⟩ (by decide +kernel)

theorem p1706695466527 : Nat.Prime 1706695466527 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,3,94816414807])
    ⟨p2,p3,p3,p94816414807,True.intro⟩ (by decide +kernel)

theorem p1706695466753 : Nat.Prime 1706695466753 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,2,2,2,2,6666779167])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p6666779167,True.intro⟩ (by decide +kernel)

theorem p1706699381393 : Nat.Prime 1706699381393 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,449,8263,28751])
    ⟨p2,p2,p2,p2,p449,p8263,p28751,True.intro⟩ (by decide +kernel)

theorem p1706701140721 : Nat.Prime 1706701140721 :=
  prime_packet (g:=13) (width:=42) (qs:=[2,2,2,2,3,3,3,5,137,5767441])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p137,p5767441,True.intro⟩ (by decide +kernel)

theorem p1706701163113 : Nat.Prime 1706701163113 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,2,2,3,3,11,61,35326651])
    ⟨p2,p2,p2,p3,p3,p11,p61,p35326651,True.intro⟩ (by decide +kernel)

theorem p1706701179011 : Nat.Prime 1706701179011 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,5,170670117901])
    ⟨p2,p5,p170670117901,True.intro⟩ (by decide +kernel)

theorem p1706701180201 : Nat.Prime 1706701180201 :=
  prime_packet (g:=29) (width:=42) (qs:=[2,2,2,3,5,5,5107,556981])
    ⟨p2,p2,p2,p3,p5,p5,p5107,p556981,True.intro⟩ (by decide +kernel)

theorem p1706701487021 : Nat.Prime 1706701487021 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,5,643,4703,28219])
    ⟨p2,p2,p5,p643,p4703,p28219,True.intro⟩ (by decide +kernel)

theorem p1706701556837 : Nat.Prime 1706701556837 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,279571,1526179])
    ⟨p2,p2,p279571,p1526179,True.intro⟩ (by decide +kernel)

theorem p1706701805987 : Nat.Prime 1706701805987 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,59,14463574627])
    ⟨p2,p59,p14463574627,True.intro⟩ (by decide +kernel)

theorem p1706701821443 : Nat.Prime 1706701821443 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,853350910721])
    ⟨p2,p853350910721,True.intro⟩ (by decide +kernel)

theorem p1706701846807 : Nat.Prime 1706701846807 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,3,3,11,23,374769839])
    ⟨p2,p3,p3,p11,p23,p374769839,True.intro⟩ (by decide +kernel)

theorem p1706701847941 : Nat.Prime 1706701847941 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,3,5,29,41,79,100943])
    ⟨p2,p2,p3,p3,p5,p29,p41,p79,p100943,True.intro⟩ (by decide +kernel)

theorem p1706701863407 : Nat.Prime 1706701863407 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,853350931703])
    ⟨p2,p853350931703,True.intro⟩ (by decide +kernel)

theorem p1706701863767 : Nat.Prime 1706701863767 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,41,20813437363])
    ⟨p2,p41,p20813437363,True.intro⟩ (by decide +kernel)

theorem p1706701864391 : Nat.Prime 1706701864391 :=
  prime_packet (g:=19) (width:=42) (qs:=[2,5,170670186439])
    ⟨p2,p5,p170670186439,True.intro⟩ (by decide +kernel)

theorem p1706701865467 : Nat.Prime 1706701865467 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,13,31,61,11571017])
    ⟨p2,p3,p13,p31,p61,p11571017,True.intro⟩ (by decide +kernel)

theorem p1706701866823 : Nat.Prime 1706701866823 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,3,3,193,389,1262927])
    ⟨p2,p3,p3,p193,p389,p1262927,True.intro⟩ (by decide +kernel)

theorem p1706704403143 : Nat.Prime 1706704403143 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,41,45179,153563])
    ⟨p2,p3,p41,p45179,p153563,True.intro⟩ (by decide +kernel)

theorem p1706705191097 : Nat.Prime 1706705191097 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,213338148887])
    ⟨p2,p2,p2,p213338148887,True.intro⟩ (by decide +kernel)

theorem p1706705492201 : Nat.Prime 1706705492201 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,5,5,43,131,1514917])
    ⟨p2,p2,p2,p5,p5,p43,p131,p1514917,True.intro⟩ (by decide +kernel)

theorem p1706706782023 : Nat.Prime 1706706782023 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,3,11,19,1361010193])
    ⟨p2,p3,p11,p19,p1361010193,True.intro⟩ (by decide +kernel)

theorem p1706707316437 : Nat.Prime 1706707316437 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,23,97,311,204983])
    ⟨p2,p2,p3,p23,p97,p311,p204983,True.intro⟩ (by decide +kernel)

theorem p1706707517633 : Nat.Prime 1706707517633 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,2,2,13,631,863,3767])
    ⟨p2,p2,p2,p2,p2,p2,p13,p631,p863,p3767,True.intro⟩ (by decide +kernel)

theorem p1706707555457 : Nat.Prime 1706707555457 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,2,2,2,83,443,362633])
    ⟨p2,p2,p2,p2,p2,p2,p2,p83,p443,p362633,True.intro⟩ (by decide +kernel)

theorem p1706707956841 : Nat.Prime 1706707956841 :=
  prime_packet (g:=7) (width:=42) (qs:=[2,2,2,3,5,14222566307])
    ⟨p2,p2,p2,p3,p5,p14222566307,True.intro⟩ (by decide +kernel)

theorem p1706708155393 : Nat.Prime 1706708155393 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,2,2,2,2,2,2,2,2,2,3,3,17,89,122399])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p17,p89,p122399,True.intro⟩ (by decide +kernel)

theorem p1706708184163 : Nat.Prime 1706708184163 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,41,167,2411,17231])
    ⟨p2,p3,p41,p167,p2411,p17231,True.intro⟩ (by decide +kernel)

theorem p1706708218801 : Nat.Prime 1706708218801 :=
  prime_packet (g:=7) (width:=42) (qs:=[2,2,2,2,3,5,5,13,13,2269,3709])
    ⟨p2,p2,p2,p2,p3,p5,p5,p13,p13,p2269,p3709,True.intro⟩ (by decide +kernel)

theorem p1706708246501 : Nat.Prime 1706708246501 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,5,5,5,29,6679,17623])
    ⟨p2,p2,p5,p5,p5,p29,p6679,p17623,True.intro⟩ (by decide +kernel)

theorem p1706708248171 : Nat.Prime 1706708248171 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,5,641,4111,21589])
    ⟨p2,p3,p5,p641,p4111,p21589,True.intro⟩ (by decide +kernel)

theorem p1706708254103 : Nat.Prime 1706708254103 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,1237,689857823])
    ⟨p2,p1237,p689857823,True.intro⟩ (by decide +kernel)

theorem p1706708260813 : Nat.Prime 1706708260813 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,142225688401])
    ⟨p2,p2,p3,p142225688401,True.intro⟩ (by decide +kernel)

theorem p1706708266463 : Nat.Prime 1706708266463 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,73,17099,683653])
    ⟨p2,p73,p17099,p683653,True.intro⟩ (by decide +kernel)

theorem p1706714389981 : Nat.Prime 1706714389981 :=
  prime_packet (g:=10) (width:=42) (qs:=[2,2,3,3,5,79,2473,48533])
    ⟨p2,p2,p3,p3,p5,p79,p2473,p48533,True.intro⟩ (by decide +kernel)

theorem p1706720113667 : Nat.Prime 1706720113667 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,853360056833])
    ⟨p2,p853360056833,True.intro⟩ (by decide +kernel)

theorem p1706720137327 : Nat.Prime 1706720137327 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,3,3,3,23,53,25927751])
    ⟨p2,p3,p3,p3,p23,p53,p25927751,True.intro⟩ (by decide +kernel)

theorem p1706720866511 : Nat.Prime 1706720866511 :=
  prime_packet (g:=13) (width:=42) (qs:=[2,5,11,647,1009,23767])
    ⟨p2,p5,p11,p647,p1009,p23767,True.intro⟩ (by decide +kernel)

theorem p1706720909011 : Nat.Prime 1706720909011 :=
  prime_packet (g:=14) (width:=42) (qs:=[2,3,5,13,13,47,2447,2927])
    ⟨p2,p3,p5,p13,p13,p47,p2447,p2927,True.intro⟩ (by decide +kernel)

theorem p1706720937407 : Nat.Prime 1706720937407 :=
  prime_packet (g:=5) (width:=42) (qs:=[2,641,5851,227533])
    ⟨p2,p641,p5851,p227533,True.intro⟩ (by decide +kernel)

theorem p1706721014101 : Nat.Prime 1706721014101 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,5,5,19031,298937])
    ⟨p2,p2,p3,p5,p5,p19031,p298937,True.intro⟩ (by decide +kernel)

theorem p1706721044731 : Nat.Prime 1706721044731 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,5,13,8293,527699])
    ⟨p2,p3,p5,p13,p8293,p527699,True.intro⟩ (by decide +kernel)

theorem p1706721054523 : Nat.Prime 1706721054523 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,11,11,47,1439,34759])
    ⟨p2,p3,p11,p11,p47,p1439,p34759,True.intro⟩ (by decide +kernel)

theorem p1706721055027 : Nat.Prime 1706721055027 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,13,13,17,23,23,187163])
    ⟨p2,p3,p13,p13,p17,p23,p23,p187163,True.intro⟩ (by decide +kernel)

theorem p1706721057521 : Nat.Prime 1706721057521 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,2,2,2,5,19,3691,304211])
    ⟨p2,p2,p2,p2,p5,p19,p3691,p304211,True.intro⟩ (by decide +kernel)

theorem p1706721064001 : Nat.Prime 1706721064001 :=
  prime_packet (g:=6) (width:=42) (qs:=[2,2,2,2,2,2,5,5,5,307,694919])
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p5,p307,p694919,True.intro⟩ (by decide +kernel)

theorem p1706721064163 : Nat.Prime 1706721064163 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,859933,992357])
    ⟨p2,p859933,p992357,True.intro⟩ (by decide +kernel)

theorem p1706721064403 : Nat.Prime 1706721064403 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,53,16101142117])
    ⟨p2,p53,p16101142117,True.intro⟩ (by decide +kernel)

theorem p1706721065527 : Nat.Prime 1706721065527 :=
  prime_packet (g:=3) (width:=42) (qs:=[2,3,284453510921])
    ⟨p2,p3,p284453510921,True.intro⟩ (by decide +kernel)

theorem p1706721066971 : Nat.Prime 1706721066971 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,5,170672106697])
    ⟨p2,p5,p170672106697,True.intro⟩ (by decide +kernel)

theorem p1706726422867 : Nat.Prime 1706726422867 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,449,8219,77081])
    ⟨p2,p3,p449,p8219,p77081,True.intro⟩ (by decide +kernel)

theorem p1706732640427 : Nat.Prime 1706732640427 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,11,2927,8834843])
    ⟨p2,p3,p11,p2927,p8834843,True.intro⟩ (by decide +kernel)

theorem p1706733599413 : Nat.Prime 1706733599413 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,6277,22658563])
    ⟨p2,p2,p3,p6277,p22658563,True.intro⟩ (by decide +kernel)

theorem p1706737030597 : Nat.Prime 1706737030597 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,2,3,3,13,13,23,1123,10861])
    ⟨p2,p2,p3,p3,p13,p13,p23,p1123,p10861,True.intro⟩ (by decide +kernel)

theorem p1706737811803 : Nat.Prime 1706737811803 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,281,2749,368243])
    ⟨p2,p3,p281,p2749,p368243,True.intro⟩ (by decide +kernel)

theorem p1706738236871 : Nat.Prime 1706738236871 :=
  prime_packet (g:=13) (width:=42) (qs:=[2,5,36151,4721137])
    ⟨p2,p5,p36151,p4721137,True.intro⟩ (by decide +kernel)

theorem p1706740052293 : Nat.Prime 1706740052293 :=
  prime_packet (g:=7) (width:=42) (qs:=[2,2,3,3,11,4309949627])
    ⟨p2,p2,p3,p3,p11,p4309949627,True.intro⟩ (by decide +kernel)

theorem p1706740107427 : Nat.Prime 1706740107427 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,3,14797,6407981])
    ⟨p2,p3,p3,p14797,p6407981,True.intro⟩ (by decide +kernel)

theorem p1706740130107 : Nat.Prime 1706740130107 :=
  prime_packet (g:=2) (width:=42) (qs:=[2,3,3,11,87541,98467])
    ⟨p2,p3,p3,p11,p87541,p98467,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
