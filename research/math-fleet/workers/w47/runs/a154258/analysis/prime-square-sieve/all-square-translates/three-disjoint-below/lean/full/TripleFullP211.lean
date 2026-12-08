import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP037
import TripleFullP083
import TripleFullP067
import TripleFullP076
import TripleFullP117
import TripleFullP006
import TripleFullP120
import TripleFullP099
import TripleFullP081
import TripleFullP128
import TripleFullP109
import TripleFullP075
import TripleFullP001
import TripleFullP136
import TripleFullP004
import TripleFullP105
import TripleFullP131
import TripleFullP130
import TripleFullP122
import TripleFullP102
import TripleFullP012
import TripleFullP113
import TripleFullP009
import TripleFullP025
import TripleFullP018
import TripleFullP127
import TripleFullP137
import TripleFullP050
import TripleFullP094
import TripleFullP014
import TripleFullP038
import TripleFullP116
import TripleFullP046
import TripleFullP002
import TripleFullP096
import TripleFullP124
import TripleFullP115
import TripleFullP058
import TripleFullP069
import TripleFullP033
import TripleFullP072
import TripleFullP118
import TripleFullP125
import TripleFullP049
import TripleFullP134
import TripleFullP023
import TripleFullP070
import TripleFullP003
import TripleFullP026
import TripleFullP129
import TripleFullP104
import TripleFullP011
import TripleFullP126
import TripleFullP068
import TripleFullP112
import TripleFullP077
import TripleFullP123
import TripleFullP015
import TripleFullP036
import TripleFullP019
import TripleFullP121
import TripleFullP132
import TripleFullP066
import TripleFullP139
import TripleFullP021
import TripleFullP048
import TripleFullP005
import TripleFullP101
import TripleFullP138
import TripleFullP034
import TripleFullP135
import TripleFullP007
import TripleFullP090
import TripleFullP051
import TripleFullP055
import TripleFullP087
import TripleFullP008
import TripleFullP013
import TripleFullP103

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240518354991 : Nat.Prime 10240518354991 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,7,11,8191,77317])
    ⟨p2,p3,p5,p7,p7,p11,p8191,p77317,True.intro⟩ (by decide +kernel)

theorem p10240518355153 : Nat.Prime 10240518355153 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,17,17,151,4888841])
    ⟨p2,p2,p2,p2,p3,p17,p17,p151,p4888841,True.intro⟩ (by decide +kernel)

theorem p10240518355279 : Nat.Prime 10240518355279 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,850337,2007149])
    ⟨p2,p3,p850337,p2007149,True.intro⟩ (by decide +kernel)

theorem p10240518356449 : Nat.Prime 10240518356449 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,73,1461261181])
    ⟨p2,p2,p2,p2,p2,p3,p73,p1461261181,True.intro⟩ (by decide +kernel)

theorem p10240518356477 : Nat.Prime 10240518356477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,113,4547,4982629])
    ⟨p2,p2,p113,p4547,p4982629,True.intro⟩ (by decide +kernel)

theorem p10240518356617 : Nat.Prime 10240518356617 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,127,3359750117])
    ⟨p2,p2,p2,p3,p127,p3359750117,True.intro⟩ (by decide +kernel)

theorem p10240518356839 : Nat.Prime 10240518356839 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,11,137,53930959])
    ⟨p2,p3,p3,p7,p11,p137,p53930959,True.intro⟩ (by decide +kernel)

theorem p10240518357737 : Nat.Prime 10240518357737 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,109,167,4136567])
    ⟨p2,p2,p2,p17,p109,p167,p4136567,True.intro⟩ (by decide +kernel)

theorem p10240518358897 : Nat.Prime 10240518358897 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,7,30477733211])
    ⟨p2,p2,p2,p2,p3,p7,p30477733211,True.intro⟩ (by decide +kernel)

theorem p10240518359041 : Nat.Prime 10240518359041 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,2,2,3,5,333350207])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p333350207,True.intro⟩ (by decide +kernel)

theorem p10240518360151 : Nat.Prime 10240518360151 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,3,3,5,5,13,17,53,1942859])
    ⟨p2,p3,p3,p5,p5,p13,p17,p53,p1942859,True.intro⟩ (by decide +kernel)

theorem p10240518360173 : Nat.Prime 10240518360173 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,127,613,802073])
    ⟨p2,p2,p41,p127,p613,p802073,True.intro⟩ (by decide +kernel)

theorem p10240518360211 : Nat.Prime 10240518360211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,341350612007])
    ⟨p2,p3,p5,p341350612007,True.intro⟩ (by decide +kernel)

theorem p10240518360217 : Nat.Prime 10240518360217 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3011,141709819])
    ⟨p2,p2,p2,p3,p3011,p141709819,True.intro⟩ (by decide +kernel)

theorem p10240518360227 : Nat.Prime 10240518360227 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,11,66496872469])
    ⟨p2,p7,p11,p66496872469,True.intro⟩ (by decide +kernel)

theorem p10240518360253 : Nat.Prime 10240518360253 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,17,50198619413])
    ⟨p2,p2,p3,p17,p50198619413,True.intro⟩ (by decide +kernel)

theorem p10240518360769 : Nat.Prime 10240518360769 :=
  prime_packet (g:=39) (width:=45) (qs:=[2,2,2,2,2,2,3,53336033129])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53336033129,True.intro⟩ (by decide +kernel)

theorem p10240518360827 : Nat.Prime 10240518360827 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,79,4985646719])
    ⟨p2,p13,p79,p4985646719,True.intro⟩ (by decide +kernel)

theorem p10240518361141 : Nat.Prime 10240518361141 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,233,81390227])
    ⟨p2,p2,p3,p3,p3,p5,p233,p81390227,True.intro⟩ (by decide +kernel)

theorem p10240518361789 : Nat.Prime 10240518361789 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,3,11,13,173,1123,3413])
    ⟨p2,p2,p3,p3,p3,p11,p13,p173,p1123,p3413,True.intro⟩ (by decide +kernel)

theorem p10240518362059 : Nat.Prime 10240518362059 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,3,3,41,53,2741,10613])
    ⟨p2,p3,p3,p3,p3,p41,p53,p2741,p10613,True.intro⟩ (by decide +kernel)

theorem p10240518362117 : Nat.Prime 10240518362117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,491,744873317])
    ⟨p2,p2,p7,p491,p744873317,True.intro⟩ (by decide +kernel)

theorem p10240518364369 : Nat.Prime 10240518364369 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,941,7523,30137])
    ⟨p2,p2,p2,p2,p3,p941,p7523,p30137,True.intro⟩ (by decide +kernel)

theorem p10240518365087 : Nat.Prime 10240518365087 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,19,29,593,883,17747])
    ⟨p2,p19,p29,p593,p883,p17747,True.intro⟩ (by decide +kernel)

theorem p10240518366521 : Nat.Prime 10240518366521 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,13,19693304551])
    ⟨p2,p2,p2,p5,p13,p19693304551,True.intro⟩ (by decide +kernel)

theorem p10240518366581 : Nat.Prime 10240518366581 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512025918329])
    ⟨p2,p2,p5,p512025918329,True.intro⟩ (by decide +kernel)

theorem p10240518368147 : Nat.Prime 10240518368147 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,465478107643])
    ⟨p2,p11,p465478107643,True.intro⟩ (by decide +kernel)

theorem p10240518368723 : Nat.Prime 10240518368723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,210407,24335023])
    ⟨p2,p210407,p24335023,True.intro⟩ (by decide +kernel)

theorem p10240518369979 : Nat.Prime 10240518369979 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,13,47,11839,78649])
    ⟨p2,p3,p3,p13,p47,p11839,p78649,True.intro⟩ (by decide +kernel)

theorem p10240518370361 : Nat.Prime 10240518370361 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,181,1414436239])
    ⟨p2,p2,p2,p5,p181,p1414436239,True.intro⟩ (by decide +kernel)

theorem p10240518370421 : Nat.Prime 10240518370421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,449,577,152029])
    ⟨p2,p2,p5,p13,p449,p577,p152029,True.intro⟩ (by decide +kernel)

theorem p10240518370529 : Nat.Prime 10240518370529 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,229,1697,823483])
    ⟨p2,p2,p2,p2,p2,p229,p1697,p823483,True.intro⟩ (by decide +kernel)

theorem p10240518370699 : Nat.Prime 10240518370699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,7,11,83,29672857])
    ⟨p2,p3,p3,p3,p7,p11,p83,p29672857,True.intro⟩ (by decide +kernel)

theorem p10240518370723 : Nat.Prime 10240518370723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,181,9429574927])
    ⟨p2,p3,p181,p9429574927,True.intro⟩ (by decide +kernel)

theorem p10240518370867 : Nat.Prime 10240518370867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,31,1123603069])
    ⟨p2,p3,p7,p7,p31,p1123603069,True.intro⟩ (by decide +kernel)

theorem p10240518371123 : Nat.Prime 10240518371123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,389743,1010579])
    ⟨p2,p13,p389743,p1010579,True.intro⟩ (by decide +kernel)

theorem p10240518371137 : Nat.Prime 10240518371137 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,53336033183])
    ⟨p2,p2,p2,p2,p2,p2,p3,p53336033183,True.intro⟩ (by decide +kernel)

theorem p10240518371581 : Nat.Prime 10240518371581 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,5,7,56527,143779])
    ⟨p2,p2,p3,p3,p5,p7,p56527,p143779,True.intro⟩ (by decide +kernel)

theorem p10240518373013 : Nat.Prime 10240518373013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1420201,1802653])
    ⟨p2,p2,p1420201,p1802653,True.intro⟩ (by decide +kernel)

theorem p10240518373027 : Nat.Prime 10240518373027 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,23,23,3226376299])
    ⟨p2,p3,p23,p23,p3226376299,True.intro⟩ (by decide +kernel)

theorem p10240518373993 : Nat.Prime 10240518373993 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,3,3,23,2061295969])
    ⟨p2,p2,p2,p3,p3,p3,p23,p2061295969,True.intro⟩ (by decide +kernel)

theorem p10240518374189 : Nat.Prime 10240518374189 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,233,10987680659])
    ⟨p2,p2,p233,p10987680659,True.intro⟩ (by decide +kernel)

theorem p10240518377849 : Nat.Prime 10240518377849 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,11,10579047911])
    ⟨p2,p2,p2,p11,p11,p10579047911,True.intro⟩ (by decide +kernel)

theorem p10240518377891 : Nat.Prime 10240518377891 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,37,79,350342743])
    ⟨p2,p5,p37,p79,p350342743,True.intro⟩ (by decide +kernel)

theorem p10240518377909 : Nat.Prime 10240518377909 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,146449,192103])
    ⟨p2,p2,p7,p13,p146449,p192103,True.intro⟩ (by decide +kernel)

theorem p10240518377993 : Nat.Prime 10240518377993 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,182866399607])
    ⟨p2,p2,p2,p7,p182866399607,True.intro⟩ (by decide +kernel)

theorem p10240518378019 : Nat.Prime 10240518378019 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,59,25667,1127051])
    ⟨p2,p3,p59,p25667,p1127051,True.intro⟩ (by decide +kernel)

theorem p10240518378553 : Nat.Prime 10240518378553 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,3,7,11,5541406049])
    ⟨p2,p2,p2,p3,p7,p11,p5541406049,True.intro⟩ (by decide +kernel)

theorem p10240518378721 : Nat.Prime 10240518378721 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,2,3,5,7,47,1993,32537])
    ⟨p2,p2,p2,p2,p2,p3,p5,p7,p47,p1993,p32537,True.intro⟩ (by decide +kernel)

theorem p10240518379307 : Nat.Prime 10240518379307 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,137,37374154669])
    ⟨p2,p137,p37374154669,True.intro⟩ (by decide +kernel)

theorem p10240518379661 : Nat.Prime 10240518379661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,47,10313,1056353])
    ⟨p2,p2,p5,p47,p10313,p1056353,True.intro⟩ (by decide +kernel)

theorem p10240518379771 : Nat.Prime 10240518379771 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,3,5,7,41,132152773])
    ⟨p2,p3,p3,p3,p5,p7,p41,p132152773,True.intro⟩ (by decide +kernel)

theorem p10240518380219 : Nat.Prime 10240518380219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,151,277,1831,9551])
    ⟨p2,p7,p151,p277,p1831,p9551,True.intro⟩ (by decide +kernel)

theorem p10240518380993 : Nat.Prime 10240518380993 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,17,9412241159])
    ⟨p2,p2,p2,p2,p2,p2,p17,p9412241159,True.intro⟩ (by decide +kernel)

theorem p10240518383237 : Nat.Prime 10240518383237 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,17,139,1083423443])
    ⟨p2,p2,p17,p139,p1083423443,True.intro⟩ (by decide +kernel)

theorem p10240518384347 : Nat.Prime 10240518384347 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,349,14671229777])
    ⟨p2,p349,p14671229777,True.intro⟩ (by decide +kernel)

theorem p10240518384703 : Nat.Prime 10240518384703 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,491,1158691829])
    ⟨p2,p3,p3,p491,p1158691829,True.intro⟩ (by decide +kernel)

theorem p10240518384841 : Nat.Prime 10240518384841 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,181,523,901489])
    ⟨p2,p2,p2,p3,p5,p181,p523,p901489,True.intro⟩ (by decide +kernel)

theorem p10240518385439 : Nat.Prime 10240518385439 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,11,37,12580489417])
    ⟨p2,p11,p37,p12580489417,True.intro⟩ (by decide +kernel)

theorem p10240518385651 : Nat.Prime 10240518385651 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,7,17,573698509])
    ⟨p2,p3,p5,p5,p7,p17,p573698509,True.intro⟩ (by decide +kernel)

theorem p10240518385813 : Nat.Prime 10240518385813 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,11,13,13,211,2175599])
    ⟨p2,p2,p3,p11,p13,p13,p211,p2175599,True.intro⟩ (by decide +kernel)

theorem p10240518385829 : Nat.Prime 10240518385829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,383,6684411479])
    ⟨p2,p2,p383,p6684411479,True.intro⟩ (by decide +kernel)

theorem p10240518385991 : Nat.Prime 10240518385991 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,17,61,13841,71347])
    ⟨p2,p5,p17,p61,p13841,p71347,True.intro⟩ (by decide +kernel)

theorem p10240518386117 : Nat.Prime 10240518386117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,18637,137368117])
    ⟨p2,p2,p18637,p137368117,True.intro⟩ (by decide +kernel)

theorem p10240518386269 : Nat.Prime 10240518386269 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,67,4245654389])
    ⟨p2,p2,p3,p3,p67,p4245654389,True.intro⟩ (by decide +kernel)

theorem p10240518386443 : Nat.Prime 10240518386443 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,89829108653])
    ⟨p2,p3,p19,p89829108653,True.intro⟩ (by decide +kernel)

theorem p10240518386591 : Nat.Prime 10240518386591 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,569,1583,1136917])
    ⟨p2,p5,p569,p1583,p1136917,True.intro⟩ (by decide +kernel)

theorem p10240518386897 : Nat.Prime 10240518386897 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,79,3121,370837])
    ⟨p2,p2,p2,p2,p7,p79,p3121,p370837,True.intro⟩ (by decide +kernel)

theorem p10240518386939 : Nat.Prime 10240518386939 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,7,67,1559628143])
    ⟨p2,p7,p7,p67,p1559628143,True.intro⟩ (by decide +kernel)

theorem p10240518387269 : Nat.Prime 10240518387269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,196933045909])
    ⟨p2,p2,p13,p196933045909,True.intro⟩ (by decide +kernel)

theorem p10240518387413 : Nat.Prime 10240518387413 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,18773,136372961])
    ⟨p2,p2,p18773,p136372961,True.intro⟩ (by decide +kernel)

theorem p10240518387431 : Nat.Prime 10240518387431 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,19,53897465197])
    ⟨p2,p5,p19,p53897465197,True.intro⟩ (by decide +kernel)

theorem p10240518387839 : Nat.Prime 10240518387839 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,23,23,47,47,73,193,311])
    ⟨p2,p23,p23,p47,p47,p73,p193,p311,True.intro⟩ (by decide +kernel)

theorem p10240518388033 : Nat.Prime 10240518388033 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,3,3,7949,745531])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7949,p745531,True.intro⟩ (by decide +kernel)

theorem p10240518388313 : Nat.Prime 10240518388313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280064798539])
    ⟨p2,p2,p2,p1280064798539,True.intro⟩ (by decide +kernel)

theorem p10240518388363 : Nat.Prime 10240518388363 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,439,22567,172279])
    ⟨p2,p3,p439,p22567,p172279,True.intro⟩ (by decide +kernel)

theorem p10240518388847 : Nat.Prime 10240518388847 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,31,9715861849])
    ⟨p2,p17,p31,p9715861849,True.intro⟩ (by decide +kernel)

theorem p10240518389261 : Nat.Prime 10240518389261 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,5,179,3541,807817])
    ⟨p2,p2,p5,p179,p3541,p807817,True.intro⟩ (by decide +kernel)

theorem p10240518389279 : Nat.Prime 10240518389279 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,151,449,75521161])
    ⟨p2,p151,p449,p75521161,True.intro⟩ (by decide +kernel)

theorem p10240518389291 : Nat.Prime 10240518389291 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,7,83,4357,57791])
    ⟨p2,p5,p7,p7,p83,p4357,p57791,True.intro⟩ (by decide +kernel)

theorem p10240518389599 : Nat.Prime 10240518389599 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,3,3,3,3,3,7,3010146499])
    ⟨p2,p3,p3,p3,p3,p3,p7,p3010146499,True.intro⟩ (by decide +kernel)

theorem p10240518389659 : Nat.Prime 10240518389659 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,383,4456274321])
    ⟨p2,p3,p383,p4456274321,True.intro⟩ (by decide +kernel)

theorem p10240518389677 : Nat.Prime 10240518389677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853376532473])
    ⟨p2,p2,p3,p853376532473,True.intro⟩ (by decide +kernel)

theorem p10240518390049 : Nat.Prime 10240518390049 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,3,251,2357,60103])
    ⟨p2,p2,p2,p2,p2,p3,p3,p251,p2357,p60103,True.intro⟩ (by decide +kernel)

theorem p10240518390439 : Nat.Prime 10240518390439 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,7,243821866439])
    ⟨p2,p3,p7,p243821866439,True.intro⟩ (by decide +kernel)

theorem p10240518390463 : Nat.Prime 10240518390463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,3,1439,10627,12401])
    ⟨p2,p3,p3,p3,p1439,p10627,p12401,True.intro⟩ (by decide +kernel)

theorem p10240518390719 : Nat.Prime 10240518390719 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,11,5171,12859577])
    ⟨p2,p7,p11,p5171,p12859577,True.intro⟩ (by decide +kernel)

theorem p10240518390887 : Nat.Prime 10240518390887 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,17,43027388197])
    ⟨p2,p7,p17,p43027388197,True.intro⟩ (by decide +kernel)

theorem p10240518391429 : Nat.Prime 10240518391429 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,13,222979,294397])
    ⟨p2,p2,p3,p13,p222979,p294397,True.intro⟩ (by decide +kernel)

theorem p10240518391871 : Nat.Prime 10240518391871 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,5,13,8863,8887873])
    ⟨p2,p5,p13,p8863,p8887873,True.intro⟩ (by decide +kernel)

theorem p10240518391879 : Nat.Prime 10240518391879 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,773,2207959981])
    ⟨p2,p3,p773,p2207959981,True.intro⟩ (by decide +kernel)

theorem p10240518392099 : Nat.Prime 10240518392099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,62591,2210947])
    ⟨p2,p37,p62591,p2210947,True.intro⟩ (by decide +kernel)

theorem p10240518392227 : Nat.Prime 10240518392227 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,6529,7841,11113])
    ⟨p2,p3,p3,p6529,p7841,p11113,True.intro⟩ (by decide +kernel)

theorem p10240518392581 : Nat.Prime 10240518392581 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,7,199,1657,73943])
    ⟨p2,p2,p3,p5,p7,p199,p1657,p73943,True.intro⟩ (by decide +kernel)

theorem p10240518392743 : Nat.Prime 10240518392743 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,79,1964042653])
    ⟨p2,p3,p11,p79,p1964042653,True.intro⟩ (by decide +kernel)

theorem p10240518392837 : Nat.Prime 10240518392837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,26821,95452429])
    ⟨p2,p2,p26821,p95452429,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
