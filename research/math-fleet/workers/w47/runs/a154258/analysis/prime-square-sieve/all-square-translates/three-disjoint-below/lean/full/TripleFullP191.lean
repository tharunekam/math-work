import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP004
import TripleFullP001
import TripleFullP101
import TripleFullP129
import TripleFullP100
import TripleFullP027
import TripleFullP018
import TripleFullP106
import TripleFullP131
import TripleFullP075
import TripleFullP078
import TripleFullP142
import TripleFullP007
import TripleFullP019
import TripleFullP092
import TripleFullP119
import TripleFullP136
import TripleFullP069
import TripleFullP140
import TripleFullP130
import TripleFullP011
import TripleFullP012
import TripleFullP055
import TripleFullP047
import TripleFullP061
import TripleFullP029
import TripleFullP060
import TripleFullP132
import TripleFullP070
import TripleFullP096
import TripleFullP008
import TripleFullP003
import TripleFullP083
import TripleFullP105
import TripleFullP103
import TripleFullP036
import TripleFullP118
import TripleFullP076
import TripleFullP043
import TripleFullP133
import TripleFullP120
import TripleFullP006
import TripleFullP115
import TripleFullP123
import TripleFullP113
import TripleFullP016
import TripleFullP039
import TripleFullP068
import TripleFullP022
import TripleFullP084
import TripleFullP009
import TripleFullP134
import TripleFullP139
import TripleFullP074
import TripleFullP117
import TripleFullP108
import TripleFullP005
import TripleFullP116
import TripleFullP128
import TripleFullP025
import TripleFullP010
import TripleFullP114
import TripleFullP056
import TripleFullP126
import TripleFullP013
import TripleFullP081
import TripleFullP125
import TripleFullP093
import TripleFullP032
import TripleFullP097
import TripleFullP098
import TripleFullP077
import TripleFullP110
import TripleFullP048
import TripleFullP035
import TripleFullP062
import TripleFullP091
import TripleFullP107
import TripleFullP122
import TripleFullP064
import TripleFullP080
import TripleFullP085
import TripleFullP127

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240326363061 : Nat.Prime 10240326363061 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,3,3,5,37,37,1447,3191])
    ⟨p2,p2,p3,p3,p3,p3,p5,p37,p37,p1447,p3191,True.intro⟩ (by decide +kernel)

theorem p10240326365993 : Nat.Prime 10240326365993 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,1151,65418347])
    ⟨p2,p2,p2,p17,p1151,p65418347,True.intro⟩ (by decide +kernel)

theorem p10240326366031 : Nat.Prime 10240326366031 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,3,3,5,37927134689])
    ⟨p2,p3,p3,p3,p5,p37927134689,True.intro⟩ (by decide +kernel)

theorem p10240326366079 : Nat.Prime 10240326366079 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,71,373,64445911])
    ⟨p2,p3,p71,p373,p64445911,True.intro⟩ (by decide +kernel)

theorem p10240326366401 : Nat.Prime 10240326366401 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,2,5,5,13,17,19,43,35447])
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p13,p17,p19,p43,p35447,True.intro⟩ (by decide +kernel)

theorem p10240326366467 : Nat.Prime 10240326366467 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,7,83,457,1103,17483])
    ⟨p2,p7,p83,p457,p1103,p17483,True.intro⟩ (by decide +kernel)

theorem p10240326367339 : Nat.Prime 10240326367339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,29,349,168631663])
    ⟨p2,p3,p29,p349,p168631663,True.intro⟩ (by decide +kernel)

theorem p10240326367619 : Nat.Prime 10240326367619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,67,76420346027])
    ⟨p2,p67,p76420346027,True.intro⟩ (by decide +kernel)

theorem p10240326369047 : Nat.Prime 10240326369047 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,1852469,2763967])
    ⟨p2,p1852469,p2763967,True.intro⟩ (by decide +kernel)

theorem p10240326369059 : Nat.Prime 10240326369059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120163184529])
    ⟨p2,p5120163184529,True.intro⟩ (by decide +kernel)

theorem p10240326369061 : Nat.Prime 10240326369061 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,19,71,109,211,5501])
    ⟨p2,p2,p3,p5,p19,p71,p109,p211,p5501,True.intro⟩ (by decide +kernel)

theorem p10240326369391 : Nat.Prime 10240326369391 :=
  prime_packet (g:=21) (width:=45) (qs:=[2,3,5,13,31,41,1061,19471])
    ⟨p2,p3,p5,p13,p31,p41,p1061,p19471,True.intro⟩ (by decide +kernel)

theorem p10240326370033 : Nat.Prime 10240326370033 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,11,1171,16562389])
    ⟨p2,p2,p2,p2,p3,p11,p1171,p16562389,True.intro⟩ (by decide +kernel)

theorem p10240326372907 : Nat.Prime 10240326372907 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,29,2802497639])
    ⟨p2,p3,p3,p7,p29,p2802497639,True.intro⟩ (by decide +kernel)

theorem p10240326373229 : Nat.Prime 10240326373229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365725941901])
    ⟨p2,p2,p7,p365725941901,True.intro⟩ (by decide +kernel)

theorem p10240326373507 : Nat.Prime 10240326373507 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,17,19,5449,969713])
    ⟨p2,p3,p17,p19,p5449,p969713,True.intro⟩ (by decide +kernel)

theorem p10240326373517 : Nat.Prime 10240326373517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081593379])
    ⟨p2,p2,p2560081593379,True.intro⟩ (by decide +kernel)

theorem p10240326373831 : Nat.Prime 10240326373831 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7,48763458923])
    ⟨p2,p3,p5,p7,p48763458923,True.intro⟩ (by decide +kernel)

theorem p10240326374167 : Nat.Prime 10240326374167 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,7,487,2707,8807])
    ⟨p2,p3,p3,p7,p7,p487,p2707,p8807,True.intro⟩ (by decide +kernel)

theorem p10240326374389 : Nat.Prime 10240326374389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,77578230109])
    ⟨p2,p2,p3,p11,p77578230109,True.intro⟩ (by decide +kernel)

theorem p10240326374609 : Nat.Prime 10240326374609 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11,19,10429,293633])
    ⟨p2,p2,p2,p2,p11,p19,p10429,p293633,True.intro⟩ (by decide +kernel)

theorem p10240326374923 : Nat.Prime 10240326374923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,160687,505781])
    ⟨p2,p3,p3,p7,p160687,p505781,True.intro⟩ (by decide +kernel)

theorem p10240326375101 : Nat.Prime 10240326375101 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,41903,2443817])
    ⟨p2,p2,p5,p5,p41903,p2443817,True.intro⟩ (by decide +kernel)

theorem p10240326375541 : Nat.Prime 10240326375541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,41,9293,447943])
    ⟨p2,p2,p3,p5,p41,p9293,p447943,True.intro⟩ (by decide +kernel)

theorem p10240326375701 : Nat.Prime 10240326375701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102403263757])
    ⟨p2,p2,p5,p5,p102403263757,True.intro⟩ (by decide +kernel)

theorem p10240326376801 : Nat.Prime 10240326376801 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,5,5,13,13,23,1097711])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p13,p13,p23,p1097711,True.intro⟩ (by decide +kernel)

theorem p10240326376913 : Nat.Prime 10240326376913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,19853,32237969])
    ⟨p2,p2,p2,p2,p19853,p32237969,True.intro⟩ (by decide +kernel)

theorem p10240326376967 : Nat.Prime 10240326376967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,29,1327,2803,6781])
    ⟨p2,p7,p29,p1327,p2803,p6781,True.intro⟩ (by decide +kernel)

theorem p10240326377117 : Nat.Prime 10240326377117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,19,2269,5398499])
    ⟨p2,p2,p11,p19,p2269,p5398499,True.intro⟩ (by decide +kernel)

theorem p10240326377321 : Nat.Prime 10240326377321 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,13,103,127,239,6299])
    ⟨p2,p2,p2,p5,p13,p103,p127,p239,p6299,True.intro⟩ (by decide +kernel)

theorem p10240326377389 : Nat.Prime 10240326377389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,31,61,150424913])
    ⟨p2,p2,p3,p3,p31,p61,p150424913,True.intro⟩ (by decide +kernel)

theorem p10240326377803 : Nat.Prime 10240326377803 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,3,3,3,3,67,104829007])
    ⟨p2,p3,p3,p3,p3,p3,p3,p67,p104829007,True.intro⟩ (by decide +kernel)

theorem p10240326377947 : Nat.Prime 10240326377947 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,31,131,283,70717])
    ⟨p2,p3,p3,p7,p31,p131,p283,p70717,True.intro⟩ (by decide +kernel)

theorem p10240326379939 : Nat.Prime 10240326379939 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,761,2242734643])
    ⟨p2,p3,p761,p2242734643,True.intro⟩ (by decide +kernel)

theorem p10240326380371 : Nat.Prime 10240326380371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,53,3229,1994567])
    ⟨p2,p3,p5,p53,p3229,p1994567,True.intro⟩ (by decide +kernel)

theorem p10240326380887 : Nat.Prime 10240326380887 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,118369,2059807])
    ⟨p2,p3,p7,p118369,p2059807,True.intro⟩ (by decide +kernel)

theorem p10240326381319 : Nat.Prime 10240326381319 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,155156460323])
    ⟨p2,p3,p11,p155156460323,True.intro⟩ (by decide +kernel)

theorem p10240326381437 : Nat.Prime 10240326381437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081595359])
    ⟨p2,p2,p2560081595359,True.intro⟩ (by decide +kernel)

theorem p10240326381667 : Nat.Prime 10240326381667 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,31,3238559893])
    ⟨p2,p3,p17,p31,p3238559893,True.intro⟩ (by decide +kernel)

theorem p10240326381863 : Nat.Prime 10240326381863 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,4813,1063819487])
    ⟨p2,p4813,p1063819487,True.intro⟩ (by decide +kernel)

theorem p10240326381869 : Nat.Prime 10240326381869 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,1231,189061487])
    ⟨p2,p2,p11,p1231,p189061487,True.intro⟩ (by decide +kernel)

theorem p10240326381877 : Nat.Prime 10240326381877 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,131,6514202533])
    ⟨p2,p2,p3,p131,p6514202533,True.intro⟩ (by decide +kernel)

theorem p10240326381937 : Nat.Prime 10240326381937 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,7,41,743345411])
    ⟨p2,p2,p2,p2,p3,p7,p41,p743345411,True.intro⟩ (by decide +kernel)

theorem p10240326382123 : Nat.Prime 10240326382123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,47,257,1061,14797])
    ⟨p2,p3,p3,p3,p47,p257,p1061,p14797,True.intro⟩ (by decide +kernel)

theorem p10240326382217 : Nat.Prime 10240326382217 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,47,73,601,88681])
    ⟨p2,p2,p2,p7,p47,p73,p601,p88681,True.intro⟩ (by decide +kernel)

theorem p10240326382241 : Nat.Prime 10240326382241 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,70793,904073])
    ⟨p2,p2,p2,p2,p2,p5,p70793,p904073,True.intro⟩ (by decide +kernel)

theorem p10240326382243 : Nat.Prime 10240326382243 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,11,25469,6091973])
    ⟨p2,p3,p11,p25469,p6091973,True.intro⟩ (by decide +kernel)

theorem p10240326382309 : Nat.Prime 10240326382309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,11,7052566379])
    ⟨p2,p2,p3,p11,p11,p7052566379,True.intro⟩ (by decide +kernel)

theorem p10240326382877 : Nat.Prime 10240326382877 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2423,1056575153])
    ⟨p2,p2,p2423,p1056575153,True.intro⟩ (by decide +kernel)

theorem p10240326382933 : Nat.Prime 10240326382933 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,3,59,439,487,7517])
    ⟨p2,p2,p3,p3,p3,p59,p439,p487,p7517,True.intro⟩ (by decide +kernel)

theorem p10240326383039 : Nat.Prime 10240326383039 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5120163191519])
    ⟨p2,p5120163191519,True.intro⟩ (by decide +kernel)

theorem p10240326383107 : Nat.Prime 10240326383107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,2687,635177173])
    ⟨p2,p3,p2687,p635177173,True.intro⟩ (by decide +kernel)

theorem p10240326383249 : Nat.Prime 10240326383249 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,13,41,617,1946173])
    ⟨p2,p2,p2,p2,p13,p41,p617,p1946173,True.intro⟩ (by decide +kernel)

theorem p10240326383377 : Nat.Prime 10240326383377 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,213340132987])
    ⟨p2,p2,p2,p2,p3,p213340132987,True.intro⟩ (by decide +kernel)

theorem p10240326383759 : Nat.Prime 10240326383759 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,59,86782426981])
    ⟨p2,p59,p86782426981,True.intro⟩ (by decide +kernel)

theorem p10240326384007 : Nat.Prime 10240326384007 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706721064001])
    ⟨p2,p3,p1706721064001,True.intro⟩ (by decide +kernel)

theorem p10240326384619 : Nat.Prime 10240326384619 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,11,113,797,1722793])
    ⟨p2,p3,p11,p113,p797,p1722793,True.intro⟩ (by decide +kernel)

theorem p10240326384733 : Nat.Prime 10240326384733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,2087,136297801])
    ⟨p2,p2,p3,p3,p2087,p136297801,True.intro⟩ (by decide +kernel)

theorem p10240326384749 : Nat.Prime 10240326384749 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1733,1477254239])
    ⟨p2,p2,p1733,p1477254239,True.intro⟩ (by decide +kernel)

theorem p10240326384803 : Nat.Prime 10240326384803 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17299,295980299])
    ⟨p2,p17299,p295980299,True.intro⟩ (by decide +kernel)

theorem p10240326384907 : Nat.Prime 10240326384907 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,89827424429])
    ⟨p2,p3,p19,p89827424429,True.intro⟩ (by decide +kernel)

theorem p10240326384923 : Nat.Prime 10240326384923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,4003,1279081487])
    ⟨p2,p4003,p1279081487,True.intro⟩ (by decide +kernel)

theorem p10240326384979 : Nat.Prime 10240326384979 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,1706721064163])
    ⟨p2,p3,p1706721064163,True.intro⟩ (by decide +kernel)

theorem p10240326385033 : Nat.Prime 10240326385033 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,17,25098839179])
    ⟨p2,p2,p2,p3,p17,p25098839179,True.intro⟩ (by decide +kernel)

theorem p10240326385259 : Nat.Prime 10240326385259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,30509,167824681])
    ⟨p2,p30509,p167824681,True.intro⟩ (by decide +kernel)

theorem p10240326385283 : Nat.Prime 10240326385283 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,73,97,131,421,1873])
    ⟨p2,p7,p73,p97,p131,p421,p1873,True.intro⟩ (by decide +kernel)

theorem p10240326385901 : Nat.Prime 10240326385901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,13,8599,916057])
    ⟨p2,p2,p5,p5,p13,p8599,p916057,True.intro⟩ (by decide +kernel)

theorem p10240326386107 : Nat.Prime 10240326386107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1811,942419141])
    ⟨p2,p3,p1811,p942419141,True.intro⟩ (by decide +kernel)

theorem p10240326386419 : Nat.Prime 10240326386419 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706721064403])
    ⟨p2,p3,p1706721064403,True.intro⟩ (by decide +kernel)

theorem p10240326387647 : Nat.Prime 10240326387647 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,907,17191,328379])
    ⟨p2,p907,p17191,p328379,True.intro⟩ (by decide +kernel)

theorem p10240326387911 : Nat.Prime 10240326387911 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,73,14027844367])
    ⟨p2,p5,p73,p14027844367,True.intro⟩ (by decide +kernel)

theorem p10240326387913 : Nat.Prime 10240326387913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,6863,62171101])
    ⟨p2,p2,p2,p3,p6863,p62171101,True.intro⟩ (by decide +kernel)

theorem p10240326388657 : Nat.Prime 10240326388657 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,3,3,3,7,13,67,71,18253])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p7,p13,p67,p71,p18253,True.intro⟩ (by decide +kernel)

theorem p10240326388927 : Nat.Prime 10240326388927 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,189635673869])
    ⟨p2,p3,p3,p3,p189635673869,True.intro⟩ (by decide +kernel)

theorem p10240326389417 : Nat.Prime 10240326389417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,31,10831,3812357])
    ⟨p2,p2,p2,p31,p10831,p3812357,True.intro⟩ (by decide +kernel)

theorem p10240326389621 : Nat.Prime 10240326389621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,43,11907356267])
    ⟨p2,p2,p5,p43,p11907356267,True.intro⟩ (by decide +kernel)

theorem p10240326390521 : Nat.Prime 10240326390521 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,97,137,19264667])
    ⟨p2,p2,p2,p5,p97,p137,p19264667,True.intro⟩ (by decide +kernel)

theorem p10240326391579 : Nat.Prime 10240326391579 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,49843,34241941])
    ⟨p2,p3,p49843,p34241941,True.intro⟩ (by decide +kernel)

theorem p10240326392357 : Nat.Prime 10240326392357 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,131,433,45133043])
    ⟨p2,p2,p131,p433,p45133043,True.intro⟩ (by decide +kernel)

theorem p10240326392383 : Nat.Prime 10240326392383 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,3,3,3067,2290037])
    ⟨p2,p3,p3,p3,p3,p3,p3,p3067,p2290037,True.intro⟩ (by decide +kernel)

theorem p10240326392537 : Nat.Prime 10240326392537 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,3203,399638089])
    ⟨p2,p2,p2,p3203,p399638089,True.intro⟩ (by decide +kernel)

theorem p10240326392809 : Nat.Prime 10240326392809 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,23,37,2953,169789])
    ⟨p2,p2,p2,p3,p23,p37,p2953,p169789,True.intro⟩ (by decide +kernel)

theorem p10240326392839 : Nat.Prime 10240326392839 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,47,65951,550609])
    ⟨p2,p3,p47,p65951,p550609,True.intro⟩ (by decide +kernel)

theorem p10240326393001 : Nat.Prime 10240326393001 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,5,5,5,11,19,16332259])
    ⟨p2,p2,p2,p3,p5,p5,p5,p11,p19,p16332259,True.intro⟩ (by decide +kernel)

theorem p10240326393163 : Nat.Prime 10240326393163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706721065527])
    ⟨p2,p3,p1706721065527,True.intro⟩ (by decide +kernel)

theorem p10240326393197 : Nat.Prime 10240326393197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,53,79,409,593,2521])
    ⟨p2,p2,p53,p79,p409,p593,p2521,True.intro⟩ (by decide +kernel)

theorem p10240326393251 : Nat.Prime 10240326393251 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,5,197,207925409])
    ⟨p2,p5,p5,p5,p197,p207925409,True.intro⟩ (by decide +kernel)

theorem p10240326393469 : Nat.Prime 10240326393469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,439,1943873651])
    ⟨p2,p2,p3,p439,p1943873651,True.intro⟩ (by decide +kernel)

theorem p10240326393529 : Nat.Prime 10240326393529 :=
  prime_packet (g:=26) (width:=45) (qs:=[2,2,2,3,7,11,5541302161])
    ⟨p2,p2,p2,p3,p7,p11,p5541302161,True.intro⟩ (by decide +kernel)

theorem p10240326393967 : Nat.Prime 10240326393967 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,47,19141,632381])
    ⟨p2,p3,p3,p47,p19141,p632381,True.intro⟩ (by decide +kernel)

theorem p10240326394231 : Nat.Prime 10240326394231 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,341344213141])
    ⟨p2,p3,p5,p341344213141,True.intro⟩ (by decide +kernel)

theorem p10240326394247 : Nat.Prime 10240326394247 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,13,17,7129,3249847])
    ⟨p2,p13,p17,p7129,p3249847,True.intro⟩ (by decide +kernel)

theorem p10240326394541 : Nat.Prime 10240326394541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,29,227,7070779])
    ⟨p2,p2,p5,p11,p29,p227,p7070779,True.intro⟩ (by decide +kernel)

theorem p10240326394663 : Nat.Prime 10240326394663 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,13,18755176547])
    ⟨p2,p3,p7,p13,p18755176547,True.intro⟩ (by decide +kernel)

theorem p10240326394681 : Nat.Prime 10240326394681 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,5,53,3019,533327])
    ⟨p2,p2,p2,p3,p5,p53,p3019,p533327,True.intro⟩ (by decide +kernel)

theorem p10240326394709 : Nat.Prime 10240326394709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560081598677])
    ⟨p2,p2,p2560081598677,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
