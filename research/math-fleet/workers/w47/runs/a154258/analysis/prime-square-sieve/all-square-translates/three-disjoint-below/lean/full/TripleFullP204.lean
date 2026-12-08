import AllSquareTriples
import TripleFullP000
import TripleFullP013
import TripleFullP097
import TripleFullP137
import TripleFullP031
import TripleFullP070
import TripleFullP107
import TripleFullP012
import TripleFullP114
import TripleFullP005
import TripleFullP001
import TripleFullP050
import TripleFullP008
import TripleFullP049
import TripleFullP018
import TripleFullP081
import TripleFullP007
import TripleFullP044
import TripleFullP108
import TripleFullP092
import TripleFullP067
import TripleFullP088
import TripleFullP117
import TripleFullP136
import TripleFullP003
import TripleFullP002
import TripleFullP024
import TripleFullP056
import TripleFullP057
import TripleFullP029
import TripleFullP125
import TripleFullP004
import TripleFullP141
import TripleFullP132
import TripleFullP127
import TripleFullP037
import TripleFullP105
import TripleFullP009
import TripleFullP023
import TripleFullP142
import TripleFullP041
import TripleFullP016
import TripleFullP096
import TripleFullP131
import TripleFullP090
import TripleFullP094
import TripleFullP006
import TripleFullP073
import TripleFullP072
import TripleFullP121
import TripleFullP060
import TripleFullP135
import TripleFullP027
import TripleFullP074
import TripleFullP134
import TripleFullP122
import TripleFullP098
import TripleFullP102
import TripleFullP080
import TripleFullP014
import TripleFullP086
import TripleFullP110
import TripleFullP085
import TripleFullP053
import TripleFullP133
import TripleFullP033
import TripleFullP103
import TripleFullP118
import TripleFullP034
import TripleFullP091
import TripleFullP022
import TripleFullP068
import TripleFullP111
import TripleFullP126
import TripleFullP020
import TripleFullP021
import TripleFullP101
import TripleFullP040
import TripleFullP138
import TripleFullP015
import TripleFullP115
import TripleFullP082
import TripleFullP083
import TripleFullP084
import TripleFullP104

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240495080889 : Nat.Prime 10240495080889 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,11743,36335459])
    ⟨p2,p2,p2,p3,p11743,p36335459,True.intro⟩ (by decide +kernel)

theorem p10240495297937 : Nat.Prime 10240495297937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640030956121])
    ⟨p2,p2,p2,p2,p640030956121,True.intro⟩ (by decide +kernel)

theorem p10240495587533 : Nat.Prime 10240495587533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,47797,1093111])
    ⟨p2,p2,p7,p7,p47797,p1093111,True.intro⟩ (by decide +kernel)

theorem p10240495900009 : Nat.Prime 10240495900009 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,11,199,194923403])
    ⟨p2,p2,p2,p3,p11,p199,p194923403,True.intro⟩ (by decide +kernel)

theorem p10240496034217 : Nat.Prime 10240496034217 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,7,29,73,419,9817])
    ⟨p2,p2,p2,p3,p7,p7,p29,p73,p419,p9817,True.intro⟩ (by decide +kernel)

theorem p10240496375789 : Nat.Prime 10240496375789 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,7,467,783152063])
    ⟨p2,p2,p7,p467,p783152063,True.intro⟩ (by decide +kernel)

theorem p10240496425961 : Nat.Prime 10240496425961 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,47,47,167,179,3877])
    ⟨p2,p2,p2,p5,p47,p47,p167,p179,p3877,True.intro⟩ (by decide +kernel)

theorem p10240496657401 : Nat.Prime 10240496657401 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,5,5,83,1021,201403])
    ⟨p2,p2,p2,p3,p5,p5,p83,p1021,p201403,True.intro⟩ (by decide +kernel)

theorem p10240496791253 : Nat.Prime 10240496791253 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,23,6599,185359])
    ⟨p2,p2,p7,p13,p23,p6599,p185359,True.intro⟩ (by decide +kernel)

theorem p10240496798141 : Nat.Prime 10240496798141 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,18307,3995543])
    ⟨p2,p2,p5,p7,p18307,p3995543,True.intro⟩ (by decide +kernel)

theorem p10240496803333 : Nat.Prime 10240496803333 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,431,5209,126703])
    ⟨p2,p2,p3,p3,p431,p5209,p126703,True.intro⟩ (by decide +kernel)

theorem p10240497313381 : Nat.Prime 10240497313381 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,5,191,297862051])
    ⟨p2,p2,p3,p3,p5,p191,p297862051,True.intro⟩ (by decide +kernel)

theorem p10240497401231 : Nat.Prime 10240497401231 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,223,257,17868293])
    ⟨p2,p5,p223,p257,p17868293,True.intro⟩ (by decide +kernel)

theorem p10240497610457 : Nat.Prime 10240497610457 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,37,89,449,865751])
    ⟨p2,p2,p2,p37,p89,p449,p865751,True.intro⟩ (by decide +kernel)

theorem p10240497772607 : Nat.Prime 10240497772607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,31,991,9804079])
    ⟨p2,p17,p31,p991,p9804079,True.intro⟩ (by decide +kernel)

theorem p10240498375391 : Nat.Prime 10240498375391 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,599,1709599061])
    ⟨p2,p5,p599,p1709599061,True.intro⟩ (by decide +kernel)

theorem p10240498421759 : Nat.Prime 10240498421759 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,11,465477200989])
    ⟨p2,p11,p465477200989,True.intro⟩ (by decide +kernel)

theorem p10240498923173 : Nat.Prime 10240498923173 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,211,331,2069,2531])
    ⟨p2,p2,p7,p211,p331,p2069,p2531,True.intro⟩ (by decide +kernel)

theorem p10240498977487 : Nat.Prime 10240498977487 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,1361,2377,27767])
    ⟨p2,p3,p19,p1361,p2377,p27767,True.intro⟩ (by decide +kernel)

theorem p10240499207431 : Nat.Prime 10240499207431 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,5,319829,355763])
    ⟨p2,p3,p3,p5,p319829,p355763,True.intro⟩ (by decide +kernel)

theorem p10240499600267 : Nat.Prime 10240499600267 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,73,42257,127681])
    ⟨p2,p13,p73,p42257,p127681,True.intro⟩ (by decide +kernel)

theorem p10240499951639 : Nat.Prime 10240499951639 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,11,43,10825052803])
    ⟨p2,p11,p43,p10825052803,True.intro⟩ (by decide +kernel)

theorem p10240499952047 : Nat.Prime 10240499952047 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,13,89,199,1171,2713])
    ⟨p2,p7,p13,p89,p199,p1171,p2713,True.intro⟩ (by decide +kernel)

theorem p10240500932477 : Nat.Prime 10240500932477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560125233119])
    ⟨p2,p2,p2560125233119,True.intro⟩ (by decide +kernel)

theorem p10240501008691 : Nat.Prime 10240501008691 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,113783344541])
    ⟨p2,p3,p3,p5,p113783344541,True.intro⟩ (by decide +kernel)

theorem p10240501122193 : Nat.Prime 10240501122193 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,11,19394888489])
    ⟨p2,p2,p2,p2,p3,p11,p19394888489,True.intro⟩ (by decide +kernel)

theorem p10240501251529 : Nat.Prime 10240501251529 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,3,3,41,43,1103,73141])
    ⟨p2,p2,p2,p3,p3,p41,p43,p1103,p73141,True.intro⟩ (by decide +kernel)

theorem p10240501295317 : Nat.Prime 10240501295317 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,41,53,227,499,3467])
    ⟨p2,p2,p3,p41,p53,p227,p499,p3467,True.intro⟩ (by decide +kernel)

theorem p10240501298099 : Nat.Prime 10240501298099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,929,148961413])
    ⟨p2,p37,p929,p148961413,True.intro⟩ (by decide +kernel)

theorem p10240501447949 : Nat.Prime 10240501447949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,353,7583,25849])
    ⟨p2,p2,p37,p353,p7583,p25849,True.intro⟩ (by decide +kernel)

theorem p10240501615703 : Nat.Prime 10240501615703 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120250807851])
    ⟨p2,p5120250807851,True.intro⟩ (by decide +kernel)

theorem p10240501746919 : Nat.Prime 10240501746919 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,997,17293,98993])
    ⟨p2,p3,p997,p17293,p98993,True.intro⟩ (by decide +kernel)

theorem p10240501757399 : Nat.Prime 10240501757399 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,11,15091,30844699])
    ⟨p2,p11,p15091,p30844699,True.intro⟩ (by decide +kernel)

theorem p10240501757807 : Nat.Prime 10240501757807 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,67,76421654909])
    ⟨p2,p67,p76421654909,True.intro⟩ (by decide +kernel)

theorem p10240501758281 : Nat.Prime 10240501758281 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,139,149,12361187])
    ⟨p2,p2,p2,p5,p139,p149,p12361187,True.intro⟩ (by decide +kernel)

theorem p10240501878077 : Nat.Prime 10240501878077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,149,719,23897149])
    ⟨p2,p2,p149,p719,p23897149,True.intro⟩ (by decide +kernel)

theorem p10240501899647 : Nat.Prime 10240501899647 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,719,4861,1464997])
    ⟨p2,p719,p4861,p1464997,True.intro⟩ (by decide +kernel)

theorem p10240501901563 : Nat.Prime 10240501901563 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,3,3,21070991567])
    ⟨p2,p3,p3,p3,p3,p3,p21070991567,True.intro⟩ (by decide +kernel)

theorem p10240501904137 : Nat.Prime 10240501904137 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,7,14797,1373147])
    ⟨p2,p2,p2,p3,p3,p7,p14797,p1373147,True.intro⟩ (by decide +kernel)

theorem p10240501954427 : Nat.Prime 10240501954427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120250977213])
    ⟨p2,p5120250977213,True.intro⟩ (by decide +kernel)

theorem p10240502021273 : Nat.Prime 10240502021273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,739,1732155281])
    ⟨p2,p2,p2,p739,p1732155281,True.intro⟩ (by decide +kernel)

theorem p10240502271091 : Nat.Prime 10240502271091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,13,3751099733])
    ⟨p2,p3,p5,p7,p13,p3751099733,True.intro⟩ (by decide +kernel)

theorem p10240502272277 : Nat.Prime 10240502272277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,89,3389,446731])
    ⟨p2,p2,p19,p89,p3389,p446731,True.intro⟩ (by decide +kernel)

theorem p10240502273081 : Nat.Prime 10240502273081 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,256012556827])
    ⟨p2,p2,p2,p5,p256012556827,True.intro⟩ (by decide +kernel)

theorem p10240502273497 : Nat.Prime 10240502273497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,11,31,59,193,36629])
    ⟨p2,p2,p2,p3,p3,p11,p31,p59,p193,p36629,True.intro⟩ (by decide +kernel)

theorem p10240502279989 : Nat.Prime 10240502279989 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3557,239914307])
    ⟨p2,p2,p3,p3557,p239914307,True.intro⟩ (by decide +kernel)

theorem p10240502412601 : Nat.Prime 10240502412601 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,5,5,3257,1746751])
    ⟨p2,p2,p2,p3,p3,p5,p5,p3257,p1746751,True.intro⟩ (by decide +kernel)

theorem p10240502928427 : Nat.Prime 10240502928427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,189638943119])
    ⟨p2,p3,p3,p3,p189638943119,True.intro⟩ (by decide +kernel)

theorem p10240503094319 : Nat.Prime 10240503094319 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,731464506737])
    ⟨p2,p7,p731464506737,True.intro⟩ (by decide +kernel)

theorem p10240503100369 : Nat.Prime 10240503100369 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,37,5766049043])
    ⟨p2,p2,p2,p2,p3,p37,p5766049043,True.intro⟩ (by decide +kernel)

theorem p10240503104189 : Nat.Prime 10240503104189 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,79,113,40969223])
    ⟨p2,p2,p7,p79,p113,p40969223,True.intro⟩ (by decide +kernel)

theorem p10240503105263 : Nat.Prime 10240503105263 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2957,1731569683])
    ⟨p2,p2957,p1731569683,True.intro⟩ (by decide +kernel)

theorem p10240503124837 : Nat.Prime 10240503124837 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,9781,87248263])
    ⟨p2,p2,p3,p9781,p87248263,True.intro⟩ (by decide +kernel)

theorem p10240503158309 : Nat.Prime 10240503158309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,46589,3232429])
    ⟨p2,p2,p17,p46589,p3232429,True.intro⟩ (by decide +kernel)

theorem p10240503401417 : Nat.Prime 10240503401417 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,823,1555361999])
    ⟨p2,p2,p2,p823,p1555361999,True.intro⟩ (by decide +kernel)

theorem p10240503447929 : Nat.Prime 10240503447929 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,13,12637,7791911])
    ⟨p2,p2,p2,p13,p12637,p7791911,True.intro⟩ (by decide +kernel)

theorem p10240503474701 : Nat.Prime 10240503474701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,271,377878357])
    ⟨p2,p2,p5,p5,p271,p377878357,True.intro⟩ (by decide +kernel)

theorem p10240503475243 : Nat.Prime 10240503475243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,19,31,271,2837,3769])
    ⟨p2,p3,p19,p31,p271,p2837,p3769,True.intro⟩ (by decide +kernel)

theorem p10240503475277 : Nat.Prime 10240503475277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,599,643,6646967])
    ⟨p2,p2,p599,p643,p6646967,True.intro⟩ (by decide +kernel)

theorem p10240503475633 : Nat.Prime 10240503475633 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,252893,843613])
    ⟨p2,p2,p2,p2,p3,p252893,p843613,True.intro⟩ (by decide +kernel)

theorem p10240503475981 : Nat.Prime 10240503475981 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,170675057933])
    ⟨p2,p2,p3,p5,p170675057933,True.intro⟩ (by decide +kernel)

theorem p10240503476207 : Nat.Prime 10240503476207 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,55529,92208607])
    ⟨p2,p55529,p92208607,True.intro⟩ (by decide +kernel)

theorem p10240503476221 : Nat.Prime 10240503476221 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,5,128311,443389])
    ⟨p2,p2,p3,p3,p5,p128311,p443389,True.intro⟩ (by decide +kernel)

theorem p10240503477107 : Nat.Prime 10240503477107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,347,2107966957])
    ⟨p2,p7,p347,p2107966957,True.intro⟩ (by decide +kernel)

theorem p10240503480157 : Nat.Prime 10240503480157 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,58379,14617847])
    ⟨p2,p2,p3,p58379,p14617847,True.intro⟩ (by decide +kernel)

theorem p10240503482969 : Nat.Prime 10240503482969 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,77237,1506653])
    ⟨p2,p2,p2,p11,p77237,p1506653,True.intro⟩ (by decide +kernel)

theorem p10240503487153 : Nat.Prime 10240503487153 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,179,24379,48889])
    ⟨p2,p2,p2,p2,p3,p179,p24379,p48889,True.intro⟩ (by decide +kernel)

theorem p10240503522569 : Nat.Prime 10240503522569 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,11,181,727,884353])
    ⟨p2,p2,p2,p11,p181,p727,p884353,True.intro⟩ (by decide +kernel)

theorem p10240503551231 : Nat.Prime 10240503551231 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,2137,479199979])
    ⟨p2,p5,p2137,p479199979,True.intro⟩ (by decide +kernel)

theorem p10240503597437 : Nat.Prime 10240503597437 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,43,1129,7533571])
    ⟨p2,p2,p7,p43,p1129,p7533571,True.intro⟩ (by decide +kernel)

theorem p10240503597547 : Nat.Prime 10240503597547 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,113,15103987607])
    ⟨p2,p3,p113,p15103987607,True.intro⟩ (by decide +kernel)

theorem p10240503628843 : Nat.Prime 10240503628843 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,568916868269])
    ⟨p2,p3,p3,p568916868269,True.intro⟩ (by decide +kernel)

theorem p10240503661681 : Nat.Prime 10240503661681 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,5,29,1471336733])
    ⟨p2,p2,p2,p2,p3,p5,p29,p1471336733,True.intro⟩ (by decide +kernel)

theorem p10240503793999 : Nat.Prime 10240503793999 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,89,443,2141,20219])
    ⟨p2,p3,p89,p443,p2141,p20219,True.intro⟩ (by decide +kernel)

theorem p10240503848143 : Nat.Prime 10240503848143 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,22619,75456503])
    ⟨p2,p3,p22619,p75456503,True.intro⟩ (by decide +kernel)

theorem p10240503848329 : Nat.Prime 10240503848329 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,13,71,4801,96289])
    ⟨p2,p2,p2,p3,p13,p71,p4801,p96289,True.intro⟩ (by decide +kernel)

theorem p10240503990349 : Nat.Prime 10240503990349 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,853375332529])
    ⟨p2,p2,p3,p853375332529,True.intro⟩ (by decide +kernel)

theorem p10240504077901 : Nat.Prime 10240504077901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,167,13229,15451])
    ⟨p2,p2,p3,p5,p5,p167,p13229,p15451,True.intro⟩ (by decide +kernel)

theorem p10240504165951 : Nat.Prime 10240504165951 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,5,5,68270027773])
    ⟨p2,p3,p5,p5,p68270027773,True.intro⟩ (by decide +kernel)

theorem p10240504308689 : Nat.Prime 10240504308689 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,6211,103048063])
    ⟨p2,p2,p2,p2,p6211,p103048063,True.intro⟩ (by decide +kernel)

theorem p10240504310833 : Nat.Prime 10240504310833 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,213343839809])
    ⟨p2,p2,p2,p2,p3,p213343839809,True.intro⟩ (by decide +kernel)

theorem p10240504449937 : Nat.Prime 10240504449937 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,213343842707])
    ⟨p2,p2,p2,p2,p3,p213343842707,True.intro⟩ (by decide +kernel)

theorem p10240504450819 : Nat.Prime 10240504450819 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,89,1128057331])
    ⟨p2,p3,p17,p89,p1128057331,True.intro⟩ (by decide +kernel)

theorem p10240504504057 : Nat.Prime 10240504504057 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,359,396181697])
    ⟨p2,p2,p2,p3,p3,p359,p396181697,True.intro⟩ (by decide +kernel)

theorem p10240504504667 : Nat.Prime 10240504504667 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,29411,4705219])
    ⟨p2,p37,p29411,p4705219,True.intro⟩ (by decide +kernel)

theorem p10240504592473 : Nat.Prime 10240504592473 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,7,11,353,5232671])
    ⟨p2,p2,p2,p3,p3,p7,p11,p353,p5232671,True.intro⟩ (by decide +kernel)

theorem p10240504643771 : Nat.Prime 10240504643771 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,89,11506184993])
    ⟨p2,p5,p89,p11506184993,True.intro⟩ (by decide +kernel)

theorem p10240504822481 : Nat.Prime 10240504822481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,127,163,6183581])
    ⟨p2,p2,p2,p2,p5,p127,p163,p6183581,True.intro⟩ (by decide +kernel)

theorem p10240505654429 : Nat.Prime 10240505654429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,19,19249070779])
    ⟨p2,p2,p7,p19,p19249070779,True.intro⟩ (by decide +kernel)

theorem p10240505974913 : Nat.Prime 10240505974913 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,80003952929])
    ⟨p2,p2,p2,p2,p2,p2,p2,p80003952929,True.intro⟩ (by decide +kernel)

theorem p10240506026617 : Nat.Prime 10240506026617 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,17,947,1109,23899])
    ⟨p2,p2,p2,p3,p17,p947,p1109,p23899,True.intro⟩ (by decide +kernel)

theorem p10240506026627 : Nat.Prime 10240506026627 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,53,4200371627])
    ⟨p2,p23,p53,p4200371627,True.intro⟩ (by decide +kernel)

theorem p10240506026753 : Nat.Prime 10240506026753 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,17,19,123845129])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p17,p19,p123845129,True.intro⟩ (by decide +kernel)

theorem p10240506037123 : Nat.Prime 10240506037123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,100397118011])
    ⟨p2,p3,p17,p100397118011,True.intro⟩ (by decide +kernel)

theorem p10240506621931 : Nat.Prime 10240506621931 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,5,13,541,1399,34693])
    ⟨p2,p3,p5,p13,p541,p1399,p34693,True.intro⟩ (by decide +kernel)

theorem p10240506628657 : Nat.Prime 10240506628657 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,213343888097])
    ⟨p2,p2,p2,p2,p3,p213343888097,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
