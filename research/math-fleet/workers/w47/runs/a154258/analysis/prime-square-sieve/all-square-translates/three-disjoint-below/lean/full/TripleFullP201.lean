import AllSquareTriples
import TripleFullP000
import TripleFullP011
import TripleFullP057
import TripleFullP004
import TripleFullP056
import TripleFullP124
import TripleFullP140
import TripleFullP097
import TripleFullP141
import TripleFullP026
import TripleFullP046
import TripleFullP087
import TripleFullP001
import TripleFullP003
import TripleFullP021
import TripleFullP002
import TripleFullP008
import TripleFullP005
import TripleFullP096
import TripleFullP117
import TripleFullP086
import TripleFullP059
import TripleFullP131
import TripleFullP067
import TripleFullP007
import TripleFullP125
import TripleFullP027
import TripleFullP068
import TripleFullP121
import TripleFullP025
import TripleFullP095
import TripleFullP018
import TripleFullP074
import TripleFullP012
import TripleFullP016
import TripleFullP136
import TripleFullP133
import TripleFullP118
import TripleFullP013
import TripleFullP014
import TripleFullP058
import TripleFullP100
import TripleFullP134
import TripleFullP010
import TripleFullP122
import TripleFullP108
import TripleFullP075
import TripleFullP106
import TripleFullP105
import TripleFullP036
import TripleFullP055
import TripleFullP019
import TripleFullP135
import TripleFullP116
import TripleFullP053
import TripleFullP015
import TripleFullP043
import TripleFullP078
import TripleFullP138
import TripleFullP109
import TripleFullP127
import TripleFullP052
import TripleFullP009
import TripleFullP082
import TripleFullP065
import TripleFullP051
import TripleFullP085
import TripleFullP129
import TripleFullP079
import TripleFullP073
import TripleFullP048
import TripleFullP132
import TripleFullP114
import TripleFullP090
import TripleFullP126
import TripleFullP089
import TripleFullP049
import TripleFullP120

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240441551913 : Nat.Prime 10240441551913 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,11,13,8819,338339])
    ⟨p2,p2,p2,p3,p11,p13,p8819,p338339,True.intro⟩ (by decide +kernel)

theorem p10240441552039 : Nat.Prime 10240441552039 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,19,107,2711,309671])
    ⟨p2,p3,p19,p107,p2711,p309671,True.intro⟩ (by decide +kernel)

theorem p10240441552069 : Nat.Prime 10240441552069 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,7,13,9377693729])
    ⟨p2,p2,p3,p7,p13,p9377693729,True.intro⟩ (by decide +kernel)

theorem p10240441552183 : Nat.Prime 10240441552183 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,1706740258697])
    ⟨p2,p3,p1706740258697,True.intro⟩ (by decide +kernel)

theorem p10240441553057 : Nat.Prime 10240441553057 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,11,13,59,37929809])
    ⟨p2,p2,p2,p2,p2,p11,p13,p59,p37929809,True.intro⟩ (by decide +kernel)

theorem p10240441553477 : Nat.Prime 10240441553477 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560110388369])
    ⟨p2,p2,p2560110388369,True.intro⟩ (by decide +kernel)

theorem p10240441553869 : Nat.Prime 10240441553869 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,179,33409,142699])
    ⟨p2,p2,p3,p179,p33409,p142699,True.intro⟩ (by decide +kernel)

theorem p10240441554661 : Nat.Prime 10240441554661 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,3,5,17,19,61,8662337])
    ⟨p2,p2,p3,p5,p17,p19,p61,p8662337,True.intro⟩ (by decide +kernel)

theorem p10240441555427 : Nat.Prime 10240441555427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,149,677,2333,21757])
    ⟨p2,p149,p677,p2333,p21757,True.intro⟩ (by decide +kernel)

theorem p10240441555801 : Nat.Prime 10240441555801 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,5,19,113,1201,6619])
    ⟨p2,p2,p2,p3,p5,p5,p19,p113,p1201,p6619,True.intro⟩ (by decide +kernel)

theorem p10240441557029 : Nat.Prime 10240441557029 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,23,3469,32086811])
    ⟨p2,p2,p23,p3469,p32086811,True.intro⟩ (by decide +kernel)

theorem p10240441557257 : Nat.Prime 10240441557257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,809,1582268473])
    ⟨p2,p2,p2,p809,p1582268473,True.intro⟩ (by decide +kernel)

theorem p10240441557293 : Nat.Prime 10240441557293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,345067,7419169])
    ⟨p2,p2,p345067,p7419169,True.intro⟩ (by decide +kernel)

theorem p10240441557461 : Nat.Prime 10240441557461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,467,2711,404429])
    ⟨p2,p2,p5,p467,p2711,p404429,True.intro⟩ (by decide +kernel)

theorem p10240441557961 : Nat.Prime 10240441557961 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,85337012983])
    ⟨p2,p2,p2,p3,p5,p85337012983,True.intro⟩ (by decide +kernel)

theorem p10240441558309 : Nat.Prime 10240441558309 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,13,19,1319,873121])
    ⟨p2,p2,p3,p3,p13,p19,p1319,p873121,True.intro⟩ (by decide +kernel)

theorem p10240441558411 : Nat.Prime 10240441558411 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,7,5711,8538611])
    ⟨p2,p3,p5,p7,p5711,p8538611,True.intro⟩ (by decide +kernel)

theorem p10240441558469 : Nat.Prime 10240441558469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,17,13690429891])
    ⟨p2,p2,p11,p17,p13690429891,True.intro⟩ (by decide +kernel)

theorem p10240441559003 : Nat.Prime 10240441559003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,149,36821,933269])
    ⟨p2,p149,p36821,p933269,True.intro⟩ (by decide +kernel)

theorem p10240441559129 : Nat.Prime 10240441559129 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,31,3753827551])
    ⟨p2,p2,p2,p11,p31,p3753827551,True.intro⟩ (by decide +kernel)

theorem p10240441559197 : Nat.Prime 10240441559197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,31019,27511207])
    ⟨p2,p2,p3,p31019,p27511207,True.intro⟩ (by decide +kernel)

theorem p10240441559393 : Nat.Prime 10240441559393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,11,18181,1600141])
    ⟨p2,p2,p2,p2,p2,p11,p18181,p1600141,True.intro⟩ (by decide +kernel)

theorem p10240441559549 : Nat.Prime 10240441559549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,331,7734472477])
    ⟨p2,p2,p331,p7734472477,True.intro⟩ (by decide +kernel)

theorem p10240441559977 : Nat.Prime 10240441559977 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,263,10513,154321])
    ⟨p2,p2,p2,p3,p263,p10513,p154321,True.intro⟩ (by decide +kernel)

theorem p10240441560259 : Nat.Prime 10240441560259 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,13,571,2267,14489])
    ⟨p2,p3,p7,p13,p571,p2267,p14489,True.intro⟩ (by decide +kernel)

theorem p10240441561451 : Nat.Prime 10240441561451 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,5,37,47,79,79,113,167])
    ⟨p2,p5,p5,p37,p47,p79,p79,p113,p167,True.intro⟩ (by decide +kernel)

theorem p10240441562027 : Nat.Prime 10240441562027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,393863137001])
    ⟨p2,p13,p393863137001,True.intro⟩ (by decide +kernel)

theorem p10240441563281 : Nat.Prime 10240441563281 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,128005519541])
    ⟨p2,p2,p2,p2,p5,p128005519541,True.intro⟩ (by decide +kernel)

theorem p10240441564781 : Nat.Prime 10240441564781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,37,1976919221])
    ⟨p2,p2,p5,p7,p37,p1976919221,True.intro⟩ (by decide +kernel)

theorem p10240441564993 : Nat.Prime 10240441564993 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,397,10771,12473])
    ⟨p2,p2,p2,p2,p2,p2,p3,p397,p10771,p12473,True.intro⟩ (by decide +kernel)

theorem p10240441566323 : Nat.Prime 10240441566323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,11,17,6661,373693])
    ⟨p2,p11,p11,p17,p6661,p373693,True.intro⟩ (by decide +kernel)

theorem p10240441566923 : Nat.Prime 10240441566923 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,12113,60386371])
    ⟨p2,p7,p12113,p60386371,True.intro⟩ (by decide +kernel)

theorem p10240441568213 : Nat.Prime 10240441568213 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560110392053])
    ⟨p2,p2,p2560110392053,True.intro⟩ (by decide +kernel)

theorem p10240441568729 : Nat.Prime 10240441568729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,182865028013])
    ⟨p2,p2,p2,p7,p182865028013,True.intro⟩ (by decide +kernel)

theorem p10240441568897 : Nat.Prime 10240441568897 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,7,11,23,5683,7949])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p11,p23,p5683,p7949,True.intro⟩ (by decide +kernel)

theorem p10240441569067 : Nat.Prime 10240441569067 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,389,4387507099])
    ⟨p2,p3,p389,p4387507099,True.intro⟩ (by decide +kernel)

theorem p10240441569179 : Nat.Prime 10240441569179 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,61,4937532097])
    ⟨p2,p17,p61,p4937532097,True.intro⟩ (by decide +kernel)

theorem p10240441570687 : Nat.Prime 10240441570687 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5791,294722891])
    ⟨p2,p3,p5791,p294722891,True.intro⟩ (by decide +kernel)

theorem p10240441571119 : Nat.Prime 10240441571119 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,155158205623])
    ⟨p2,p3,p11,p155158205623,True.intro⟩ (by decide +kernel)

theorem p10240441571203 : Nat.Prime 10240441571203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706740261867])
    ⟨p2,p3,p1706740261867,True.intro⟩ (by decide +kernel)

theorem p10240441571207 : Nat.Prime 10240441571207 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,11,53,101,1774609])
    ⟨p2,p7,p7,p11,p53,p101,p1774609,True.intro⟩ (by decide +kernel)

theorem p10240441571221 : Nat.Prime 10240441571221 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,7,149,163637609])
    ⟨p2,p2,p3,p5,p7,p149,p163637609,True.intro⟩ (by decide +kernel)

theorem p10240441571407 : Nat.Prime 10240441571407 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11287,151212923])
    ⟨p2,p3,p11287,p151212923,True.intro⟩ (by decide +kernel)

theorem p10240441576081 : Nat.Prime 10240441576081 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,5,17,97,373,69371])
    ⟨p2,p2,p2,p2,p3,p5,p17,p97,p373,p69371,True.intro⟩ (by decide +kernel)

theorem p10240441576091 : Nat.Prime 10240441576091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,11,295777,314747])
    ⟨p2,p5,p11,p295777,p314747,True.intro⟩ (by decide +kernel)

theorem p10240441576133 : Nat.Prime 10240441576133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,61,271,8053,19231])
    ⟨p2,p2,p61,p271,p8053,p19231,True.intro⟩ (by decide +kernel)

theorem p10240441576303 : Nat.Prime 10240441576303 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,3,7,7,23,31,47,59,79,223])
    ⟨p2,p3,p7,p7,p23,p31,p47,p59,p79,p223,True.intro⟩ (by decide +kernel)

theorem p10240441576319 : Nat.Prime 10240441576319 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,17,301189458127])
    ⟨p2,p17,p301189458127,True.intro⟩ (by decide +kernel)

theorem p10240441576609 : Nat.Prime 10240441576609 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,83,1285195981])
    ⟨p2,p2,p2,p2,p2,p3,p83,p1285195981,True.intro⟩ (by decide +kernel)

theorem p10240441576649 : Nat.Prime 10240441576649 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,107,11963132683])
    ⟨p2,p2,p2,p107,p11963132683,True.intro⟩ (by decide +kernel)

theorem p10240441576753 : Nat.Prime 10240441576753 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,229,3607,258283])
    ⟨p2,p2,p2,p2,p3,p229,p3607,p258283,True.intro⟩ (by decide +kernel)

theorem p10240441577363 : Nat.Prime 10240441577363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1483,13729,251483])
    ⟨p2,p1483,p13729,p251483,True.intro⟩ (by decide +kernel)

theorem p10240441577533 : Nat.Prime 10240441577533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,114659,2480893])
    ⟨p2,p2,p3,p3,p114659,p2480893,True.intro⟩ (by decide +kernel)

theorem p10240441577557 : Nat.Prime 10240441577557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853370131463])
    ⟨p2,p2,p3,p853370131463,True.intro⟩ (by decide +kernel)

theorem p10240441577701 : Nat.Prime 10240441577701 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,5,109,313163351])
    ⟨p2,p2,p3,p5,p5,p109,p313163351,True.intro⟩ (by decide +kernel)

theorem p10240441577761 : Nat.Prime 10240441577761 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,5,21334253287])
    ⟨p2,p2,p2,p2,p2,p3,p5,p21334253287,True.intro⟩ (by decide +kernel)

theorem p10240441578709 : Nat.Prime 10240441578709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,43,1804165183])
    ⟨p2,p2,p3,p11,p43,p1804165183,True.intro⟩ (by decide +kernel)

theorem p10240441578989 : Nat.Prime 10240441578989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,79,499,1213,1447])
    ⟨p2,p2,p37,p79,p499,p1213,p1447,True.intro⟩ (by decide +kernel)

theorem p10240441579129 : Nat.Prime 10240441579129 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,239423,1782139])
    ⟨p2,p2,p2,p3,p239423,p1782139,True.intro⟩ (by decide +kernel)

theorem p10240441579583 : Nat.Prime 10240441579583 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,17,29,10385843387])
    ⟨p2,p17,p29,p10385843387,True.intro⟩ (by decide +kernel)

theorem p10240441580107 : Nat.Prime 10240441580107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,1249,151831711])
    ⟨p2,p3,p3,p3,p1249,p151831711,True.intro⟩ (by decide +kernel)

theorem p10240441580293 : Nat.Prime 10240441580293 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,11,41,270310463])
    ⟨p2,p2,p3,p7,p11,p41,p270310463,True.intro⟩ (by decide +kernel)

theorem p10240441580623 : Nat.Prime 10240441580623 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,1229,5441,23203])
    ⟨p2,p3,p11,p1229,p5441,p23203,True.intro⟩ (by decide +kernel)

theorem p10240441582531 : Nat.Prime 10240441582531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,341348052751])
    ⟨p2,p3,p5,p341348052751,True.intro⟩ (by decide +kernel)

theorem p10240441582871 : Nat.Prime 10240441582871 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,97,683,2053,7529])
    ⟨p2,p5,p97,p683,p2053,p7529,True.intro⟩ (by decide +kernel)

theorem p10240441583857 : Nat.Prime 10240441583857 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,11,19394775727])
    ⟨p2,p2,p2,p2,p3,p11,p19394775727,True.intro⟩ (by decide +kernel)

theorem p10240441583861 : Nat.Prime 10240441583861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,677,2591,291899])
    ⟨p2,p2,p5,p677,p2591,p291899,True.intro⟩ (by decide +kernel)

theorem p10240441584011 : Nat.Prime 10240441584011 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,11,47,1980743053])
    ⟨p2,p5,p11,p47,p1980743053,True.intro⟩ (by decide +kernel)

theorem p10240441584013 : Nat.Prime 10240441584013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,33247,8555861])
    ⟨p2,p2,p3,p3,p33247,p8555861,True.intro⟩ (by decide +kernel)

theorem p10240441584049 : Nat.Prime 10240441584049 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,3,3,3,13,29,251,397,631])
    ⟨p2,p2,p2,p2,p3,p3,p3,p13,p29,p251,p397,p631,True.intro⟩ (by decide +kernel)

theorem p10240441584337 : Nat.Prime 10240441584337 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,101,151,4662919])
    ⟨p2,p2,p2,p2,p3,p3,p101,p151,p4662919,True.intro⟩ (by decide +kernel)

theorem p10240441584377 : Nat.Prime 10240441584377 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,19,5483,722783])
    ⟨p2,p2,p2,p17,p19,p5483,p722783,True.intro⟩ (by decide +kernel)

theorem p10240441584463 : Nat.Prime 10240441584463 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,221453,2569003])
    ⟨p2,p3,p3,p221453,p2569003,True.intro⟩ (by decide +kernel)

theorem p10240441584473 : Nat.Prime 10240441584473 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,11,11,1621,6526199])
    ⟨p2,p2,p2,p11,p11,p1621,p6526199,True.intro⟩ (by decide +kernel)

theorem p10240441584521 : Nat.Prime 10240441584521 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,36573005659])
    ⟨p2,p2,p2,p5,p7,p36573005659,True.intro⟩ (by decide +kernel)

theorem p10240441585037 : Nat.Prime 10240441585037 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,288413,682811])
    ⟨p2,p2,p13,p288413,p682811,True.intro⟩ (by decide +kernel)

theorem p10240441585097 : Nat.Prime 10240441585097 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,281,1579,2884963])
    ⟨p2,p2,p2,p281,p1579,p2884963,True.intro⟩ (by decide +kernel)

theorem p10240441585139 : Nat.Prime 10240441585139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,47,71429,1525163])
    ⟨p2,p47,p71429,p1525163,True.intro⟩ (by decide +kernel)

theorem p10240441585613 : Nat.Prime 10240441585613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,7,401,719,181213])
    ⟨p2,p2,p7,p7,p401,p719,p181213,True.intro⟩ (by decide +kernel)

theorem p10240441585901 : Nat.Prime 10240441585901 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,102404415859])
    ⟨p2,p2,p5,p5,p102404415859,True.intro⟩ (by decide +kernel)

theorem p10240441585903 : Nat.Prime 10240441585903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,3,11,383,135037603])
    ⟨p2,p3,p3,p11,p383,p135037603,True.intro⟩ (by decide +kernel)

theorem p10240441586597 : Nat.Prime 10240441586597 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,269,599,647,1889])
    ⟨p2,p2,p13,p269,p599,p647,p1889,True.intro⟩ (by decide +kernel)

theorem p10240441586621 : Nat.Prime 10240441586621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,17,43,5839,17137])
    ⟨p2,p2,p5,p7,p17,p43,p5839,p17137,True.intro⟩ (by decide +kernel)

theorem p10240441586777 : Nat.Prime 10240441586777 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,21803,58710049])
    ⟨p2,p2,p2,p21803,p58710049,True.intro⟩ (by decide +kernel)

theorem p10240441587071 : Nat.Prime 10240441587071 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,1097,933495131])
    ⟨p2,p5,p1097,p933495131,True.intro⟩ (by decide +kernel)

theorem p10240441587199 : Nat.Prime 10240441587199 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,17,2377,14078879])
    ⟨p2,p3,p3,p17,p2377,p14078879,True.intro⟩ (by decide +kernel)

theorem p10240441587367 : Nat.Prime 10240441587367 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,101,16898418461])
    ⟨p2,p3,p101,p16898418461,True.intro⟩ (by decide +kernel)

theorem p10240441587469 : Nat.Prime 10240441587469 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,131,733,2962381])
    ⟨p2,p2,p3,p3,p131,p733,p2962381,True.intro⟩ (by decide +kernel)

theorem p10240441587869 : Nat.Prime 10240441587869 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,22811,3033281])
    ⟨p2,p2,p37,p22811,p3033281,True.intro⟩ (by decide +kernel)

theorem p10240441587977 : Nat.Prime 10240441587977 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,34759,36826583])
    ⟨p2,p2,p2,p34759,p36826583,True.intro⟩ (by decide +kernel)

theorem p10240441588061 : Nat.Prime 10240441588061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,53,853,11325667])
    ⟨p2,p2,p5,p53,p853,p11325667,True.intro⟩ (by decide +kernel)

theorem p10240441588189 : Nat.Prime 10240441588189 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,3,3,7,67,73,1217,6827])
    ⟨p2,p2,p3,p3,p7,p67,p73,p1217,p6827,True.intro⟩ (by decide +kernel)

theorem p10240441588631 : Nat.Prime 10240441588631 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,11,23,29,751,185849])
    ⟨p2,p5,p11,p23,p29,p751,p185849,True.intro⟩ (by decide +kernel)

theorem p10240441588921 : Nat.Prime 10240441588921 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,29,2942655629])
    ⟨p2,p2,p2,p3,p5,p29,p2942655629,True.intro⟩ (by decide +kernel)

theorem p10240441589087 : Nat.Prime 10240441589087 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,47,108940867969])
    ⟨p2,p47,p108940867969,True.intro⟩ (by decide +kernel)

theorem p10240441589359 : Nat.Prime 10240441589359 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,5281,9743,11057])
    ⟨p2,p3,p3,p5281,p9743,p11057,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
