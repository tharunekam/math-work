import AllSquareTriples
import TripleFullP000
import TripleFullP133
import TripleFullP005
import TripleFullP037
import TripleFullP084
import TripleFullP110
import TripleFullP111
import TripleFullP052
import TripleFullP063
import TripleFullP017
import TripleFullP093
import TripleFullP129
import TripleFullP130
import TripleFullP001
import TripleFullP002
import TripleFullP041
import TripleFullP006
import TripleFullP024
import TripleFullP047
import TripleFullP061
import TripleFullP079
import TripleFullP049
import TripleFullP059
import TripleFullP097
import TripleFullP003
import TripleFullP045
import TripleFullP016
import TripleFullP092
import TripleFullP108
import TripleFullP018
import TripleFullP066
import TripleFullP087
import TripleFullP100
import TripleFullP009
import TripleFullP098
import TripleFullP030
import TripleFullP057
import TripleFullP015
import TripleFullP104
import TripleFullP020
import TripleFullP127
import TripleFullP115
import TripleFullP051
import TripleFullP029
import TripleFullP132
import TripleFullP101
import TripleFullP139
import TripleFullP096
import TripleFullP067
import TripleFullP010
import TripleFullP078
import TripleFullP103
import TripleFullP042
import TripleFullP028
import TripleFullP141
import TripleFullP102
import TripleFullP095
import TripleFullP083
import TripleFullP014
import TripleFullP034
import TripleFullP131
import TripleFullP031
import TripleFullP036
import TripleFullP056
import TripleFullP099
import TripleFullP004
import TripleFullP118
import TripleFullP112
import TripleFullP023
import TripleFullP126
import TripleFullP134
import TripleFullP008
import TripleFullP121
import TripleFullP114
import TripleFullP026
import TripleFullP039
import TripleFullP068
import TripleFullP035
import TripleFullP073
import TripleFullP012
import TripleFullP080
import TripleFullP138
import TripleFullP038
import TripleFullP085
import TripleFullP123
import TripleFullP033
import TripleFullP055

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240172794381 : Nat.Prime 10240172794381 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,170669546573])
    ⟨p2,p2,p3,p5,p170669546573,True.intro⟩ (by decide +kernel)

theorem p10240172794399 : Nat.Prime 10240172794399 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,31,211,3517,74189])
    ⟨p2,p3,p31,p211,p3517,p74189,True.intro⟩ (by decide +kernel)

theorem p10240172794403 : Nat.Prime 10240172794403 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,223,3761,6104767])
    ⟨p2,p223,p3761,p6104767,True.intro⟩ (by decide +kernel)

theorem p10240172794417 : Nat.Prime 10240172794417 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,19,29,387181367])
    ⟨p2,p2,p2,p2,p3,p19,p29,p387181367,True.intro⟩ (by decide +kernel)

theorem p10240172794849 : Nat.Prime 10240172794849 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,2,3,223,478333931])
    ⟨p2,p2,p2,p2,p2,p3,p223,p478333931,True.intro⟩ (by decide +kernel)

theorem p10240172794949 : Nat.Prime 10240172794949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,239329,562987])
    ⟨p2,p2,p19,p239329,p562987,True.intro⟩ (by decide +kernel)

theorem p10240172795011 : Nat.Prime 10240172795011 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,5,15671,21781577])
    ⟨p2,p3,p5,p15671,p21781577,True.intro⟩ (by decide +kernel)

theorem p10240172795273 : Nat.Prime 10240172795273 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,457,400131791])
    ⟨p2,p2,p2,p7,p457,p400131791,True.intro⟩ (by decide +kernel)

theorem p10240172795527 : Nat.Prime 10240172795527 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,41,41626718681])
    ⟨p2,p3,p41,p41626718681,True.intro⟩ (by decide +kernel)

theorem p10240172795833 : Nat.Prime 10240172795833 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,60953409499])
    ⟨p2,p2,p2,p3,p7,p60953409499,True.intro⟩ (by decide +kernel)

theorem p10240172795969 : Nat.Prime 10240172795969 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,919,1741,100003])
    ⟨p2,p2,p2,p2,p2,p2,p919,p1741,p100003,True.intro⟩ (by decide +kernel)

theorem p10240172796001 : Nat.Prime 10240172796001 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,5,5,5,7,4349,28031])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p5,p7,p4349,p28031,True.intro⟩ (by decide +kernel)

theorem p10240172796043 : Nat.Prime 10240172796043 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,162973,498679])
    ⟨p2,p3,p3,p7,p162973,p498679,True.intro⟩ (by decide +kernel)

theorem p10240172796517 : Nat.Prime 10240172796517 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,13,67,347,2823439])
    ⟨p2,p2,p3,p13,p67,p347,p2823439,True.intro⟩ (by decide +kernel)

theorem p10240172796613 : Nat.Prime 10240172796613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,184199,421159])
    ⟨p2,p2,p3,p11,p184199,p421159,True.intro⟩ (by decide +kernel)

theorem p10240172796731 : Nat.Prime 10240172796731 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,17,60236310569])
    ⟨p2,p5,p17,p60236310569,True.intro⟩ (by decide +kernel)

theorem p10240172796989 : Nat.Prime 10240172796989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,139,547,33670159])
    ⟨p2,p2,p139,p547,p33670159,True.intro⟩ (by decide +kernel)

theorem p10240172797009 : Nat.Prime 10240172797009 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,2,3,7,11,11,1889,133337])
    ⟨p2,p2,p2,p2,p3,p7,p11,p11,p1889,p133337,True.intro⟩ (by decide +kernel)

theorem p10240172797069 : Nat.Prime 10240172797069 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,15031,18924173])
    ⟨p2,p2,p3,p3,p15031,p18924173,True.intro⟩ (by decide +kernel)

theorem p10240172797163 : Nat.Prime 10240172797163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,11,229,290369557])
    ⟨p2,p7,p11,p229,p290369557,True.intro⟩ (by decide +kernel)

theorem p10240172797331 : Nat.Prime 10240172797331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,41,41,4937,17627])
    ⟨p2,p5,p7,p41,p41,p4937,p17627,True.intro⟩ (by decide +kernel)

theorem p10240172797417 : Nat.Prime 10240172797417 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,573967,743377])
    ⟨p2,p2,p2,p3,p573967,p743377,True.intro⟩ (by decide +kernel)

theorem p10240172797429 : Nat.Prime 10240172797429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,3,7,23,23,2845033])
    ⟨p2,p2,p3,p3,p3,p3,p3,p7,p23,p23,p2845033,True.intro⟩ (by decide +kernel)

theorem p10240172797493 : Nat.Prime 10240172797493 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,11,11,269,773,101749])
    ⟨p2,p2,p11,p11,p269,p773,p101749,True.intro⟩ (by decide +kernel)

theorem p10240172797501 : Nat.Prime 10240172797501 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,5,5,5,53,8587147])
    ⟨p2,p2,p3,p3,p5,p5,p5,p5,p53,p8587147,True.intro⟩ (by decide +kernel)

theorem p10240172797661 : Nat.Prime 10240172797661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,4583,8593777])
    ⟨p2,p2,p5,p13,p4583,p8593777,True.intro⟩ (by decide +kernel)

theorem p10240172797697 : Nat.Prime 10240172797697 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,673,59436367])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p673,p59436367,True.intro⟩ (by decide +kernel)

theorem p10240172797711 : Nat.Prime 10240172797711 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,7691,44381627])
    ⟨p2,p3,p5,p7691,p44381627,True.intro⟩ (by decide +kernel)

theorem p10240172797717 : Nat.Prime 10240172797717 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,17,46051,363343])
    ⟨p2,p2,p3,p3,p17,p46051,p363343,True.intro⟩ (by decide +kernel)

theorem p10240172797759 : Nat.Prime 10240172797759 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,12959,131699627])
    ⟨p2,p3,p12959,p131699627,True.intro⟩ (by decide +kernel)

theorem p10240172797847 : Nat.Prime 10240172797847 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,21011,243685993])
    ⟨p2,p21011,p243685993,True.intro⟩ (by decide +kernel)

theorem p10240172797861 : Nat.Prime 10240172797861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,5,18963282959])
    ⟨p2,p2,p3,p3,p3,p5,p18963282959,True.intro⟩ (by decide +kernel)

theorem p10240172797949 : Nat.Prime 10240172797949 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1327,3989,483629])
    ⟨p2,p2,p1327,p3989,p483629,True.intro⟩ (by decide +kernel)

theorem p10240172798113 : Nat.Prime 10240172798113 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,37,960977177])
    ⟨p2,p2,p2,p2,p2,p3,p3,p37,p960977177,True.intro⟩ (by decide +kernel)

theorem p10240172798129 : Nat.Prime 10240172798129 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,7,13,29,1061,228577])
    ⟨p2,p2,p2,p2,p7,p13,p29,p1061,p228577,True.intro⟩ (by decide +kernel)

theorem p10240172798143 : Nat.Prime 10240172798143 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,7,41759,5838589])
    ⟨p2,p3,p7,p41759,p5838589,True.intro⟩ (by decide +kernel)

theorem p10240172798153 : Nat.Prime 10240172798153 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,116365599979])
    ⟨p2,p2,p2,p11,p116365599979,True.intro⟩ (by decide +kernel)

theorem p10240172798249 : Nat.Prime 10240172798249 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,47,373,73014751])
    ⟨p2,p2,p2,p47,p373,p73014751,True.intro⟩ (by decide +kernel)

theorem p10240172798287 : Nat.Prime 10240172798287 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706695466381])
    ⟨p2,p3,p1706695466381,True.intro⟩ (by decide +kernel)

theorem p10240172798561 : Nat.Prime 10240172798561 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,41,53,29452867])
    ⟨p2,p2,p2,p2,p2,p5,p41,p53,p29452867,True.intro⟩ (by decide +kernel)

theorem p10240172798663 : Nat.Prime 10240172798663 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,822407,6225733])
    ⟨p2,p822407,p6225733,True.intro⟩ (by decide +kernel)

theorem p10240172798699 : Nat.Prime 10240172798699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,263,19468009123])
    ⟨p2,p263,p19468009123,True.intro⟩ (by decide +kernel)

theorem p10240172798717 : Nat.Prime 10240172798717 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,23,487,32650697])
    ⟨p2,p2,p7,p23,p487,p32650697,True.intro⟩ (by decide +kernel)

theorem p10240172798731 : Nat.Prime 10240172798731 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,5,7,8609,5664157])
    ⟨p2,p3,p5,p7,p8609,p5664157,True.intro⟩ (by decide +kernel)

theorem p10240172799121 : Nat.Prime 10240172799121 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,3,3,5,11,509,2540179])
    ⟨p2,p2,p2,p2,p3,p3,p5,p11,p509,p2540179,True.intro⟩ (by decide +kernel)

theorem p10240172799137 : Nat.Prime 10240172799137 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,619,73853081])
    ⟨p2,p2,p2,p2,p2,p7,p619,p73853081,True.intro⟩ (by decide +kernel)

theorem p10240172799149 : Nat.Prime 10240172799149 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,37,683,101303597])
    ⟨p2,p2,p37,p683,p101303597,True.intro⟩ (by decide +kernel)

theorem p10240172799163 : Nat.Prime 10240172799163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706695466527])
    ⟨p2,p3,p1706695466527,True.intro⟩ (by decide +kernel)

theorem p10240172799169 : Nat.Prime 10240172799169 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,3,13,97,397,106537])
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p97,p397,p106537,True.intro⟩ (by decide +kernel)

theorem p10240172799193 : Nat.Prime 10240172799193 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,7,251,2137,37879])
    ⟨p2,p2,p2,p3,p3,p7,p251,p2137,p37879,True.intro⟩ (by decide +kernel)

theorem p10240172799239 : Nat.Prime 10240172799239 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5120086399619])
    ⟨p2,p5120086399619,True.intro⟩ (by decide +kernel)

theorem p10240172799391 : Nat.Prime 10240172799391 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,5,1223,2113,44029])
    ⟨p2,p3,p3,p5,p1223,p2113,p44029,True.intro⟩ (by decide +kernel)

theorem p10240172799533 : Nat.Prime 10240172799533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,2393,82292687])
    ⟨p2,p2,p13,p2393,p82292687,True.intro⟩ (by decide +kernel)

theorem p10240172799587 : Nat.Prime 10240172799587 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,17,653,27131029])
    ⟨p2,p17,p17,p653,p27131029,True.intro⟩ (by decide +kernel)

theorem p10240172799631 : Nat.Prime 10240172799631 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,163,389,5383303])
    ⟨p2,p3,p5,p163,p389,p5383303,True.intro⟩ (by decide +kernel)

theorem p10240172799691 : Nat.Prime 10240172799691 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,487,11863,59083])
    ⟨p2,p3,p5,p487,p11863,p59083,True.intro⟩ (by decide +kernel)

theorem p10240172799697 : Nat.Prime 10240172799697 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,3,3,7,1128766843])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p7,p1128766843,True.intro⟩ (by decide +kernel)

theorem p10240172799721 : Nat.Prime 10240172799721 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,85334773331])
    ⟨p2,p2,p2,p3,p5,p85334773331,True.intro⟩ (by decide +kernel)

theorem p10240172799743 : Nat.Prime 10240172799743 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,46727,109574473])
    ⟨p2,p46727,p109574473,True.intro⟩ (by decide +kernel)

theorem p10240172799809 : Nat.Prime 10240172799809 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,7,70139,325889])
    ⟨p2,p2,p2,p2,p2,p2,p7,p70139,p325889,True.intro⟩ (by decide +kernel)

theorem p10240172799887 : Nat.Prime 10240172799887 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,101641,50374223])
    ⟨p2,p101641,p50374223,True.intro⟩ (by decide +kernel)

theorem p10240172799917 : Nat.Prime 10240172799917 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,31,82582038709])
    ⟨p2,p2,p31,p82582038709,True.intro⟩ (by decide +kernel)

theorem p10240172799953 : Nat.Prime 10240172799953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,1427,2339,191749])
    ⟨p2,p2,p2,p2,p1427,p2339,p191749,True.intro⟩ (by decide +kernel)

theorem p10240172800003 : Nat.Prime 10240172800003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,19,691,43331441])
    ⟨p2,p3,p3,p19,p691,p43331441,True.intro⟩ (by decide +kernel)

theorem p10240172800043 : Nat.Prime 10240172800043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,3109,56788261])
    ⟨p2,p29,p3109,p56788261,True.intro⟩ (by decide +kernel)

theorem p10240172800051 : Nat.Prime 10240172800051 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,5,23,109,27230881])
    ⟨p2,p3,p5,p5,p23,p109,p27230881,True.intro⟩ (by decide +kernel)

theorem p10240172800171 : Nat.Prime 10240172800171 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,173,1973058343])
    ⟨p2,p3,p5,p173,p1973058343,True.intro⟩ (by decide +kernel)

theorem p10240172800183 : Nat.Prime 10240172800183 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,13,269,18075763])
    ⟨p2,p3,p3,p3,p3,p13,p269,p18075763,True.intro⟩ (by decide +kernel)

theorem p10240172800243 : Nat.Prime 10240172800243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,11,43,515462237])
    ⟨p2,p3,p7,p11,p43,p515462237,True.intro⟩ (by decide +kernel)

theorem p10240172800271 : Nat.Prime 10240172800271 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,7,547,267437263])
    ⟨p2,p5,p7,p547,p267437263,True.intro⟩ (by decide +kernel)

theorem p10240172800307 : Nat.Prime 10240172800307 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,211,25981,49157])
    ⟨p2,p19,p211,p25981,p49157,True.intro⟩ (by decide +kernel)

theorem p10240172800313 : Nat.Prime 10240172800313 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,13,14066171429])
    ⟨p2,p2,p2,p7,p13,p14066171429,True.intro⟩ (by decide +kernel)

theorem p10240172800399 : Nat.Prime 10240172800399 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,189632829637])
    ⟨p2,p3,p3,p3,p189632829637,True.intro⟩ (by decide +kernel)

theorem p10240172800519 : Nat.Prime 10240172800519 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,1706695466753])
    ⟨p2,p3,p1706695466753,True.intro⟩ (by decide +kernel)

theorem p10240172800523 : Nat.Prime 10240172800523 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,7,3391,4799,6421])
    ⟨p2,p7,p7,p3391,p4799,p6421,True.intro⟩ (by decide +kernel)

theorem p10240172800531 : Nat.Prime 10240172800531 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,83,4112519197])
    ⟨p2,p3,p5,p83,p4112519197,True.intro⟩ (by decide +kernel)

theorem p10240172800537 : Nat.Prime 10240172800537 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,7,31,67,29346851])
    ⟨p2,p2,p2,p3,p7,p31,p67,p29346851,True.intro⟩ (by decide +kernel)

theorem p10240172800549 : Nat.Prime 10240172800549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,1019,837436441])
    ⟨p2,p2,p3,p1019,p837436441,True.intro⟩ (by decide +kernel)

theorem p10240172800577 : Nat.Prime 10240172800577 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,33617,4759577])
    ⟨p2,p2,p2,p2,p2,p2,p33617,p4759577,True.intro⟩ (by decide +kernel)

theorem p10240172800601 : Nat.Prime 10240172800601 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,5,86689,590627])
    ⟨p2,p2,p2,p5,p5,p86689,p590627,True.intro⟩ (by decide +kernel)

theorem p10240172800679 : Nat.Prime 10240172800679 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,951647,5380237])
    ⟨p2,p951647,p5380237,True.intro⟩ (by decide +kernel)

theorem p10240173079181 : Nat.Prime 10240173079181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,11,149,433,65587])
    ⟨p2,p2,p5,p11,p11,p149,p433,p65587,True.intro⟩ (by decide +kernel)

theorem p10240173438457 : Nat.Prime 10240173438457 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,13,73,311,1445671])
    ⟨p2,p2,p2,p3,p13,p73,p311,p1445671,True.intro⟩ (by decide +kernel)

theorem p10240173689393 : Nat.Prime 10240173689393 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,19,10321,3263713])
    ⟨p2,p2,p2,p2,p19,p10321,p3263713,True.intro⟩ (by decide +kernel)

theorem p10240173690757 : Nat.Prime 10240173690757 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853347807563])
    ⟨p2,p2,p3,p853347807563,True.intro⟩ (by decide +kernel)

theorem p10240173919193 : Nat.Prime 10240173919193 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,7,53,103,4785289])
    ⟨p2,p2,p2,p7,p7,p53,p103,p4785289,True.intro⟩ (by decide +kernel)

theorem p10240174667509 : Nat.Prime 10240174667509 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,349,28111,86981])
    ⟨p2,p2,p3,p349,p28111,p86981,True.intro⟩ (by decide +kernel)

theorem p10240174973219 : Nat.Prime 10240174973219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120087486609])
    ⟨p2,p5120087486609,True.intro⟩ (by decide +kernel)

theorem p10240175616787 : Nat.Prime 10240175616787 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,82279,6914263])
    ⟨p2,p3,p3,p82279,p6914263,True.intro⟩ (by decide +kernel)

theorem p10240175619787 : Nat.Prime 10240175619787 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,34830529319])
    ⟨p2,p3,p7,p7,p34830529319,True.intro⟩ (by decide +kernel)

theorem p10240175636783 : Nat.Prime 10240175636783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,13,56264701301])
    ⟨p2,p7,p13,p56264701301,True.intro⟩ (by decide +kernel)

theorem p10240176841639 : Nat.Prime 10240176841639 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,269,6344595317])
    ⟨p2,p3,p269,p6344595317,True.intro⟩ (by decide +kernel)

theorem p10240177813223 : Nat.Prime 10240177813223 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,23,4543113493])
    ⟨p2,p7,p7,p23,p4543113493,True.intro⟩ (by decide +kernel)

theorem p10240178167171 : Nat.Prime 10240178167171 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,7,56437,288007])
    ⟨p2,p3,p3,p5,p7,p56437,p288007,True.intro⟩ (by decide +kernel)

theorem p10240182317579 : Nat.Prime 10240182317579 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,79,64811280491])
    ⟨p2,p79,p64811280491,True.intro⟩ (by decide +kernel)

theorem p10240184494019 : Nat.Prime 10240184494019 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120092247009])
    ⟨p2,p5120092247009,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
