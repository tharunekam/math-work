import AdjacentEightKernel
import Adj3200001X3202000P000
import Adj3200001X3202000P004
import Adj3200001X3202000P002
import Adj3200001X3202000P003
import Adj3200001X3202000P005
import Adj3200001X3202000P001
import Adj3200001X3202000P009
import Adj3200001X3202000P007
import Adj3200001X3202000P006

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

theorem p32009 : Nat.Prime 32009 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,4001])
    ⟨p2,p2,p2,p4001,True.intro⟩ (by decide +kernel)

theorem p32027 : Nat.Prime 32027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,67,239])
    ⟨p2,p67,p239,True.intro⟩ (by decide +kernel)

theorem p32141 : Nat.Prime 32141 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1607])
    ⟨p2,p2,p5,p1607,True.intro⟩ (by decide +kernel)

theorem p32159 : Nat.Prime 32159 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,7,2297])
    ⟨p2,p7,p2297,True.intro⟩ (by decide +kernel)

theorem p32327 : Nat.Prime 32327 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,2309])
    ⟨p2,p7,p2309,True.intro⟩ (by decide +kernel)

theorem p32359 : Nat.Prime 32359 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5393])
    ⟨p2,p3,p5393,True.intro⟩ (by decide +kernel)

theorem p32443 : Nat.Prime 32443 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5407])
    ⟨p2,p3,p5407,True.intro⟩ (by decide +kernel)

theorem p32537 : Nat.Prime 32537 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,7,83])
    ⟨p2,p2,p2,p7,p7,p83,True.intro⟩ (by decide +kernel)

theorem p32569 : Nat.Prime 32569 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,23,59])
    ⟨p2,p2,p2,p3,p23,p59,True.intro⟩ (by decide +kernel)

theorem p32573 : Nat.Prime 32573 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,17,479])
    ⟨p2,p2,p17,p479,True.intro⟩ (by decide +kernel)

theorem p33023 : Nat.Prime 33023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,11,19,79])
    ⟨p2,p11,p19,p79,True.intro⟩ (by decide +kernel)

theorem p33083 : Nat.Prime 33083 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,7,17,139])
    ⟨p2,p7,p17,p139,True.intro⟩ (by decide +kernel)

theorem p33349 : Nat.Prime 33349 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,397])
    ⟨p2,p2,p3,p7,p397,True.intro⟩ (by decide +kernel)

theorem p33353 : Nat.Prime 33353 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,11,379])
    ⟨p2,p2,p2,p11,p379,True.intro⟩ (by decide +kernel)

theorem p33409 : Nat.Prime 33409 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,2,2,2,3,3,29])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p29,True.intro⟩ (by decide +kernel)

theorem p33529 : Nat.Prime 33529 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,11,127])
    ⟨p2,p2,p2,p3,p11,p127,True.intro⟩ (by decide +kernel)

theorem p33599 : Nat.Prime 33599 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,107,157])
    ⟨p2,p107,p157,True.intro⟩ (by decide +kernel)

theorem p33679 : Nat.Prime 33679 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,1871])
    ⟨p2,p3,p3,p1871,True.intro⟩ (by decide +kernel)

theorem p33871 : Nat.Prime 33871 :=
  prime_packet (g:=15) (width:=17) (qs:=[2,3,5,1129])
    ⟨p2,p3,p5,p1129,True.intro⟩ (by decide +kernel)

theorem p34061 : Nat.Prime 34061 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,13,131])
    ⟨p2,p2,p5,p13,p131,True.intro⟩ (by decide +kernel)

theorem p34183 : Nat.Prime 34183 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,3,3,211])
    ⟨p2,p3,p3,p3,p3,p211,True.intro⟩ (by decide +kernel)

theorem p34319 : Nat.Prime 34319 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,17159])
    ⟨p2,p17159,True.intro⟩ (by decide +kernel)

theorem p34361 : Nat.Prime 34361 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,859])
    ⟨p2,p2,p2,p5,p859,True.intro⟩ (by decide +kernel)

theorem p34841 : Nat.Prime 34841 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5,13,67])
    ⟨p2,p2,p2,p5,p13,p67,True.intro⟩ (by decide +kernel)

theorem p35023 : Nat.Prime 35023 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,13,449])
    ⟨p2,p3,p13,p449,True.intro⟩ (by decide +kernel)

theorem p35051 : Nat.Prime 35051 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,701])
    ⟨p2,p5,p5,p701,True.intro⟩ (by decide +kernel)

theorem p35117 : Nat.Prime 35117 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8779])
    ⟨p2,p2,p8779,True.intro⟩ (by decide +kernel)

theorem p35251 : Nat.Prime 35251 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,5,5,47])
    ⟨p2,p3,p5,p5,p5,p47,True.intro⟩ (by decide +kernel)

theorem p35419 : Nat.Prime 35419 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5903])
    ⟨p2,p3,p5903,True.intro⟩ (by decide +kernel)

theorem p35543 : Nat.Prime 35543 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,1367])
    ⟨p2,p13,p1367,True.intro⟩ (by decide +kernel)

theorem p35569 : Nat.Prime 35569 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,3,13,19])
    ⟨p2,p2,p2,p2,p3,p3,p13,p19,True.intro⟩ (by decide +kernel)

theorem p35573 : Nat.Prime 35573 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,8893])
    ⟨p2,p2,p8893,True.intro⟩ (by decide +kernel)

theorem p35729 : Nat.Prime 35729 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,7,11,29])
    ⟨p2,p2,p2,p2,p7,p11,p29,True.intro⟩ (by decide +kernel)

theorem p36161 : Nat.Prime 36161 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,5,113])
    ⟨p2,p2,p2,p2,p2,p2,p5,p113,True.intro⟩ (by decide +kernel)

theorem p36457 : Nat.Prime 36457 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,7,7,31])
    ⟨p2,p2,p2,p3,p7,p7,p31,True.intro⟩ (by decide +kernel)

theorem p36479 : Nat.Prime 36479 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,13,23,61])
    ⟨p2,p13,p23,p61,True.intro⟩ (by decide +kernel)

theorem p37021 : Nat.Prime 37021 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,5,617])
    ⟨p2,p2,p3,p5,p617,True.intro⟩ (by decide +kernel)

theorem p37061 : Nat.Prime 37061 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,17,109])
    ⟨p2,p2,p5,p17,p109,True.intro⟩ (by decide +kernel)

theorem p37087 : Nat.Prime 37087 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,883])
    ⟨p2,p3,p7,p883,True.intro⟩ (by decide +kernel)

theorem p37223 : Nat.Prime 37223 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,37,503])
    ⟨p2,p37,p503,True.intro⟩ (by decide +kernel)

theorem p37307 : Nat.Prime 37307 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,23,811])
    ⟨p2,p23,p811,True.intro⟩ (by decide +kernel)

theorem p37511 : Nat.Prime 37511 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,11,11,31])
    ⟨p2,p5,p11,p11,p31,True.intro⟩ (by decide +kernel)

theorem p37699 : Nat.Prime 37699 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,61,103])
    ⟨p2,p3,p61,p103,True.intro⟩ (by decide +kernel)

theorem p37963 : Nat.Prime 37963 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,19,37])
    ⟨p2,p3,p3,p3,p19,p37,True.intro⟩ (by decide +kernel)

theorem p37967 : Nat.Prime 37967 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,41,463])
    ⟨p2,p41,p463,True.intro⟩ (by decide +kernel)

theorem p38119 : Nat.Prime 38119 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6353])
    ⟨p2,p3,p6353,True.intro⟩ (by decide +kernel)

theorem p38177 : Nat.Prime 38177 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1193])
    ⟨p2,p2,p2,p2,p2,p1193,True.intro⟩ (by decide +kernel)

theorem p38219 : Nat.Prime 38219 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,97,197])
    ⟨p2,p97,p197,True.intro⟩ (by decide +kernel)

theorem p38237 : Nat.Prime 38237 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,11,79])
    ⟨p2,p2,p11,p11,p79,True.intro⟩ (by decide +kernel)

theorem p38317 : Nat.Prime 38317 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,31,103])
    ⟨p2,p2,p3,p31,p103,True.intro⟩ (by decide +kernel)

theorem p38729 : Nat.Prime 38729 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,47,103])
    ⟨p2,p2,p2,p47,p103,True.intro⟩ (by decide +kernel)

theorem p38861 : Nat.Prime 38861 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,5,29,67])
    ⟨p2,p2,p5,p29,p67,True.intro⟩ (by decide +kernel)

theorem p38873 : Nat.Prime 38873 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,43,113])
    ⟨p2,p2,p2,p43,p113,True.intro⟩ (by decide +kernel)

theorem p38891 : Nat.Prime 38891 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,3889])
    ⟨p2,p5,p3889,True.intro⟩ (by decide +kernel)

theorem p38917 : Nat.Prime 38917 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,23,47])
    ⟨p2,p2,p3,p3,p23,p47,True.intro⟩ (by decide +kernel)

theorem p38971 : Nat.Prime 38971 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,5,433])
    ⟨p2,p3,p3,p5,p433,True.intro⟩ (by decide +kernel)

theorem p39043 : Nat.Prime 39043 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,3,241])
    ⟨p2,p3,p3,p3,p3,p241,True.intro⟩ (by decide +kernel)

theorem p39047 : Nat.Prime 39047 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,2789])
    ⟨p2,p7,p2789,True.intro⟩ (by decide +kernel)

theorem p39107 : Nat.Prime 39107 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19553])
    ⟨p2,p19553,True.intro⟩ (by decide +kernel)

theorem p39217 : Nat.Prime 39217 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,2,3,19,43])
    ⟨p2,p2,p2,p2,p3,p19,p43,True.intro⟩ (by decide +kernel)

theorem p39439 : Nat.Prime 39439 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,7,313])
    ⟨p2,p3,p3,p7,p313,True.intro⟩ (by decide +kernel)

theorem p39607 : Nat.Prime 39607 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,23,41])
    ⟨p2,p3,p7,p23,p41,True.intro⟩ (by decide +kernel)

theorem p39667 : Nat.Prime 39667 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,601])
    ⟨p2,p3,p11,p601,True.intro⟩ (by decide +kernel)

theorem p39749 : Nat.Prime 39749 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,523])
    ⟨p2,p2,p19,p523,True.intro⟩ (by decide +kernel)

theorem p39791 : Nat.Prime 39791 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,23,173])
    ⟨p2,p5,p23,p173,True.intro⟩ (by decide +kernel)

theorem p39841 : Nat.Prime 39841 :=
  prime_packet (g:=31) (width:=17) (qs:=[2,2,2,2,2,3,5,83])
    ⟨p2,p2,p2,p2,p2,p3,p5,p83,True.intro⟩ (by decide +kernel)

theorem p40037 : Nat.Prime 40037 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10009])
    ⟨p2,p2,p10009,True.intro⟩ (by decide +kernel)

theorem p40193 : Nat.Prime 40193 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,2,2,157])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p157,True.intro⟩ (by decide +kernel)

theorem p40507 : Nat.Prime 40507 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,43,157])
    ⟨p2,p3,p43,p157,True.intro⟩ (by decide +kernel)

theorem p40529 : Nat.Prime 40529 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,17,149])
    ⟨p2,p2,p2,p2,p17,p149,True.intro⟩ (by decide +kernel)

theorem p40543 : Nat.Prime 40543 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,29,233])
    ⟨p2,p3,p29,p233,True.intro⟩ (by decide +kernel)

theorem p40583 : Nat.Prime 40583 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,103,197])
    ⟨p2,p103,p197,True.intro⟩ (by decide +kernel)

theorem p40639 : Nat.Prime 40639 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,13,521])
    ⟨p2,p3,p13,p521,True.intro⟩ (by decide +kernel)

theorem p40801 : Nat.Prime 40801 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,2,2,3,5,5,17])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p17,True.intro⟩ (by decide +kernel)

theorem p40897 : Nat.Prime 40897 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,2,3,3,71])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p71,True.intro⟩ (by decide +kernel)

theorem p41039 : Nat.Prime 41039 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,17,17,71])
    ⟨p2,p17,p17,p71,True.intro⟩ (by decide +kernel)

theorem p41047 : Nat.Prime 41047 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,6841])
    ⟨p2,p3,p6841,True.intro⟩ (by decide +kernel)

theorem p41051 : Nat.Prime 41051 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,821])
    ⟨p2,p5,p5,p821,True.intro⟩ (by decide +kernel)

theorem p41143 : Nat.Prime 41143 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6857])
    ⟨p2,p3,p6857,True.intro⟩ (by decide +kernel)

theorem p41161 : Nat.Prime 41161 :=
  prime_packet (g:=22) (width:=17) (qs:=[2,2,2,3,5,7,7,7])
    ⟨p2,p2,p2,p3,p5,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p41179 : Nat.Prime 41179 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,6863])
    ⟨p2,p3,p6863,True.intro⟩ (by decide +kernel)

theorem p41257 : Nat.Prime 41257 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,3,191])
    ⟨p2,p2,p2,p3,p3,p3,p191,True.intro⟩ (by decide +kernel)

theorem p41269 : Nat.Prime 41269 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,19,181])
    ⟨p2,p2,p3,p19,p181,True.intro⟩ (by decide +kernel)

theorem p41333 : Nat.Prime 41333 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,10333])
    ⟨p2,p2,p10333,True.intro⟩ (by decide +kernel)

theorem p41389 : Nat.Prime 41389 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3449])
    ⟨p2,p2,p3,p3449,True.intro⟩ (by decide +kernel)

theorem p41621 : Nat.Prime 41621 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,2081])
    ⟨p2,p2,p5,p2081,True.intro⟩ (by decide +kernel)

theorem p42089 : Nat.Prime 42089 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5261])
    ⟨p2,p2,p2,p5261,True.intro⟩ (by decide +kernel)

theorem p42131 : Nat.Prime 42131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,11,383])
    ⟨p2,p5,p11,p383,True.intro⟩ (by decide +kernel)

theorem p42223 : Nat.Prime 42223 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,31,227])
    ⟨p2,p3,p31,p227,True.intro⟩ (by decide +kernel)

theorem p42257 : Nat.Prime 42257 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,19,139])
    ⟨p2,p2,p2,p2,p19,p139,True.intro⟩ (by decide +kernel)

theorem p42293 : Nat.Prime 42293 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,97,109])
    ⟨p2,p2,p97,p109,True.intro⟩ (by decide +kernel)

theorem p42359 : Nat.Prime 42359 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,21179])
    ⟨p2,p21179,True.intro⟩ (by decide +kernel)

theorem p42697 : Nat.Prime 42697 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,593])
    ⟨p2,p2,p2,p3,p3,p593,True.intro⟩ (by decide +kernel)

theorem p42821 : Nat.Prime 42821 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,2141])
    ⟨p2,p2,p5,p2141,True.intro⟩ (by decide +kernel)

theorem p42929 : Nat.Prime 42929 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2683])
    ⟨p2,p2,p2,p2,p2683,True.intro⟩ (by decide +kernel)

theorem p43049 : Nat.Prime 43049 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,5381])
    ⟨p2,p2,p2,p5381,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3202000
