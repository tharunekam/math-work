import AdjacentEightKernel
import Adj3200001X3202000P000
import Adj3200001X3202000P002
import Adj3200001X3202000P001
import Adj3200001X3202000P003
import Adj3200001X3202000P007
import Adj3200001X3202000P005
import Adj3200001X3202000P004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3202000

theorem p15887 : Nat.Prime 15887 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,13,47])
    ⟨p2,p13,p13,p47,True.intro⟩ (by decide +kernel)

theorem p15907 : Nat.Prime 15907 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,11,241])
    ⟨p2,p3,p11,p241,True.intro⟩ (by decide +kernel)

theorem p15971 : Nat.Prime 15971 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1597])
    ⟨p2,p5,p1597,True.intro⟩ (by decide +kernel)

theorem p16001 : Nat.Prime 16001 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,5,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p16007 : Nat.Prime 16007 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,53,151])
    ⟨p2,p53,p151,True.intro⟩ (by decide +kernel)

theorem p16033 : Nat.Prime 16033 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,3,167])
    ⟨p2,p2,p2,p2,p2,p3,p167,True.intro⟩ (by decide +kernel)

theorem p16097 : Nat.Prime 16097 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,503])
    ⟨p2,p2,p2,p2,p2,p503,True.intro⟩ (by decide +kernel)

theorem p16231 : Nat.Prime 16231 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,541])
    ⟨p2,p3,p5,p541,True.intro⟩ (by decide +kernel)

theorem p16267 : Nat.Prime 16267 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2711])
    ⟨p2,p3,p2711,True.intro⟩ (by decide +kernel)

theorem p16561 : Nat.Prime 16561 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,3,5,23])
    ⟨p2,p2,p2,p2,p3,p3,p5,p23,True.intro⟩ (by decide +kernel)

theorem p16633 : Nat.Prime 16633 :=
  prime_packet (g:=15) (width:=16) (qs:=[2,2,2,3,3,3,7,11])
    ⟨p2,p2,p2,p3,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p16699 : Nat.Prime 16699 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,11,11,23])
    ⟨p2,p3,p11,p11,p23,True.intro⟩ (by decide +kernel)

theorem p16811 : Nat.Prime 16811 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,41,41])
    ⟨p2,p5,p41,p41,True.intro⟩ (by decide +kernel)

theorem p16829 : Nat.Prime 16829 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,601])
    ⟨p2,p2,p7,p601,True.intro⟩ (by decide +kernel)

theorem p16843 : Nat.Prime 16843 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,401])
    ⟨p2,p3,p7,p401,True.intro⟩ (by decide +kernel)

theorem p16901 : Nat.Prime 16901 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,13,13])
    ⟨p2,p2,p5,p5,p13,p13,True.intro⟩ (by decide +kernel)

theorem p16927 : Nat.Prime 16927 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,7,13,31])
    ⟨p2,p3,p7,p13,p31,True.intro⟩ (by decide +kernel)

theorem p16931 : Nat.Prime 16931 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,1693])
    ⟨p2,p5,p1693,True.intro⟩ (by decide +kernel)

theorem p16943 : Nat.Prime 16943 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,43,197])
    ⟨p2,p43,p197,True.intro⟩ (by decide +kernel)

theorem p17011 : Nat.Prime 17011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,3,3,5,7])
    ⟨p2,p3,p3,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p17027 : Nat.Prime 17027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8513])
    ⟨p2,p8513,True.intro⟩ (by decide +kernel)

theorem p17041 : Nat.Prime 17041 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,3,5,71])
    ⟨p2,p2,p2,p2,p3,p5,p71,True.intro⟩ (by decide +kernel)

theorem p17053 : Nat.Prime 17053 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,29])
    ⟨p2,p2,p3,p7,p7,p29,True.intro⟩ (by decide +kernel)

theorem p17159 : Nat.Prime 17159 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,23,373])
    ⟨p2,p23,p373,True.intro⟩ (by decide +kernel)

theorem p17209 : Nat.Prime 17209 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,2,2,3,3,239])
    ⟨p2,p2,p2,p3,p3,p239,True.intro⟩ (by decide +kernel)

theorem p17327 : Nat.Prime 17327 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,8663])
    ⟨p2,p8663,True.intro⟩ (by decide +kernel)

theorem p17341 : Nat.Prime 17341 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,5,17,17])
    ⟨p2,p2,p3,p5,p17,p17,True.intro⟩ (by decide +kernel)

theorem p17351 : Nat.Prime 17351 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,5,347])
    ⟨p2,p5,p5,p347,True.intro⟩ (by decide +kernel)

theorem p17387 : Nat.Prime 17387 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8693])
    ⟨p2,p8693,True.intro⟩ (by decide +kernel)

theorem p17389 : Nat.Prime 17389 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,3,7,23])
    ⟨p2,p2,p3,p3,p3,p7,p23,True.intro⟩ (by decide +kernel)

theorem p17401 : Nat.Prime 17401 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,5,5,29])
    ⟨p2,p2,p2,p3,p5,p5,p29,True.intro⟩ (by decide +kernel)

theorem p17443 : Nat.Prime 17443 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,17,19])
    ⟨p2,p3,p3,p3,p17,p19,True.intro⟩ (by decide +kernel)

theorem p17471 : Nat.Prime 17471 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,5,1747])
    ⟨p2,p5,p1747,True.intro⟩ (by decide +kernel)

theorem p17483 : Nat.Prime 17483 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,8741])
    ⟨p2,p8741,True.intro⟩ (by decide +kernel)

theorem p17509 : Nat.Prime 17509 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1459])
    ⟨p2,p2,p3,p1459,True.intro⟩ (by decide +kernel)

theorem p17573 : Nat.Prime 17573 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,23,191])
    ⟨p2,p2,p23,p191,True.intro⟩ (by decide +kernel)

theorem p17659 : Nat.Prime 17659 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,109])
    ⟨p2,p3,p3,p3,p3,p109,True.intro⟩ (by decide +kernel)

theorem p17707 : Nat.Prime 17707 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,227])
    ⟨p2,p3,p13,p227,True.intro⟩ (by decide +kernel)

theorem p17761 : Nat.Prime 17761 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,2,2,2,2,3,5,37])
    ⟨p2,p2,p2,p2,p2,p3,p5,p37,True.intro⟩ (by decide +kernel)

theorem p17783 : Nat.Prime 17783 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,523])
    ⟨p2,p17,p523,True.intro⟩ (by decide +kernel)

theorem p17903 : Nat.Prime 17903 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,8951])
    ⟨p2,p8951,True.intro⟩ (by decide +kernel)

theorem p17929 : Nat.Prime 17929 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,3,83])
    ⟨p2,p2,p2,p3,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p17987 : Nat.Prime 17987 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,23,23])
    ⟨p2,p17,p23,p23,True.intro⟩ (by decide +kernel)

theorem p18211 : Nat.Prime 18211 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,5,607])
    ⟨p2,p3,p5,p607,True.intro⟩ (by decide +kernel)

theorem p18311 : Nat.Prime 18311 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,1831])
    ⟨p2,p5,p1831,True.intro⟩ (by decide +kernel)

theorem p18397 : Nat.Prime 18397 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,7,73])
    ⟨p2,p2,p3,p3,p7,p73,True.intro⟩ (by decide +kernel)

theorem p18401 : Nat.Prime 18401 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,5,5,23])
    ⟨p2,p2,p2,p2,p2,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p18439 : Nat.Prime 18439 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,439])
    ⟨p2,p3,p7,p439,True.intro⟩ (by decide +kernel)

theorem p18523 : Nat.Prime 18523 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,7,7,7])
    ⟨p2,p3,p3,p3,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p18553 : Nat.Prime 18553 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,773])
    ⟨p2,p2,p2,p3,p773,True.intro⟩ (by decide +kernel)

theorem p18743 : Nat.Prime 18743 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,9371])
    ⟨p2,p9371,True.intro⟩ (by decide +kernel)

theorem p18787 : Nat.Prime 18787 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,31,101])
    ⟨p2,p3,p31,p101,True.intro⟩ (by decide +kernel)

theorem p19079 : Nat.Prime 19079 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,9539])
    ⟨p2,p9539,True.intro⟩ (by decide +kernel)

theorem p19181 : Nat.Prime 19181 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,7,137])
    ⟨p2,p2,p5,p7,p137,True.intro⟩ (by decide +kernel)

theorem p19211 : Nat.Prime 19211 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,17,113])
    ⟨p2,p5,p17,p113,True.intro⟩ (by decide +kernel)

theorem p19267 : Nat.Prime 19267 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,13,19])
    ⟨p2,p3,p13,p13,p19,True.intro⟩ (by decide +kernel)

theorem p19319 : Nat.Prime 19319 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,13,743])
    ⟨p2,p13,p743,True.intro⟩ (by decide +kernel)

theorem p19421 : Nat.Prime 19421 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,971])
    ⟨p2,p2,p5,p971,True.intro⟩ (by decide +kernel)

theorem p19427 : Nat.Prime 19427 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,883])
    ⟨p2,p11,p883,True.intro⟩ (by decide +kernel)

theorem p19433 : Nat.Prime 19433 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,347])
    ⟨p2,p2,p2,p7,p347,True.intro⟩ (by decide +kernel)

theorem p19471 : Nat.Prime 19471 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,5,11,59])
    ⟨p2,p3,p5,p11,p59,True.intro⟩ (by decide +kernel)

theorem p19477 : Nat.Prime 19477 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,541])
    ⟨p2,p2,p3,p3,p541,True.intro⟩ (by decide +kernel)

theorem p19553 : Nat.Prime 19553 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,13,47])
    ⟨p2,p2,p2,p2,p2,p13,p47,True.intro⟩ (by decide +kernel)

theorem p19697 : Nat.Prime 19697 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1231])
    ⟨p2,p2,p2,p2,p1231,True.intro⟩ (by decide +kernel)

theorem p19717 : Nat.Prime 19717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,31,53])
    ⟨p2,p2,p3,p31,p53,True.intro⟩ (by decide +kernel)

theorem p19759 : Nat.Prime 19759 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,37,89])
    ⟨p2,p3,p37,p89,True.intro⟩ (by decide +kernel)

theorem p19819 : Nat.Prime 19819 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,367])
    ⟨p2,p3,p3,p3,p367,True.intro⟩ (by decide +kernel)

theorem p19867 : Nat.Prime 19867 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,11,43])
    ⟨p2,p3,p7,p11,p43,True.intro⟩ (by decide +kernel)

theorem p20183 : Nat.Prime 20183 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,10091])
    ⟨p2,p10091,True.intro⟩ (by decide +kernel)

theorem p20219 : Nat.Prime 20219 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,919])
    ⟨p2,p11,p919,True.intro⟩ (by decide +kernel)

theorem p20261 : Nat.Prime 20261 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1013])
    ⟨p2,p2,p5,p1013,True.intro⟩ (by decide +kernel)

theorem p20287 : Nat.Prime 20287 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,7,7,23])
    ⟨p2,p3,p3,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p20297 : Nat.Prime 20297 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,43,59])
    ⟨p2,p2,p2,p43,p59,True.intro⟩ (by decide +kernel)

theorem p20353 : Nat.Prime 20353 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,2,2,3,53])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p53,True.intro⟩ (by decide +kernel)

theorem p20359 : Nat.Prime 20359 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,3,3,13,29])
    ⟨p2,p3,p3,p3,p13,p29,True.intro⟩ (by decide +kernel)

theorem p20411 : Nat.Prime 20411 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,13,157])
    ⟨p2,p5,p13,p157,True.intro⟩ (by decide +kernel)

theorem p20477 : Nat.Prime 20477 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5119])
    ⟨p2,p2,p5119,True.intro⟩ (by decide +kernel)

theorem p20507 : Nat.Prime 20507 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10253])
    ⟨p2,p10253,True.intro⟩ (by decide +kernel)

theorem p20521 : Nat.Prime 20521 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,3,5,19])
    ⟨p2,p2,p2,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p20533 : Nat.Prime 20533 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,29,59])
    ⟨p2,p2,p3,p29,p59,True.intro⟩ (by decide +kernel)

theorem p20611 : Nat.Prime 20611 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,229])
    ⟨p2,p3,p3,p5,p229,True.intro⟩ (by decide +kernel)

theorem p20947 : Nat.Prime 20947 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3491])
    ⟨p2,p3,p3491,True.intro⟩ (by decide +kernel)

theorem p21013 : Nat.Prime 21013 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,17,103])
    ⟨p2,p2,p3,p17,p103,True.intro⟩ (by decide +kernel)

theorem p21023 : Nat.Prime 21023 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,23,457])
    ⟨p2,p23,p457,True.intro⟩ (by decide +kernel)

theorem p21089 : Nat.Prime 21089 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,659])
    ⟨p2,p2,p2,p2,p2,p659,True.intro⟩ (by decide +kernel)

theorem p21121 : Nat.Prime 21121 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,2,2,2,2,2,2,3,5,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p11,True.intro⟩ (by decide +kernel)

theorem p21179 : Nat.Prime 21179 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10589])
    ⟨p2,p10589,True.intro⟩ (by decide +kernel)

theorem p21377 : Nat.Prime 21377 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,167])
    ⟨p2,p2,p2,p2,p2,p2,p2,p167,True.intro⟩ (by decide +kernel)

theorem p21481 : Nat.Prime 21481 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,5,179])
    ⟨p2,p2,p2,p3,p5,p179,True.intro⟩ (by decide +kernel)

theorem p21767 : Nat.Prime 21767 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,10883])
    ⟨p2,p10883,True.intro⟩ (by decide +kernel)

theorem p21881 : Nat.Prime 21881 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,547])
    ⟨p2,p2,p2,p5,p547,True.intro⟩ (by decide +kernel)

theorem p21929 : Nat.Prime 21929 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2741])
    ⟨p2,p2,p2,p2741,True.intro⟩ (by decide +kernel)

theorem p22037 : Nat.Prime 22037 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,787])
    ⟨p2,p2,p7,p787,True.intro⟩ (by decide +kernel)

theorem p22067 : Nat.Prime 22067 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,17,59])
    ⟨p2,p11,p17,p59,True.intro⟩ (by decide +kernel)

theorem p22109 : Nat.Prime 22109 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5527])
    ⟨p2,p2,p5527,True.intro⟩ (by decide +kernel)

theorem p22111 : Nat.Prime 22111 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5,11,67])
    ⟨p2,p3,p5,p11,p67,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3202000
