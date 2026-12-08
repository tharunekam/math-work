import AllSquareTriples
import TripleFullP000
import TripleFullP032
import TripleFullP001
import TripleFullP028
import TripleFullP039
import TripleFullP043
import TripleFullP004
import TripleFullP059
import TripleFullP012
import TripleFullP062
import TripleFullP006
import TripleFullP002
import TripleFullP003
import TripleFullP013
import TripleFullP011
import TripleFullP076
import TripleFullP077
import TripleFullP010
import TripleFullP005
import TripleFullP016
import TripleFullP047
import TripleFullP065
import TripleFullP035
import TripleFullP024
import TripleFullP058
import TripleFullP018
import TripleFullP066
import TripleFullP008
import TripleFullP017
import TripleFullP015
import TripleFullP050
import TripleFullP034
import TripleFullP019
import TripleFullP014
import TripleFullP025
import TripleFullP007
import TripleFullP060
import TripleFullP042

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p4172029 : Nat.Prime 4172029 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,7,49667])
    ⟨p2,p2,p3,p7,p49667,True.intro⟩ (by decide +kernel)

theorem p4172953 : Nat.Prime 4172953 :=
  prime_packet (g:=15) (width:=23) (qs:=[2,2,2,3,7,59,421])
    ⟨p2,p2,p2,p3,p7,p59,p421,True.intro⟩ (by decide +kernel)

theorem p4173023 : Nat.Prime 4173023 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,7,347,859])
    ⟨p2,p7,p347,p859,True.intro⟩ (by decide +kernel)

theorem p4180789 : Nat.Prime 4180789 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,3,38711])
    ⟨p2,p2,p3,p3,p3,p38711,True.intro⟩ (by decide +kernel)

theorem p4184977 : Nat.Prime 4184977 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,2,3,87187])
    ⟨p2,p2,p2,p2,p3,p87187,True.intro⟩ (by decide +kernel)

theorem p4199653 : Nat.Prime 4199653 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,3,3,116657])
    ⟨p2,p2,p3,p3,p116657,True.intro⟩ (by decide +kernel)

theorem p4206529 : Nat.Prime 4206529 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2,2,2,2,2,3,3,67,109])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p67,p109,True.intro⟩ (by decide +kernel)

theorem p4210043 : Nat.Prime 4210043 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,709,2969])
    ⟨p2,p709,p2969,True.intro⟩ (by decide +kernel)

theorem p4211591 : Nat.Prime 4211591 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,5,421159])
    ⟨p2,p5,p421159,True.intro⟩ (by decide +kernel)

theorem p4221311 : Nat.Prime 4221311 :=
  prime_packet (g:=17) (width:=24) (qs:=[2,5,43,9817])
    ⟨p2,p5,p43,p9817,True.intro⟩ (by decide +kernel)

theorem p4231769 : Nat.Prime 4231769 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,528971])
    ⟨p2,p2,p2,p528971,True.intro⟩ (by decide +kernel)

theorem p4233001 : Nat.Prime 4233001 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,2,2,3,5,5,5,17,83])
    ⟨p2,p2,p2,p3,p5,p5,p5,p17,p83,True.intro⟩ (by decide +kernel)

theorem p4242839 : Nat.Prime 4242839 :=
  prime_packet (g:=19) (width:=24) (qs:=[2,421,5039])
    ⟨p2,p421,p5039,True.intro⟩ (by decide +kernel)

theorem p4245511 : Nat.Prime 4245511 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,5,47,3011])
    ⟨p2,p3,p5,p47,p3011,True.intro⟩ (by decide +kernel)

theorem p4247081 : Nat.Prime 4247081 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,5,89,1193])
    ⟨p2,p2,p2,p5,p89,p1193,True.intro⟩ (by decide +kernel)

theorem p4251397 : Nat.Prime 4251397 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,277,1279])
    ⟨p2,p2,p3,p277,p1279,True.intro⟩ (by decide +kernel)

theorem p4268261 : Nat.Prime 4268261 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,5,101,2113])
    ⟨p2,p2,p5,p101,p2113,True.intro⟩ (by decide +kernel)

theorem p4299739 : Nat.Prime 4299739 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,19,37717])
    ⟨p2,p3,p19,p37717,True.intro⟩ (by decide +kernel)

theorem p4300801 : Nat.Prime 4300801 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,5,7])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p4300957 : Nat.Prime 4300957 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,11,10861])
    ⟨p2,p2,p3,p3,p11,p10861,True.intro⟩ (by decide +kernel)

theorem p4302439 : Nat.Prime 4302439 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,7,89,1151])
    ⟨p2,p3,p7,p89,p1151,True.intro⟩ (by decide +kernel)

theorem p4302481 : Nat.Prime 4302481 :=
  prime_packet (g:=29) (width:=24) (qs:=[2,2,2,2,3,5,7,13,197])
    ⟨p2,p2,p2,p2,p3,p5,p7,p13,p197,True.intro⟩ (by decide +kernel)

theorem p4306447 : Nat.Prime 4306447 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,3,3,3,3,8861])
    ⟨p2,p3,p3,p3,p3,p3,p8861,True.intro⟩ (by decide +kernel)

theorem p4308097 : Nat.Prime 4308097 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,2,2,2,2,2,3,13,863])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p13,p863,True.intro⟩ (by decide +kernel)

theorem p4309079 : Nat.Prime 4309079 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,2154539])
    ⟨p2,p2154539,True.intro⟩ (by decide +kernel)

theorem p4317263 : Nat.Prime 4317263 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2158631])
    ⟨p2,p2158631,True.intro⟩ (by decide +kernel)

theorem p4324861 : Nat.Prime 4324861 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,2,3,3,3,5,8009])
    ⟨p2,p2,p3,p3,p3,p5,p8009,True.intro⟩ (by decide +kernel)

theorem p4326407 : Nat.Prime 4326407 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,7,7,131,337])
    ⟨p2,p7,p7,p131,p337,True.intro⟩ (by decide +kernel)

theorem p4327201 : Nat.Prime 4327201 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,2,2,2,2,3,3,5,5,601])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p5,p601,True.intro⟩ (by decide +kernel)

theorem p4329697 : Nat.Prime 4329697 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,2,2,2,2,3,7,17,379])
    ⟨p2,p2,p2,p2,p2,p3,p7,p17,p379,True.intro⟩ (by decide +kernel)

theorem p4335823 : Nat.Prime 4335823 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,3,23,3491])
    ⟨p2,p3,p3,p3,p23,p3491,True.intro⟩ (by decide +kernel)

theorem p4338449 : Nat.Prime 4338449 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,263,1031])
    ⟨p2,p2,p2,p2,p263,p1031,True.intro⟩ (by decide +kernel)

theorem p4350901 : Nat.Prime 4350901 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,5,5,14503])
    ⟨p2,p2,p3,p5,p5,p14503,True.intro⟩ (by decide +kernel)

theorem p4362653 : Nat.Prime 4362653 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,7,155809])
    ⟨p2,p2,p7,p155809,True.intro⟩ (by decide +kernel)

theorem p4363267 : Nat.Prime 4363267 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,727211])
    ⟨p2,p3,p727211,True.intro⟩ (by decide +kernel)

theorem p4366289 : Nat.Prime 4366289 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,31,8803])
    ⟨p2,p2,p2,p2,p31,p8803,True.intro⟩ (by decide +kernel)

theorem p4366627 : Nat.Prime 4366627 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,11,66161])
    ⟨p2,p3,p11,p66161,True.intro⟩ (by decide +kernel)

theorem p4381999 : Nat.Prime 4381999 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,41,47,379])
    ⟨p2,p3,p41,p47,p379,True.intro⟩ (by decide +kernel)

theorem p4386247 : Nat.Prime 4386247 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,3,731041])
    ⟨p2,p3,p731041,True.intro⟩ (by decide +kernel)

theorem p4386869 : Nat.Prime 4386869 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,37,29641])
    ⟨p2,p2,p37,p29641,True.intro⟩ (by decide +kernel)

theorem p4403279 : Nat.Prime 4403279 :=
  prime_packet (g:=11) (width:=24) (qs:=[2,11,71,2819])
    ⟨p2,p11,p71,p2819,True.intro⟩ (by decide +kernel)

theorem p4408093 : Nat.Prime 4408093 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,13,9419])
    ⟨p2,p2,p3,p3,p13,p9419,True.intro⟩ (by decide +kernel)

theorem p4410911 : Nat.Prime 4410911 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,7,61,1033])
    ⟨p2,p5,p7,p61,p1033,True.intro⟩ (by decide +kernel)

theorem p4412533 : Nat.Prime 4412533 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,367711])
    ⟨p2,p2,p3,p367711,True.intro⟩ (by decide +kernel)

theorem p4417421 : Nat.Prime 4417421 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,5,7,139,227])
    ⟨p2,p2,p5,p7,p139,p227,True.intro⟩ (by decide +kernel)

theorem p4425709 : Nat.Prime 4425709 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,7,19,47,59])
    ⟨p2,p2,p3,p7,p19,p47,p59,True.intro⟩ (by decide +kernel)

theorem p4434949 : Nat.Prime 4434949 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,7,17599])
    ⟨p2,p2,p3,p3,p7,p17599,True.intro⟩ (by decide +kernel)

theorem p4438283 : Nat.Prime 4438283 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2219141])
    ⟨p2,p2219141,True.intro⟩ (by decide +kernel)

theorem p4442401 : Nat.Prime 4442401 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2,2,2,2,3,3,5,5,617])
    ⟨p2,p2,p2,p2,p2,p3,p3,p5,p5,p617,True.intro⟩ (by decide +kernel)

theorem p4447483 : Nat.Prime 4447483 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,13,19,3001])
    ⟨p2,p3,p13,p19,p3001,True.intro⟩ (by decide +kernel)

theorem p4463729 : Nat.Prime 4463729 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,2,2,2,227,1229])
    ⟨p2,p2,p2,p2,p227,p1229,True.intro⟩ (by decide +kernel)

theorem p4480783 : Nat.Prime 4480783 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,746797])
    ⟨p2,p3,p746797,True.intro⟩ (by decide +kernel)

theorem p4486637 : Nat.Prime 4486637 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,7,7,11,2081])
    ⟨p2,p2,p7,p7,p11,p2081,True.intro⟩ (by decide +kernel)

theorem p4488167 : Nat.Prime 4488167 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,337,6659])
    ⟨p2,p337,p6659,True.intro⟩ (by decide +kernel)

theorem p4497641 : Nat.Prime 4497641 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,5,7,16063])
    ⟨p2,p2,p2,p5,p7,p16063,True.intro⟩ (by decide +kernel)

theorem p4498873 : Nat.Prime 4498873 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,7,61,439])
    ⟨p2,p2,p2,p3,p7,p61,p439,True.intro⟩ (by decide +kernel)

theorem p4500553 : Nat.Prime 4500553 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,7,7,43,89])
    ⟨p2,p2,p2,p3,p7,p7,p43,p89,True.intro⟩ (by decide +kernel)

theorem p4516051 : Nat.Prime 4516051 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,5,5,7,11,17,23])
    ⟨p2,p3,p5,p5,p7,p11,p17,p23,True.intro⟩ (by decide +kernel)

theorem p4518691 : Nat.Prime 4518691 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,5,11,13693])
    ⟨p2,p3,p5,p11,p13693,True.intro⟩ (by decide +kernel)

theorem p4519843 : Nat.Prime 4519843 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,753307])
    ⟨p2,p3,p753307,True.intro⟩ (by decide +kernel)

theorem p4526363 : Nat.Prime 4526363 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,59,89,431])
    ⟨p2,p59,p89,p431,True.intro⟩ (by decide +kernel)

theorem p4531987 : Nat.Prime 4531987 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,73,3449])
    ⟨p2,p3,p3,p73,p3449,True.intro⟩ (by decide +kernel)

theorem p4532923 : Nat.Prime 4532923 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,3,3,3,3109])
    ⟨p2,p3,p3,p3,p3,p3,p3,p3109,True.intro⟩ (by decide +kernel)

theorem p4536781 : Nat.Prime 4536781 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,5,83,911])
    ⟨p2,p2,p3,p5,p83,p911,True.intro⟩ (by decide +kernel)

theorem p4545181 : Nat.Prime 4545181 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,3,5,19,443])
    ⟨p2,p2,p3,p3,p3,p5,p19,p443,True.intro⟩ (by decide +kernel)

theorem p4550701 : Nat.Prime 4550701 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,5,5,7,11,197])
    ⟨p2,p2,p3,p5,p5,p7,p11,p197,True.intro⟩ (by decide +kernel)

theorem p4550879 : Nat.Prime 4550879 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,2275439])
    ⟨p2,p2275439,True.intro⟩ (by decide +kernel)

theorem p4561727 : Nat.Prime 4561727 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,13,47,3733])
    ⟨p2,p13,p47,p3733,True.intro⟩ (by decide +kernel)

theorem p4563337 : Nat.Prime 4563337 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,2,2,3,107,1777])
    ⟨p2,p2,p2,p3,p107,p1777,True.intro⟩ (by decide +kernel)

theorem p4570877 : Nat.Prime 4570877 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,139,8221])
    ⟨p2,p2,p139,p8221,True.intro⟩ (by decide +kernel)

theorem p4580117 : Nat.Prime 4580117 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,113,10133])
    ⟨p2,p2,p113,p10133,True.intro⟩ (by decide +kernel)

theorem p4581331 : Nat.Prime 4581331 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,5,13,17,691])
    ⟨p2,p3,p5,p13,p17,p691,True.intro⟩ (by decide +kernel)

theorem p4584361 : Nat.Prime 4584361 :=
  prime_packet (g:=14) (width:=24) (qs:=[2,2,2,3,5,11,23,151])
    ⟨p2,p2,p2,p3,p5,p11,p23,p151,True.intro⟩ (by decide +kernel)

theorem p4597751 : Nat.Prime 4597751 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,5,5,53,347])
    ⟨p2,p5,p5,p5,p53,p347,True.intro⟩ (by decide +kernel)

theorem p4600331 : Nat.Prime 4600331 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,5,7,65719])
    ⟨p2,p5,p7,p65719,True.intro⟩ (by decide +kernel)

theorem p4608587 : Nat.Prime 4608587 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,1319,1747])
    ⟨p2,p1319,p1747,True.intro⟩ (by decide +kernel)

theorem p4611631 : Nat.Prime 4611631 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,5,347,443])
    ⟨p2,p3,p5,p347,p443,True.intro⟩ (by decide +kernel)

theorem p4614901 : Nat.Prime 4614901 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,3,5,5,15383])
    ⟨p2,p2,p3,p5,p5,p15383,True.intro⟩ (by decide +kernel)

theorem p4624343 : Nat.Prime 4624343 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,383,6037])
    ⟨p2,p383,p6037,True.intro⟩ (by decide +kernel)

theorem p4630583 : Nat.Prime 4630583 :=
  prime_packet (g:=10) (width:=24) (qs:=[2,11,210481])
    ⟨p2,p11,p210481,True.intro⟩ (by decide +kernel)

theorem p4647469 : Nat.Prime 4647469 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,7,61,907])
    ⟨p2,p2,p3,p7,p61,p907,True.intro⟩ (by decide +kernel)

theorem p4658321 : Nat.Prime 4658321 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,2,2,2,5,58229])
    ⟨p2,p2,p2,p2,p5,p58229,True.intro⟩ (by decide +kernel)

theorem p4658917 : Nat.Prime 4658917 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,223,1741])
    ⟨p2,p2,p3,p223,p1741,True.intro⟩ (by decide +kernel)

theorem p4662919 : Nat.Prime 4662919 :=
  prime_packet (g:=6) (width:=24) (qs:=[2,3,3,13,19927])
    ⟨p2,p3,p3,p13,p19927,True.intro⟩ (by decide +kernel)

theorem p4670203 : Nat.Prime 4670203 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,47,16561])
    ⟨p2,p3,p47,p16561,True.intro⟩ (by decide +kernel)

theorem p4678031 : Nat.Prime 4678031 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,5,7,7,9547])
    ⟨p2,p5,p7,p7,p9547,True.intro⟩ (by decide +kernel)

theorem p4681507 : Nat.Prime 4681507 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,61,12791])
    ⟨p2,p3,p61,p12791,True.intro⟩ (by decide +kernel)

theorem p4683493 : Nat.Prime 4683493 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,3,3,11,11827])
    ⟨p2,p2,p3,p3,p11,p11827,True.intro⟩ (by decide +kernel)

theorem p4699951 : Nat.Prime 4699951 :=
  prime_packet (g:=7) (width:=24) (qs:=[2,3,5,5,31333])
    ⟨p2,p3,p5,p5,p31333,True.intro⟩ (by decide +kernel)

theorem p4704643 : Nat.Prime 4704643 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,3,3,3,3,113,257])
    ⟨p2,p3,p3,p3,p3,p113,p257,True.intro⟩ (by decide +kernel)

theorem p4705219 : Nat.Prime 4705219 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,3,7,107,349])
    ⟨p2,p3,p3,p7,p107,p349,True.intro⟩ (by decide +kernel)

theorem p4707533 : Nat.Prime 4707533 :=
  prime_packet (g:=2) (width:=24) (qs:=[2,2,233,5051])
    ⟨p2,p2,p233,p5051,True.intro⟩ (by decide +kernel)

theorem p4708871 : Nat.Prime 4708871 :=
  prime_packet (g:=13) (width:=24) (qs:=[2,5,470887])
    ⟨p2,p5,p470887,True.intro⟩ (by decide +kernel)

theorem p4709807 : Nat.Prime 4709807 :=
  prime_packet (g:=5) (width:=24) (qs:=[2,1231,1913])
    ⟨p2,p1231,p1913,True.intro⟩ (by decide +kernel)

theorem p4709839 : Nat.Prime 4709839 :=
  prime_packet (g:=3) (width:=24) (qs:=[2,3,7,112139])
    ⟨p2,p3,p7,p112139,True.intro⟩ (by decide +kernel)

theorem p4710289 : Nat.Prime 4710289 :=
  prime_packet (g:=14) (width:=24) (qs:=[2,2,2,2,3,11,11,811])
    ⟨p2,p2,p2,p2,p3,p11,p11,p811,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
