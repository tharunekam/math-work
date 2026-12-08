import AllSquareTriples
import TripleFullP000
import TripleFullP030
import TripleFullP010
import TripleFullP045
import TripleFullP015
import TripleFullP002
import TripleFullP011
import TripleFullP003
import TripleFullP004
import TripleFullP026
import TripleFullP005
import TripleFullP017
import TripleFullP007
import TripleFullP012
import TripleFullP019
import TripleFullP006
import TripleFullP009
import TripleFullP023
import TripleFullP001
import TripleFullP036
import TripleFullP016
import TripleFullP013
import TripleFullP008
import TripleFullP027
import TripleFullP014
import TripleFullP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p266677 : Nat.Prime 266677 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,71,313])
    ⟨p2,p2,p3,p71,p313,True.intro⟩ (by decide +kernel)

theorem p266683 : Nat.Prime 266683 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,13,13,263])
    ⟨p2,p3,p13,p13,p263,True.intro⟩ (by decide +kernel)

theorem p266689 : Nat.Prime 266689 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,2,2,3,3,463])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p463,True.intro⟩ (by decide +kernel)

theorem p266719 : Nat.Prime 266719 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,44453])
    ⟨p2,p3,p44453,True.intro⟩ (by decide +kernel)

theorem p267199 : Nat.Prime 267199 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,44533])
    ⟨p2,p3,p44533,True.intro⟩ (by decide +kernel)

theorem p267671 : Nat.Prime 267671 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,5,13,29,71])
    ⟨p2,p5,p13,p29,p71,True.intro⟩ (by decide +kernel)

theorem p267803 : Nat.Prime 267803 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,293,457])
    ⟨p2,p293,p457,True.intro⟩ (by decide +kernel)

theorem p267887 : Nat.Prime 267887 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,17,7879])
    ⟨p2,p17,p7879,True.intro⟩ (by decide +kernel)

theorem p267899 : Nat.Prime 267899 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,133949])
    ⟨p2,p133949,True.intro⟩ (by decide +kernel)

theorem p267941 : Nat.Prime 267941 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,13397])
    ⟨p2,p2,p5,p13397,True.intro⟩ (by decide +kernel)

theorem p267959 : Nat.Prime 267959 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,133979])
    ⟨p2,p133979,True.intro⟩ (by decide +kernel)

theorem p268123 : Nat.Prime 268123 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,44687])
    ⟨p2,p3,p44687,True.intro⟩ (by decide +kernel)

theorem p268253 : Nat.Prime 268253 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,199,337])
    ⟨p2,p2,p199,p337,True.intro⟩ (by decide +kernel)

theorem p268529 : Nat.Prime 268529 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,13,1291])
    ⟨p2,p2,p2,p2,p13,p1291,True.intro⟩ (by decide +kernel)

theorem p268531 : Nat.Prime 268531 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,8951])
    ⟨p2,p3,p5,p8951,True.intro⟩ (by decide +kernel)

theorem p269579 : Nat.Prime 269579 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,134789])
    ⟨p2,p134789,True.intro⟩ (by decide +kernel)

theorem p269701 : Nat.Prime 269701 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,3,5,5,29,31])
    ⟨p2,p2,p3,p5,p5,p29,p31,True.intro⟩ (by decide +kernel)

theorem p269987 : Nat.Prime 269987 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,61,2213])
    ⟨p2,p61,p2213,True.intro⟩ (by decide +kernel)

theorem p270071 : Nat.Prime 270071 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,113,239])
    ⟨p2,p5,p113,p239,True.intro⟩ (by decide +kernel)

theorem p270229 : Nat.Prime 270229 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,3,7,3217])
    ⟨p2,p2,p3,p7,p3217,True.intro⟩ (by decide +kernel)

theorem p270329 : Nat.Prime 270329 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,33791])
    ⟨p2,p2,p2,p33791,True.intro⟩ (by decide +kernel)

theorem p270443 : Nat.Prime 270443 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,135221])
    ⟨p2,p135221,True.intro⟩ (by decide +kernel)

theorem p270461 : Nat.Prime 270461 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,13523])
    ⟨p2,p2,p5,p13523,True.intro⟩ (by decide +kernel)

theorem p270577 : Nat.Prime 270577 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,3,3,1879])
    ⟨p2,p2,p2,p2,p3,p3,p1879,True.intro⟩ (by decide +kernel)

theorem p270583 : Nat.Prime 270583 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,13,3469])
    ⟨p2,p3,p13,p3469,True.intro⟩ (by decide +kernel)

theorem p270833 : Nat.Prime 270833 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,16927])
    ⟨p2,p2,p2,p2,p16927,True.intro⟩ (by decide +kernel)

theorem p271057 : Nat.Prime 271057 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,5647])
    ⟨p2,p2,p2,p2,p3,p5647,True.intro⟩ (by decide +kernel)

theorem p271393 : Nat.Prime 271393 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,3,11,257])
    ⟨p2,p2,p2,p2,p2,p3,p11,p257,True.intro⟩ (by decide +kernel)

theorem p271517 : Nat.Prime 271517 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,9697])
    ⟨p2,p2,p7,p9697,True.intro⟩ (by decide +kernel)

theorem p271853 : Nat.Prime 271853 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,7,7,19,73])
    ⟨p2,p2,p7,p7,p19,p73,True.intro⟩ (by decide +kernel)

theorem p272201 : Nat.Prime 272201 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,5,1361])
    ⟨p2,p2,p2,p5,p5,p1361,True.intro⟩ (by decide +kernel)

theorem p272249 : Nat.Prime 272249 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,34031])
    ⟨p2,p2,p2,p34031,True.intro⟩ (by decide +kernel)

theorem p272399 : Nat.Prime 272399 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,19457])
    ⟨p2,p7,p19457,True.intro⟩ (by decide +kernel)

theorem p272717 : Nat.Prime 272717 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,29,2351])
    ⟨p2,p2,p29,p2351,True.intro⟩ (by decide +kernel)

theorem p273359 : Nat.Prime 273359 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,31,4409])
    ⟨p2,p31,p4409,True.intro⟩ (by decide +kernel)

theorem p273457 : Nat.Prime 273457 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,2,2,2,3,3,3,3,211])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p211,True.intro⟩ (by decide +kernel)

theorem p273709 : Nat.Prime 273709 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,7603])
    ⟨p2,p2,p3,p3,p7603,True.intro⟩ (by decide +kernel)

theorem p273913 : Nat.Prime 273913 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,101,113])
    ⟨p2,p2,p2,p3,p101,p113,True.intro⟩ (by decide +kernel)

theorem p274147 : Nat.Prime 274147 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,45691])
    ⟨p2,p3,p45691,True.intro⟩ (by decide +kernel)

theorem p274163 : Nat.Prime 274163 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,19583])
    ⟨p2,p7,p19583,True.intro⟩ (by decide +kernel)

theorem p274271 : Nat.Prime 274271 :=
  prime_packet (g:=14) (width:=20) (qs:=[2,5,27427])
    ⟨p2,p5,p27427,True.intro⟩ (by decide +kernel)

theorem p274357 : Nat.Prime 274357 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,3,7621])
    ⟨p2,p2,p3,p3,p7621,True.intro⟩ (by decide +kernel)

theorem p274361 : Nat.Prime 274361 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,2,5,19,19,19])
    ⟨p2,p2,p2,p5,p19,p19,p19,True.intro⟩ (by decide +kernel)

theorem p274583 : Nat.Prime 274583 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,11,1783])
    ⟨p2,p7,p11,p1783,True.intro⟩ (by decide +kernel)

theorem p274609 : Nat.Prime 274609 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,3,3,1907])
    ⟨p2,p2,p2,p2,p3,p3,p1907,True.intro⟩ (by decide +kernel)

theorem p274867 : Nat.Prime 274867 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,61,751])
    ⟨p2,p3,p61,p751,True.intro⟩ (by decide +kernel)

theorem p274943 : Nat.Prime 274943 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,23,43,139])
    ⟨p2,p23,p43,p139,True.intro⟩ (by decide +kernel)

theorem p275207 : Nat.Prime 275207 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,37,3719])
    ⟨p2,p37,p3719,True.intro⟩ (by decide +kernel)

theorem p275453 : Nat.Prime 275453 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,68863])
    ⟨p2,p2,p68863,True.intro⟩ (by decide +kernel)

theorem p275503 : Nat.Prime 275503 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,17,37,73])
    ⟨p2,p3,p17,p37,p73,True.intro⟩ (by decide +kernel)

theorem p275531 : Nat.Prime 275531 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,59,467])
    ⟨p2,p5,p59,p467,True.intro⟩ (by decide +kernel)

theorem p275827 : Nat.Prime 275827 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,45971])
    ⟨p2,p3,p45971,True.intro⟩ (by decide +kernel)

theorem p275923 : Nat.Prime 275923 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,15329])
    ⟨p2,p3,p3,p15329,True.intro⟩ (by decide +kernel)

theorem p275929 : Nat.Prime 275929 :=
  prime_packet (g:=21) (width:=20) (qs:=[2,2,2,3,11497])
    ⟨p2,p2,p2,p3,p11497,True.intro⟩ (by decide +kernel)

theorem p276043 : Nat.Prime 276043 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,13,3539])
    ⟨p2,p3,p13,p3539,True.intro⟩ (by decide +kernel)

theorem p276049 : Nat.Prime 276049 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,2,3,3,3,3,3,71])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p3,p71,True.intro⟩ (by decide +kernel)

theorem p276187 : Nat.Prime 276187 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,191,241])
    ⟨p2,p3,p191,p241,True.intro⟩ (by decide +kernel)

theorem p276293 : Nat.Prime 276293 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,69073])
    ⟨p2,p2,p69073,True.intro⟩ (by decide +kernel)

theorem p276449 : Nat.Prime 276449 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,53,163])
    ⟨p2,p2,p2,p2,p2,p53,p163,True.intro⟩ (by decide +kernel)

theorem p276517 : Nat.Prime 276517 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,7681])
    ⟨p2,p2,p3,p3,p7681,True.intro⟩ (by decide +kernel)

theorem p276629 : Nat.Prime 276629 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,11,6287])
    ⟨p2,p2,p11,p6287,True.intro⟩ (by decide +kernel)

theorem p276953 : Nat.Prime 276953 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,13,2663])
    ⟨p2,p2,p2,p13,p2663,True.intro⟩ (by decide +kernel)

theorem p277231 : Nat.Prime 277231 :=
  prime_packet (g:=12) (width:=20) (qs:=[2,3,5,9241])
    ⟨p2,p3,p5,p9241,True.intro⟩ (by decide +kernel)

theorem p277639 : Nat.Prime 277639 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,46273])
    ⟨p2,p3,p46273,True.intro⟩ (by decide +kernel)

theorem p277751 : Nat.Prime 277751 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,5,5,5,11,101])
    ⟨p2,p5,p5,p5,p11,p101,True.intro⟩ (by decide +kernel)

theorem p278191 : Nat.Prime 278191 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,5,11,281])
    ⟨p2,p3,p3,p5,p11,p281,True.intro⟩ (by decide +kernel)

theorem p278329 : Nat.Prime 278329 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,2,2,3,11597])
    ⟨p2,p2,p2,p3,p11597,True.intro⟩ (by decide +kernel)

theorem p278543 : Nat.Prime 278543 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,11,1151])
    ⟨p2,p11,p11,p1151,True.intro⟩ (by decide +kernel)

theorem p278849 : Nat.Prime 278849 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,4357])
    ⟨p2,p2,p2,p2,p2,p2,p4357,True.intro⟩ (by decide +kernel)

theorem p279221 : Nat.Prime 279221 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,5,23,607])
    ⟨p2,p2,p5,p23,p607,True.intro⟩ (by decide +kernel)

theorem p279451 : Nat.Prime 279451 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,3,3,5,5,23])
    ⟨p2,p3,p3,p3,p3,p3,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p279571 : Nat.Prime 279571 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,9319])
    ⟨p2,p3,p5,p9319,True.intro⟩ (by decide +kernel)

theorem p279619 : Nat.Prime 279619 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,29,1607])
    ⟨p2,p3,p29,p1607,True.intro⟩ (by decide +kernel)

theorem p279731 : Nat.Prime 279731 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,11,2543])
    ⟨p2,p5,p11,p2543,True.intro⟩ (by decide +kernel)

theorem p280013 : Nat.Prime 280013 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,70003])
    ⟨p2,p2,p70003,True.intro⟩ (by decide +kernel)

theorem p280097 : Nat.Prime 280097 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,8753])
    ⟨p2,p2,p2,p2,p2,p8753,True.intro⟩ (by decide +kernel)

theorem p280099 : Nat.Prime 280099 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,3,7,13,19])
    ⟨p2,p3,p3,p3,p3,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p280187 : Nat.Prime 280187 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,23,6091])
    ⟨p2,p23,p6091,True.intro⟩ (by decide +kernel)

theorem p280223 : Nat.Prime 280223 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,140111])
    ⟨p2,p140111,True.intro⟩ (by decide +kernel)

theorem p280409 : Nat.Prime 280409 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,35051])
    ⟨p2,p2,p2,p35051,True.intro⟩ (by decide +kernel)

theorem p280487 : Nat.Prime 280487 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,59,2377])
    ⟨p2,p59,p2377,True.intro⟩ (by decide +kernel)

theorem p280771 : Nat.Prime 280771 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,7,7,191])
    ⟨p2,p3,p5,p7,p7,p191,True.intro⟩ (by decide +kernel)

theorem p280859 : Nat.Prime 280859 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,19,19,389])
    ⟨p2,p19,p19,p389,True.intro⟩ (by decide +kernel)

theorem p280963 : Nat.Prime 280963 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,11,11,43])
    ⟨p2,p3,p3,p3,p11,p11,p43,True.intro⟩ (by decide +kernel)

theorem p281023 : Nat.Prime 281023 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,7,6691])
    ⟨p2,p3,p7,p6691,True.intro⟩ (by decide +kernel)

theorem p281579 : Nat.Prime 281579 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,12799])
    ⟨p2,p11,p12799,True.intro⟩ (by decide +kernel)

theorem p281683 : Nat.Prime 281683 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,15649])
    ⟨p2,p3,p3,p15649,True.intro⟩ (by decide +kernel)

theorem p282413 : Nat.Prime 282413 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,13,5431])
    ⟨p2,p2,p13,p5431,True.intro⟩ (by decide +kernel)

theorem p282773 : Nat.Prime 282773 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,10099])
    ⟨p2,p2,p7,p10099,True.intro⟩ (by decide +kernel)

theorem p283001 : Nat.Prime 283001 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,5,5,283])
    ⟨p2,p2,p2,p5,p5,p5,p283,True.intro⟩ (by decide +kernel)

theorem p283099 : Nat.Prime 283099 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,29,1627])
    ⟨p2,p3,p29,p1627,True.intro⟩ (by decide +kernel)

theorem p283117 : Nat.Prime 283117 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,23593])
    ⟨p2,p2,p3,p23593,True.intro⟩ (by decide +kernel)

theorem p283159 : Nat.Prime 283159 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,3,15731])
    ⟨p2,p3,p3,p15731,True.intro⟩ (by decide +kernel)

theorem p283163 : Nat.Prime 283163 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,61,211])
    ⟨p2,p11,p61,p211,True.intro⟩ (by decide +kernel)

theorem p283193 : Nat.Prime 283193 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,7,13,389])
    ⟨p2,p2,p2,p7,p13,p389,True.intro⟩ (by decide +kernel)

theorem p283289 : Nat.Prime 283289 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,17,2083])
    ⟨p2,p2,p2,p17,p2083,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
