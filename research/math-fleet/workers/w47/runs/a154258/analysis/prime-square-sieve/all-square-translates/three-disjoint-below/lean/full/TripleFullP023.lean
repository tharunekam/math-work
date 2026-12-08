import AllSquareTriples
import TripleFullP000
import TripleFullP014
import TripleFullP008
import TripleFullP003
import TripleFullP001
import TripleFullP002
import TripleFullP015
import TripleFullP006
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p25583 : Nat.Prime 25583 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,12791])
    ⟨p2,p12791,True.intro⟩ (by decide +kernel)

theorem p25589 : Nat.Prime 25589 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6397])
    ⟨p2,p2,p6397,True.intro⟩ (by decide +kernel)

theorem p25601 : Nat.Prime 25601 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,2,2,2,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p5,True.intro⟩ (by decide +kernel)

theorem p25609 : Nat.Prime 25609 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,11,97])
    ⟨p2,p2,p2,p3,p11,p97,True.intro⟩ (by decide +kernel)

theorem p25643 : Nat.Prime 25643 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,12821])
    ⟨p2,p12821,True.intro⟩ (by decide +kernel)

theorem p25667 : Nat.Prime 25667 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,41,313])
    ⟨p2,p41,p313,True.intro⟩ (by decide +kernel)

theorem p25679 : Nat.Prime 25679 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,37,347])
    ⟨p2,p37,p347,True.intro⟩ (by decide +kernel)

theorem p25717 : Nat.Prime 25717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,2143])
    ⟨p2,p2,p3,p2143,True.intro⟩ (by decide +kernel)

theorem p25741 : Nat.Prime 25741 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,5,11,13])
    ⟨p2,p2,p3,p3,p5,p11,p13,True.intro⟩ (by decide +kernel)

theorem p25759 : Nat.Prime 25759 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,3,53])
    ⟨p2,p3,p3,p3,p3,p3,p53,True.intro⟩ (by decide +kernel)

theorem p25799 : Nat.Prime 25799 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,12899])
    ⟨p2,p12899,True.intro⟩ (by decide +kernel)

theorem p25819 : Nat.Prime 25819 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,331])
    ⟨p2,p3,p13,p331,True.intro⟩ (by decide +kernel)

theorem p25841 : Nat.Prime 25841 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,5,17,19])
    ⟨p2,p2,p2,p2,p5,p17,p19,True.intro⟩ (by decide +kernel)

theorem p25849 : Nat.Prime 25849 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,359])
    ⟨p2,p2,p2,p3,p3,p359,True.intro⟩ (by decide +kernel)

theorem p25867 : Nat.Prime 25867 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,479])
    ⟨p2,p3,p3,p3,p479,True.intro⟩ (by decide +kernel)

theorem p25889 : Nat.Prime 25889 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,809])
    ⟨p2,p2,p2,p2,p2,p809,True.intro⟩ (by decide +kernel)

theorem p25903 : Nat.Prime 25903 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,1439])
    ⟨p2,p3,p3,p1439,True.intro⟩ (by decide +kernel)

theorem p25931 : Nat.Prime 25931 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,2593])
    ⟨p2,p5,p2593,True.intro⟩ (by decide +kernel)

theorem p25939 : Nat.Prime 25939 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,11,131])
    ⟨p2,p3,p3,p11,p131,True.intro⟩ (by decide +kernel)

theorem p25951 : Nat.Prime 25951 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,5,173])
    ⟨p2,p3,p5,p5,p173,True.intro⟩ (by decide +kernel)

theorem p25981 : Nat.Prime 25981 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,3,5,433])
    ⟨p2,p2,p3,p5,p433,True.intro⟩ (by decide +kernel)

theorem p25997 : Nat.Prime 25997 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,67,97])
    ⟨p2,p2,p67,p97,True.intro⟩ (by decide +kernel)

theorem p26003 : Nat.Prime 26003 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13001])
    ⟨p2,p13001,True.intro⟩ (by decide +kernel)

theorem p26017 : Nat.Prime 26017 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,3,271])
    ⟨p2,p2,p2,p2,p2,p3,p271,True.intro⟩ (by decide +kernel)

theorem p26021 : Nat.Prime 26021 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1301])
    ⟨p2,p2,p5,p1301,True.intro⟩ (by decide +kernel)

theorem p26029 : Nat.Prime 26029 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,3,241])
    ⟨p2,p2,p3,p3,p3,p241,True.intro⟩ (by decide +kernel)

theorem p26041 : Nat.Prime 26041 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,5,7,31])
    ⟨p2,p2,p2,p3,p5,p7,p31,True.intro⟩ (by decide +kernel)

theorem p26111 : Nat.Prime 26111 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,7,373])
    ⟨p2,p5,p7,p373,True.intro⟩ (by decide +kernel)

theorem p26141 : Nat.Prime 26141 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1307])
    ⟨p2,p2,p5,p1307,True.intro⟩ (by decide +kernel)

theorem p26153 : Nat.Prime 26153 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,7,467])
    ⟨p2,p2,p2,p7,p467,True.intro⟩ (by decide +kernel)

theorem p26177 : Nat.Prime 26177 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,409])
    ⟨p2,p2,p2,p2,p2,p2,p409,True.intro⟩ (by decide +kernel)

theorem p26183 : Nat.Prime 26183 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13,19,53])
    ⟨p2,p13,p19,p53,True.intro⟩ (by decide +kernel)

theorem p26189 : Nat.Prime 26189 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6547])
    ⟨p2,p2,p6547,True.intro⟩ (by decide +kernel)

theorem p26209 : Nat.Prime 26209 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,3,3,7,13])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p13,True.intro⟩ (by decide +kernel)

theorem p26227 : Nat.Prime 26227 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,31,47])
    ⟨p2,p3,p3,p31,p47,True.intro⟩ (by decide +kernel)

theorem p26237 : Nat.Prime 26237 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,937])
    ⟨p2,p2,p7,p937,True.intro⟩ (by decide +kernel)

theorem p26261 : Nat.Prime 26261 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,13,101])
    ⟨p2,p2,p5,p13,p101,True.intro⟩ (by decide +kernel)

theorem p26293 : Nat.Prime 26293 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,7,313])
    ⟨p2,p2,p3,p7,p313,True.intro⟩ (by decide +kernel)

theorem p26309 : Nat.Prime 26309 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6577])
    ⟨p2,p2,p6577,True.intro⟩ (by decide +kernel)

theorem p26347 : Nat.Prime 26347 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,4391])
    ⟨p2,p3,p4391,True.intro⟩ (by decide +kernel)

theorem p26371 : Nat.Prime 26371 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,293])
    ⟨p2,p3,p3,p5,p293,True.intro⟩ (by decide +kernel)

theorem p26393 : Nat.Prime 26393 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3299])
    ⟨p2,p2,p2,p3299,True.intro⟩ (by decide +kernel)

theorem p26399 : Nat.Prime 26399 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,67,197])
    ⟨p2,p67,p197,True.intro⟩ (by decide +kernel)

theorem p26407 : Nat.Prime 26407 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,3,3,163])
    ⟨p2,p3,p3,p3,p3,p163,True.intro⟩ (by decide +kernel)

theorem p26501 : Nat.Prime 26501 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,5,53])
    ⟨p2,p2,p5,p5,p5,p53,True.intro⟩ (by decide +kernel)

theorem p26513 : Nat.Prime 26513 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1657])
    ⟨p2,p2,p2,p2,p1657,True.intro⟩ (by decide +kernel)

theorem p26573 : Nat.Prime 26573 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,13,73])
    ⟨p2,p2,p7,p13,p73,True.intro⟩ (by decide +kernel)

theorem p26633 : Nat.Prime 26633 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3329])
    ⟨p2,p2,p2,p3329,True.intro⟩ (by decide +kernel)

theorem p26669 : Nat.Prime 26669 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,59,113])
    ⟨p2,p2,p59,p113,True.intro⟩ (by decide +kernel)

theorem p26681 : Nat.Prime 26681 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,5,23,29])
    ⟨p2,p2,p2,p5,p23,p29,True.intro⟩ (by decide +kernel)

theorem p26683 : Nat.Prime 26683 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,4447])
    ⟨p2,p3,p4447,True.intro⟩ (by decide +kernel)

theorem p26699 : Nat.Prime 26699 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,1907])
    ⟨p2,p7,p1907,True.intro⟩ (by decide +kernel)

theorem p26713 : Nat.Prime 26713 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,3,7,53])
    ⟨p2,p2,p2,p3,p3,p7,p53,True.intro⟩ (by decide +kernel)

theorem p26723 : Nat.Prime 26723 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,31,431])
    ⟨p2,p31,p431,True.intro⟩ (by decide +kernel)

theorem p26729 : Nat.Prime 26729 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,13,257])
    ⟨p2,p2,p2,p13,p257,True.intro⟩ (by decide +kernel)

theorem p26731 : Nat.Prime 26731 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,3,3,5,11])
    ⟨p2,p3,p3,p3,p3,p3,p5,p11,True.intro⟩ (by decide +kernel)

theorem p26777 : Nat.Prime 26777 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,3347])
    ⟨p2,p2,p2,p3347,True.intro⟩ (by decide +kernel)

theorem p26801 : Nat.Prime 26801 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,5,5,67])
    ⟨p2,p2,p2,p2,p5,p5,p67,True.intro⟩ (by decide +kernel)

theorem p26813 : Nat.Prime 26813 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,6703])
    ⟨p2,p2,p6703,True.intro⟩ (by decide +kernel)

theorem p26821 : Nat.Prime 26821 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,5,149])
    ⟨p2,p2,p3,p3,p5,p149,True.intro⟩ (by decide +kernel)

theorem p26833 : Nat.Prime 26833 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,13,43])
    ⟨p2,p2,p2,p2,p3,p13,p43,True.intro⟩ (by decide +kernel)

theorem p26839 : Nat.Prime 26839 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,7,71])
    ⟨p2,p3,p3,p3,p7,p71,True.intro⟩ (by decide +kernel)

theorem p26849 : Nat.Prime 26849 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,839])
    ⟨p2,p2,p2,p2,p2,p839,True.intro⟩ (by decide +kernel)

theorem p26861 : Nat.Prime 26861 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,17,79])
    ⟨p2,p2,p5,p17,p79,True.intro⟩ (by decide +kernel)

theorem p26879 : Nat.Prime 26879 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,89,151])
    ⟨p2,p89,p151,True.intro⟩ (by decide +kernel)

theorem p26881 : Nat.Prime 26881 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,2,2,2,2,2,3,5,7])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p26893 : Nat.Prime 26893 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,3,3,3,83])
    ⟨p2,p2,p3,p3,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p26947 : Nat.Prime 26947 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,499])
    ⟨p2,p3,p3,p3,p499,True.intro⟩ (by decide +kernel)

theorem p26951 : Nat.Prime 26951 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,5,7,7,11])
    ⟨p2,p5,p5,p7,p7,p11,True.intro⟩ (by decide +kernel)

theorem p26981 : Nat.Prime 26981 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,5,19,71])
    ⟨p2,p2,p5,p19,p71,True.intro⟩ (by decide +kernel)

theorem p26987 : Nat.Prime 26987 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,103,131])
    ⟨p2,p103,p131,True.intro⟩ (by decide +kernel)

theorem p26993 : Nat.Prime 26993 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,7,241])
    ⟨p2,p2,p2,p2,p7,p241,True.intro⟩ (by decide +kernel)

theorem p27011 : Nat.Prime 27011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,37,73])
    ⟨p2,p5,p37,p73,True.intro⟩ (by decide +kernel)

theorem p27031 : Nat.Prime 27031 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,5,17,53])
    ⟨p2,p3,p5,p17,p53,True.intro⟩ (by decide +kernel)

theorem p27061 : Nat.Prime 27061 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,11,41])
    ⟨p2,p2,p3,p5,p11,p41,True.intro⟩ (by decide +kernel)

theorem p27091 : Nat.Prime 27091 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,7,43])
    ⟨p2,p3,p3,p5,p7,p43,True.intro⟩ (by decide +kernel)

theorem p27107 : Nat.Prime 27107 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13553])
    ⟨p2,p13553,True.intro⟩ (by decide +kernel)

theorem p27127 : Nat.Prime 27127 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,11,137])
    ⟨p2,p3,p3,p11,p137,True.intro⟩ (by decide +kernel)

theorem p27143 : Nat.Prime 27143 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,41,331])
    ⟨p2,p41,p331,True.intro⟩ (by decide +kernel)

theorem p27211 : Nat.Prime 27211 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,3,5,907])
    ⟨p2,p3,p5,p907,True.intro⟩ (by decide +kernel)

theorem p27271 : Nat.Prime 27271 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,3,5,101])
    ⟨p2,p3,p3,p3,p5,p101,True.intro⟩ (by decide +kernel)

theorem p27277 : Nat.Prime 27277 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,2273])
    ⟨p2,p2,p3,p2273,True.intro⟩ (by decide +kernel)

theorem p27281 : Nat.Prime 27281 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,2,2,5,11,31])
    ⟨p2,p2,p2,p2,p5,p11,p31,True.intro⟩ (by decide +kernel)

theorem p27283 : Nat.Prime 27283 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,4547])
    ⟨p2,p3,p4547,True.intro⟩ (by decide +kernel)

theorem p27299 : Nat.Prime 27299 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13649])
    ⟨p2,p13649,True.intro⟩ (by decide +kernel)

theorem p27329 : Nat.Prime 27329 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,7,61])
    ⟨p2,p2,p2,p2,p2,p2,p7,p61,True.intro⟩ (by decide +kernel)

theorem p27337 : Nat.Prime 27337 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,17,67])
    ⟨p2,p2,p2,p3,p17,p67,True.intro⟩ (by decide +kernel)

theorem p27397 : Nat.Prime 27397 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,761])
    ⟨p2,p2,p3,p3,p761,True.intro⟩ (by decide +kernel)

theorem p27427 : Nat.Prime 27427 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,7,653])
    ⟨p2,p3,p7,p653,True.intro⟩ (by decide +kernel)

theorem p27431 : Nat.Prime 27431 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,5,13,211])
    ⟨p2,p5,p13,p211,True.intro⟩ (by decide +kernel)

theorem p27449 : Nat.Prime 27449 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,47,73])
    ⟨p2,p2,p2,p47,p73,True.intro⟩ (by decide +kernel)

theorem p27457 : Nat.Prime 27457 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,2,2,3,11,13])
    ⟨p2,p2,p2,p2,p2,p2,p3,p11,p13,True.intro⟩ (by decide +kernel)

theorem p27481 : Nat.Prime 27481 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,5,229])
    ⟨p2,p2,p2,p3,p5,p229,True.intro⟩ (by decide +kernel)

theorem p27529 : Nat.Prime 27529 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,31,37])
    ⟨p2,p2,p2,p3,p31,p37,True.intro⟩ (by decide +kernel)

theorem p27539 : Nat.Prime 27539 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,7,7,281])
    ⟨p2,p7,p7,p281,True.intro⟩ (by decide +kernel)

theorem p27541 : Nat.Prime 27541 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,2,3,3,3,3,5,17])
    ⟨p2,p2,p3,p3,p3,p3,p5,p17,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
