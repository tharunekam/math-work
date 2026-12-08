import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP015
import TripleFullP006
import TripleFullP002
import TripleFullP004
import TripleFullP009
import TripleFullP016
import TripleFullP003

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p27581 : Nat.Prime 27581 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,7,197])
    ⟨p2,p2,p5,p7,p197,True.intro⟩ (by decide +kernel)

theorem p27611 : Nat.Prime 27611 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,11,251])
    ⟨p2,p5,p11,p251,True.intro⟩ (by decide +kernel)

theorem p27749 : Nat.Prime 27749 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,7,991])
    ⟨p2,p2,p7,p991,True.intro⟩ (by decide +kernel)

theorem p27751 : Nat.Prime 27751 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,5,5,37])
    ⟨p2,p3,p5,p5,p5,p37,True.intro⟩ (by decide +kernel)

theorem p27763 : Nat.Prime 27763 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,7,661])
    ⟨p2,p3,p7,p661,True.intro⟩ (by decide +kernel)

theorem p27767 : Nat.Prime 27767 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,13883])
    ⟨p2,p13883,True.intro⟩ (by decide +kernel)

theorem p27773 : Nat.Prime 27773 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,53,131])
    ⟨p2,p2,p53,p131,True.intro⟩ (by decide +kernel)

theorem p27779 : Nat.Prime 27779 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,17,19,43])
    ⟨p2,p17,p19,p43,True.intro⟩ (by decide +kernel)

theorem p27793 : Nat.Prime 27793 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,193])
    ⟨p2,p2,p2,p2,p3,p3,p193,True.intro⟩ (by decide +kernel)

theorem p27803 : Nat.Prime 27803 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13901])
    ⟨p2,p13901,True.intro⟩ (by decide +kernel)

theorem p27809 : Nat.Prime 27809 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,11,79])
    ⟨p2,p2,p2,p2,p2,p11,p79,True.intro⟩ (by decide +kernel)

theorem p27823 : Nat.Prime 27823 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,4637])
    ⟨p2,p3,p4637,True.intro⟩ (by decide +kernel)

theorem p27827 : Nat.Prime 27827 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,13913])
    ⟨p2,p13913,True.intro⟩ (by decide +kernel)

theorem p27847 : Nat.Prime 27847 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,3,3,7,13,17])
    ⟨p2,p3,p3,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p27893 : Nat.Prime 27893 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,19,367])
    ⟨p2,p2,p19,p367,True.intro⟩ (by decide +kernel)

theorem p27901 : Nat.Prime 27901 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,5,5,31])
    ⟨p2,p2,p3,p3,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p27917 : Nat.Prime 27917 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,997])
    ⟨p2,p2,p7,p997,True.intro⟩ (by decide +kernel)

theorem p27919 : Nat.Prime 27919 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,3,11,47])
    ⟨p2,p3,p3,p3,p11,p47,True.intro⟩ (by decide +kernel)

theorem p27953 : Nat.Prime 27953 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1747])
    ⟨p2,p2,p2,p2,p1747,True.intro⟩ (by decide +kernel)

theorem p28019 : Nat.Prime 28019 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,14009])
    ⟨p2,p14009,True.intro⟩ (by decide +kernel)

theorem p28027 : Nat.Prime 28027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,3,173])
    ⟨p2,p3,p3,p3,p3,p173,True.intro⟩ (by decide +kernel)

theorem p28031 : Nat.Prime 28031 :=
  prime_packet (g:=19) (width:=16) (qs:=[2,5,2803])
    ⟨p2,p5,p2803,True.intro⟩ (by decide +kernel)

theorem p28051 : Nat.Prime 28051 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,5,11,17])
    ⟨p2,p3,p5,p5,p11,p17,True.intro⟩ (by decide +kernel)

theorem p28087 : Nat.Prime 28087 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,31,151])
    ⟨p2,p3,p31,p151,True.intro⟩ (by decide +kernel)

theorem p28111 : Nat.Prime 28111 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,937])
    ⟨p2,p3,p5,p937,True.intro⟩ (by decide +kernel)

theorem p28123 : Nat.Prime 28123 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,43,109])
    ⟨p2,p3,p43,p109,True.intro⟩ (by decide +kernel)

theorem p28201 : Nat.Prime 28201 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,5,5,47])
    ⟨p2,p2,p2,p3,p5,p5,p47,True.intro⟩ (by decide +kernel)

theorem p28211 : Nat.Prime 28211 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,7,13,31])
    ⟨p2,p5,p7,p13,p31,True.intro⟩ (by decide +kernel)

theorem p28219 : Nat.Prime 28219 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,4703])
    ⟨p2,p3,p4703,True.intro⟩ (by decide +kernel)

theorem p28229 : Nat.Prime 28229 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7057])
    ⟨p2,p2,p7057,True.intro⟩ (by decide +kernel)

theorem p28277 : Nat.Prime 28277 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7069])
    ⟨p2,p2,p7069,True.intro⟩ (by decide +kernel)

theorem p28279 : Nat.Prime 28279 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1571])
    ⟨p2,p3,p3,p1571,True.intro⟩ (by decide +kernel)

theorem p28283 : Nat.Prime 28283 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,79,179])
    ⟨p2,p79,p179,True.intro⟩ (by decide +kernel)

theorem p28297 : Nat.Prime 28297 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,3,3,131])
    ⟨p2,p2,p2,p3,p3,p3,p131,True.intro⟩ (by decide +kernel)

theorem p28307 : Nat.Prime 28307 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,14153])
    ⟨p2,p14153,True.intro⟩ (by decide +kernel)

theorem p28393 : Nat.Prime 28393 :=
  prime_packet (g:=15) (width:=16) (qs:=[2,2,2,3,7,13,13])
    ⟨p2,p2,p2,p3,p7,p13,p13,True.intro⟩ (by decide +kernel)

theorem p28403 : Nat.Prime 28403 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11,1291])
    ⟨p2,p11,p1291,True.intro⟩ (by decide +kernel)

theorem p28411 : Nat.Prime 28411 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,947])
    ⟨p2,p3,p5,p947,True.intro⟩ (by decide +kernel)

theorem p28499 : Nat.Prime 28499 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,14249])
    ⟨p2,p14249,True.intro⟩ (by decide +kernel)

theorem p28549 : Nat.Prime 28549 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,13,61])
    ⟨p2,p2,p3,p3,p13,p61,True.intro⟩ (by decide +kernel)

theorem p28571 : Nat.Prime 28571 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,2857])
    ⟨p2,p5,p2857,True.intro⟩ (by decide +kernel)

theorem p28603 : Nat.Prime 28603 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,7,227])
    ⟨p2,p3,p3,p7,p227,True.intro⟩ (by decide +kernel)

theorem p28607 : Nat.Prime 28607 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,14303])
    ⟨p2,p14303,True.intro⟩ (by decide +kernel)

theorem p28619 : Nat.Prime 28619 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,41,349])
    ⟨p2,p41,p349,True.intro⟩ (by decide +kernel)

theorem p28621 : Nat.Prime 28621 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,3,3,3,5,53])
    ⟨p2,p2,p3,p3,p3,p5,p53,True.intro⟩ (by decide +kernel)

theorem p28661 : Nat.Prime 28661 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1433])
    ⟨p2,p2,p5,p1433,True.intro⟩ (by decide +kernel)

theorem p28669 : Nat.Prime 28669 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,2389])
    ⟨p2,p2,p3,p2389,True.intro⟩ (by decide +kernel)

theorem p28723 : Nat.Prime 28723 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,4787])
    ⟨p2,p3,p4787,True.intro⟩ (by decide +kernel)

theorem p28751 : Nat.Prime 28751 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,5,5,5,5,23])
    ⟨p2,p5,p5,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p28753 : Nat.Prime 28753 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,2,3,599])
    ⟨p2,p2,p2,p2,p3,p599,True.intro⟩ (by decide +kernel)

theorem p28771 : Nat.Prime 28771 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,7,137])
    ⟨p2,p3,p5,p7,p137,True.intro⟩ (by decide +kernel)

theorem p28789 : Nat.Prime 28789 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,2399])
    ⟨p2,p2,p3,p2399,True.intro⟩ (by decide +kernel)

theorem p28793 : Nat.Prime 28793 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,59,61])
    ⟨p2,p2,p2,p59,p61,True.intro⟩ (by decide +kernel)

theorem p28807 : Nat.Prime 28807 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,4801])
    ⟨p2,p3,p4801,True.intro⟩ (by decide +kernel)

theorem p28813 : Nat.Prime 28813 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,7,7,7])
    ⟨p2,p2,p3,p7,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p28817 : Nat.Prime 28817 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1801])
    ⟨p2,p2,p2,p2,p1801,True.intro⟩ (by decide +kernel)

theorem p28843 : Nat.Prime 28843 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,11,19,23])
    ⟨p2,p3,p11,p19,p23,True.intro⟩ (by decide +kernel)

theorem p28859 : Nat.Prime 28859 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,47,307])
    ⟨p2,p47,p307,True.intro⟩ (by decide +kernel)

theorem p28867 : Nat.Prime 28867 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,17,283])
    ⟨p2,p3,p17,p283,True.intro⟩ (by decide +kernel)

theorem p28879 : Nat.Prime 28879 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,4813])
    ⟨p2,p3,p4813,True.intro⟩ (by decide +kernel)

theorem p28909 : Nat.Prime 28909 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,11,73])
    ⟨p2,p2,p3,p3,p11,p73,True.intro⟩ (by decide +kernel)

theorem p28921 : Nat.Prime 28921 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,5,241])
    ⟨p2,p2,p2,p3,p5,p241,True.intro⟩ (by decide +kernel)

theorem p28927 : Nat.Prime 28927 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,1607])
    ⟨p2,p3,p3,p1607,True.intro⟩ (by decide +kernel)

theorem p28979 : Nat.Prime 28979 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,14489])
    ⟨p2,p14489,True.intro⟩ (by decide +kernel)

theorem p29017 : Nat.Prime 29017 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,3,13,31])
    ⟨p2,p2,p2,p3,p3,p13,p31,True.intro⟩ (by decide +kernel)

theorem p29021 : Nat.Prime 29021 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1451])
    ⟨p2,p2,p5,p1451,True.intro⟩ (by decide +kernel)

theorem p29027 : Nat.Prime 29027 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,23,631])
    ⟨p2,p23,p631,True.intro⟩ (by decide +kernel)

theorem p29033 : Nat.Prime 29033 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,19,191])
    ⟨p2,p2,p2,p19,p191,True.intro⟩ (by decide +kernel)

theorem p29101 : Nat.Prime 29101 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,5,97])
    ⟨p2,p2,p3,p5,p5,p97,True.intro⟩ (by decide +kernel)

theorem p29153 : Nat.Prime 29153 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,911])
    ⟨p2,p2,p2,p2,p2,p911,True.intro⟩ (by decide +kernel)

theorem p29207 : Nat.Prime 29207 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,17,859])
    ⟨p2,p17,p859,True.intro⟩ (by decide +kernel)

theorem p29209 : Nat.Prime 29209 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,1217])
    ⟨p2,p2,p2,p3,p1217,True.intro⟩ (by decide +kernel)

theorem p29221 : Nat.Prime 29221 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,487])
    ⟨p2,p2,p3,p5,p487,True.intro⟩ (by decide +kernel)

theorem p29231 : Nat.Prime 29231 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,5,37,79])
    ⟨p2,p5,p37,p79,True.intro⟩ (by decide +kernel)

theorem p29251 : Nat.Prime 29251 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,5,5,13])
    ⟨p2,p3,p3,p5,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p29269 : Nat.Prime 29269 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,3,271])
    ⟨p2,p2,p3,p3,p3,p271,True.intro⟩ (by decide +kernel)

theorem p29287 : Nat.Prime 29287 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,1627])
    ⟨p2,p3,p3,p1627,True.intro⟩ (by decide +kernel)

theorem p29303 : Nat.Prime 29303 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,7,7,13,23])
    ⟨p2,p7,p7,p13,p23,True.intro⟩ (by decide +kernel)

theorem p29311 : Nat.Prime 29311 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,977])
    ⟨p2,p3,p5,p977,True.intro⟩ (by decide +kernel)

theorem p29327 : Nat.Prime 29327 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11,31,43])
    ⟨p2,p11,p31,p43,True.intro⟩ (by decide +kernel)

theorem p29333 : Nat.Prime 29333 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7333])
    ⟨p2,p2,p7333,True.intro⟩ (by decide +kernel)

theorem p29389 : Nat.Prime 29389 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,31,79])
    ⟨p2,p2,p3,p31,p79,True.intro⟩ (by decide +kernel)

theorem p29401 : Nat.Prime 29401 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,5,5,7,7])
    ⟨p2,p2,p2,p3,p5,p5,p7,p7,True.intro⟩ (by decide +kernel)

theorem p29411 : Nat.Prime 29411 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,17,173])
    ⟨p2,p5,p17,p173,True.intro⟩ (by decide +kernel)

theorem p29443 : Nat.Prime 29443 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,701])
    ⟨p2,p3,p7,p701,True.intro⟩ (by decide +kernel)

theorem p29453 : Nat.Prime 29453 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,37,199])
    ⟨p2,p2,p37,p199,True.intro⟩ (by decide +kernel)

theorem p29501 : Nat.Prime 29501 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,5,59])
    ⟨p2,p2,p5,p5,p5,p59,True.intro⟩ (by decide +kernel)

theorem p29531 : Nat.Prime 29531 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,2953])
    ⟨p2,p5,p2953,True.intro⟩ (by decide +kernel)

theorem p29569 : Nat.Prime 29569 :=
  prime_packet (g:=17) (width:=16) (qs:=[2,2,2,2,2,2,2,3,7,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p29573 : Nat.Prime 29573 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7393])
    ⟨p2,p2,p7393,True.intro⟩ (by decide +kernel)

theorem p29599 : Nat.Prime 29599 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,3,4933])
    ⟨p2,p3,p4933,True.intro⟩ (by decide +kernel)

theorem p29629 : Nat.Prime 29629 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,3,3,823])
    ⟨p2,p2,p3,p3,p823,True.intro⟩ (by decide +kernel)

theorem p29641 : Nat.Prime 29641 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,5,13,19])
    ⟨p2,p2,p2,p3,p5,p13,p19,True.intro⟩ (by decide +kernel)

theorem p29663 : Nat.Prime 29663 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,14831])
    ⟨p2,p14831,True.intro⟩ (by decide +kernel)

theorem p29741 : Nat.Prime 29741 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1487])
    ⟨p2,p2,p5,p1487,True.intro⟩ (by decide +kernel)

theorem p29837 : Nat.Prime 29837 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7459])
    ⟨p2,p2,p7459,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
