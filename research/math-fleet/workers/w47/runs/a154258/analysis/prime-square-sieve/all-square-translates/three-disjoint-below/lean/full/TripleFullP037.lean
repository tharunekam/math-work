import AllSquareTriples
import TripleFullP000
import TripleFullP009
import TripleFullP014
import TripleFullP001
import TripleFullP019
import TripleFullP004
import TripleFullP007
import TripleFullP011
import TripleFullP002
import TripleFullP028
import TripleFullP005
import TripleFullP003
import TripleFullP010
import TripleFullP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p73039 : Nat.Prime 73039 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,37,47])
    ⟨p2,p3,p7,p37,p47,True.intro⟩ (by decide +kernel)

theorem p73063 : Nat.Prime 73063 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,11,41])
    ⟨p2,p3,p3,p3,p3,p11,p41,True.intro⟩ (by decide +kernel)

theorem p73121 : Nat.Prime 73121 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,5,457])
    ⟨p2,p2,p2,p2,p2,p5,p457,True.intro⟩ (by decide +kernel)

theorem p73141 : Nat.Prime 73141 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,3,5,23,53])
    ⟨p2,p2,p3,p5,p23,p53,True.intro⟩ (by decide +kernel)

theorem p73331 : Nat.Prime 73331 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7333])
    ⟨p2,p5,p7333,True.intro⟩ (by decide +kernel)

theorem p73363 : Nat.Prime 73363 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,12227])
    ⟨p2,p3,p12227,True.intro⟩ (by decide +kernel)

theorem p73369 : Nat.Prime 73369 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,3,1019])
    ⟨p2,p2,p2,p3,p3,p1019,True.intro⟩ (by decide +kernel)

theorem p73387 : Nat.Prime 73387 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,3,3,151])
    ⟨p2,p3,p3,p3,p3,p3,p151,True.intro⟩ (by decide +kernel)

theorem p73709 : Nat.Prime 73709 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,18427])
    ⟨p2,p2,p18427,True.intro⟩ (by decide +kernel)

theorem p73721 : Nat.Prime 73721 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,5,19,97])
    ⟨p2,p2,p2,p5,p19,p97,True.intro⟩ (by decide +kernel)

theorem p73939 : Nat.Prime 73939 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,12323])
    ⟨p2,p3,p12323,True.intro⟩ (by decide +kernel)

theorem p73943 : Nat.Prime 73943 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,3361])
    ⟨p2,p11,p3361,True.intro⟩ (by decide +kernel)

theorem p74017 : Nat.Prime 74017 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,3,3,257])
    ⟨p2,p2,p2,p2,p2,p3,p3,p257,True.intro⟩ (by decide +kernel)

theorem p74159 : Nat.Prime 74159 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,7,5297])
    ⟨p2,p7,p5297,True.intro⟩ (by decide +kernel)

theorem p74189 : Nat.Prime 74189 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17,1091])
    ⟨p2,p2,p17,p1091,True.intro⟩ (by decide +kernel)

theorem p74297 : Nat.Prime 74297 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,37,251])
    ⟨p2,p2,p2,p37,p251,True.intro⟩ (by decide +kernel)

theorem p74383 : Nat.Prime 74383 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,7,7,11,23])
    ⟨p2,p3,p7,p7,p11,p23,True.intro⟩ (by decide +kernel)

theorem p74411 : Nat.Prime 74411 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7,1063])
    ⟨p2,p5,p7,p1063,True.intro⟩ (by decide +kernel)

theorem p74449 : Nat.Prime 74449 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,3,3,11,47])
    ⟨p2,p2,p2,p2,p3,p3,p11,p47,True.intro⟩ (by decide +kernel)

theorem p74471 : Nat.Prime 74471 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,5,11,677])
    ⟨p2,p5,p11,p677,True.intro⟩ (by decide +kernel)

theorem p74489 : Nat.Prime 74489 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,9311])
    ⟨p2,p2,p2,p9311,True.intro⟩ (by decide +kernel)

theorem p74551 : Nat.Prime 74551 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,5,5,7,71])
    ⟨p2,p3,p5,p5,p7,p71,True.intro⟩ (by decide +kernel)

theorem p74587 : Nat.Prime 74587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,31,401])
    ⟨p2,p3,p31,p401,True.intro⟩ (by decide +kernel)

theorem p74699 : Nat.Prime 74699 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,13,13,17])
    ⟨p2,p13,p13,p13,p17,True.intro⟩ (by decide +kernel)

theorem p74771 : Nat.Prime 74771 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7477])
    ⟨p2,p5,p7477,True.intro⟩ (by decide +kernel)

theorem p74831 : Nat.Prime 74831 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,1069])
    ⟨p2,p5,p7,p1069,True.intro⟩ (by decide +kernel)

theorem p74843 : Nat.Prime 74843 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,23,1627])
    ⟨p2,p23,p1627,True.intro⟩ (by decide +kernel)

theorem p74873 : Nat.Prime 74873 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,7,191])
    ⟨p2,p2,p2,p7,p7,p191,True.intro⟩ (by decide +kernel)

theorem p75041 : Nat.Prime 75041 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,5,7,67])
    ⟨p2,p2,p2,p2,p2,p5,p7,p67,True.intro⟩ (by decide +kernel)

theorem p75211 : Nat.Prime 75211 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,23,109])
    ⟨p2,p3,p5,p23,p109,True.intro⟩ (by decide +kernel)

theorem p75217 : Nat.Prime 75217 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,1567])
    ⟨p2,p2,p2,p2,p3,p1567,True.intro⟩ (by decide +kernel)

theorem p75227 : Nat.Prime 75227 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,29,1297])
    ⟨p2,p29,p1297,True.intro⟩ (by decide +kernel)

theorem p75329 : Nat.Prime 75329 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,11,107])
    ⟨p2,p2,p2,p2,p2,p2,p11,p107,True.intro⟩ (by decide +kernel)

theorem p75367 : Nat.Prime 75367 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,53,79])
    ⟨p2,p3,p3,p53,p79,True.intro⟩ (by decide +kernel)

theorem p75377 : Nat.Prime 75377 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7,673])
    ⟨p2,p2,p2,p2,p7,p673,True.intro⟩ (by decide +kernel)

theorem p75401 : Nat.Prime 75401 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,5,13,29])
    ⟨p2,p2,p2,p5,p5,p13,p29,True.intro⟩ (by decide +kernel)

theorem p75403 : Nat.Prime 75403 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,59,71])
    ⟨p2,p3,p3,p59,p71,True.intro⟩ (by decide +kernel)

theorem p75407 : Nat.Prime 75407 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,37,1019])
    ⟨p2,p37,p1019,True.intro⟩ (by decide +kernel)

theorem p75521 : Nat.Prime 75521 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,2,5,59])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p59,True.intro⟩ (by decide +kernel)

theorem p75611 : Nat.Prime 75611 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7561])
    ⟨p2,p5,p7561,True.intro⟩ (by decide +kernel)

theorem p75617 : Nat.Prime 75617 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,17,139])
    ⟨p2,p2,p2,p2,p2,p17,p139,True.intro⟩ (by decide +kernel)

theorem p75653 : Nat.Prime 75653 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,18913])
    ⟨p2,p2,p18913,True.intro⟩ (by decide +kernel)

theorem p75721 : Nat.Prime 75721 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,5,631])
    ⟨p2,p2,p2,p3,p5,p631,True.intro⟩ (by decide +kernel)

theorem p75833 : Nat.Prime 75833 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,9479])
    ⟨p2,p2,p2,p9479,True.intro⟩ (by decide +kernel)

theorem p75853 : Nat.Prime 75853 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,3,7,7,43])
    ⟨p2,p2,p3,p3,p7,p7,p43,True.intro⟩ (by decide +kernel)

theorem p75869 : Nat.Prime 75869 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,1459])
    ⟨p2,p2,p13,p1459,True.intro⟩ (by decide +kernel)

theorem p75913 : Nat.Prime 75913 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3163])
    ⟨p2,p2,p2,p3,p3163,True.intro⟩ (by decide +kernel)

theorem p76003 : Nat.Prime 76003 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,53,239])
    ⟨p2,p3,p53,p239,True.intro⟩ (by decide +kernel)

theorem p76039 : Nat.Prime 76039 :=
  prime_packet (g:=12) (width:=18) (qs:=[2,3,19,23,29])
    ⟨p2,p3,p19,p23,p29,True.intro⟩ (by decide +kernel)

theorem p76079 : Nat.Prime 76079 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,38039])
    ⟨p2,p38039,True.intro⟩ (by decide +kernel)

theorem p76081 : Nat.Prime 76081 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,3,5,317])
    ⟨p2,p2,p2,p2,p3,p5,p317,True.intro⟩ (by decide +kernel)

theorem p76129 : Nat.Prime 76129 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,2,2,2,2,3,13,61])
    ⟨p2,p2,p2,p2,p2,p3,p13,p61,True.intro⟩ (by decide +kernel)

theorem p76243 : Nat.Prime 76243 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,97,131])
    ⟨p2,p3,p97,p131,True.intro⟩ (by decide +kernel)

theorem p76367 : Nat.Prime 76367 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,38183])
    ⟨p2,p38183,True.intro⟩ (by decide +kernel)

theorem p76369 : Nat.Prime 76369 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,3,37,43])
    ⟨p2,p2,p2,p2,p3,p37,p43,True.intro⟩ (by decide +kernel)

theorem p76421 : Nat.Prime 76421 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,5,3821])
    ⟨p2,p2,p5,p3821,True.intro⟩ (by decide +kernel)

theorem p76441 : Nat.Prime 76441 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,5,7,7,13])
    ⟨p2,p2,p2,p3,p5,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p76493 : Nat.Prime 76493 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,1471])
    ⟨p2,p2,p13,p1471,True.intro⟩ (by decide +kernel)

theorem p76507 : Nat.Prime 76507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,41,311])
    ⟨p2,p3,p41,p311,True.intro⟩ (by decide +kernel)

theorem p76519 : Nat.Prime 76519 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,13,109])
    ⟨p2,p3,p3,p3,p13,p109,True.intro⟩ (by decide +kernel)

theorem p76607 : Nat.Prime 76607 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,38303])
    ⟨p2,p38303,True.intro⟩ (by decide +kernel)

theorem p76757 : Nat.Prime 76757 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,31,619])
    ⟨p2,p2,p31,p619,True.intro⟩ (by decide +kernel)

theorem p76781 : Nat.Prime 76781 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,11,349])
    ⟨p2,p2,p5,p11,p349,True.intro⟩ (by decide +kernel)

theorem p76819 : Nat.Prime 76819 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,7,31,59])
    ⟨p2,p3,p7,p31,p59,True.intro⟩ (by decide +kernel)

theorem p76831 : Nat.Prime 76831 :=
  prime_packet (g:=29) (width:=18) (qs:=[2,3,5,13,197])
    ⟨p2,p3,p5,p13,p197,True.intro⟩ (by decide +kernel)

theorem p76847 : Nat.Prime 76847 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,11,499])
    ⟨p2,p7,p11,p499,True.intro⟩ (by decide +kernel)

theorem p76991 : Nat.Prime 76991 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,7699])
    ⟨p2,p5,p7699,True.intro⟩ (by decide +kernel)

theorem p77069 : Nat.Prime 77069 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,19267])
    ⟨p2,p2,p19267,True.intro⟩ (by decide +kernel)

theorem p77081 : Nat.Prime 77081 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,41,47])
    ⟨p2,p2,p2,p5,p41,p47,True.intro⟩ (by decide +kernel)

theorem p77137 : Nat.Prime 77137 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,3,1607])
    ⟨p2,p2,p2,p2,p3,p1607,True.intro⟩ (by decide +kernel)

theorem p77153 : Nat.Prime 77153 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2411])
    ⟨p2,p2,p2,p2,p2,p2411,True.intro⟩ (by decide +kernel)

theorem p77167 : Nat.Prime 77167 :=
  prime_packet (g:=21) (width:=18) (qs:=[2,3,3,3,1429])
    ⟨p2,p3,p3,p3,p1429,True.intro⟩ (by decide +kernel)

theorem p77201 : Nat.Prime 77201 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,5,193])
    ⟨p2,p2,p2,p2,p5,p5,p193,True.intro⟩ (by decide +kernel)

theorem p77213 : Nat.Prime 77213 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,97,199])
    ⟨p2,p2,p97,p199,True.intro⟩ (by decide +kernel)

theorem p77237 : Nat.Prime 77237 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,19309])
    ⟨p2,p2,p19309,True.intro⟩ (by decide +kernel)

theorem p77243 : Nat.Prime 77243 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,3511])
    ⟨p2,p11,p3511,True.intro⟩ (by decide +kernel)

theorem p77261 : Nat.Prime 77261 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,3863])
    ⟨p2,p2,p5,p3863,True.intro⟩ (by decide +kernel)

theorem p77263 : Nat.Prime 77263 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,79,163])
    ⟨p2,p3,p79,p163,True.intro⟩ (by decide +kernel)

theorem p77269 : Nat.Prime 77269 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,47,137])
    ⟨p2,p2,p3,p47,p137,True.intro⟩ (by decide +kernel)

theorem p77279 : Nat.Prime 77279 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,38639])
    ⟨p2,p38639,True.intro⟩ (by decide +kernel)

theorem p77317 : Nat.Prime 77317 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,17,379])
    ⟨p2,p2,p3,p17,p379,True.intro⟩ (by decide +kernel)

theorem p77339 : Nat.Prime 77339 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,38669])
    ⟨p2,p38669,True.intro⟩ (by decide +kernel)

theorem p77351 : Nat.Prime 77351 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,5,5,7,13,17])
    ⟨p2,p5,p5,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p77377 : Nat.Prime 77377 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,2,2,3,13,31])
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p31,True.intro⟩ (by decide +kernel)

theorem p77447 : Nat.Prime 77447 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,38723])
    ⟨p2,p38723,True.intro⟩ (by decide +kernel)

theorem p77471 : Nat.Prime 77471 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,61,127])
    ⟨p2,p5,p61,p127,True.intro⟩ (by decide +kernel)

theorem p77491 : Nat.Prime 77491 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,5,7,41])
    ⟨p2,p3,p3,p3,p5,p7,p41,True.intro⟩ (by decide +kernel)

theorem p77521 : Nat.Prime 77521 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,3,5,17,19])
    ⟨p2,p2,p2,p2,p3,p5,p17,p19,True.intro⟩ (by decide +kernel)

theorem p77557 : Nat.Prime 77557 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,23,281])
    ⟨p2,p2,p3,p23,p281,True.intro⟩ (by decide +kernel)

theorem p77569 : Nat.Prime 77569 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,2,2,2,3,101])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p101,True.intro⟩ (by decide +kernel)

theorem p77591 : Nat.Prime 77591 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,7759])
    ⟨p2,p5,p7759,True.intro⟩ (by decide +kernel)

theorem p77621 : Nat.Prime 77621 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,3881])
    ⟨p2,p2,p5,p3881,True.intro⟩ (by decide +kernel)

theorem p77713 : Nat.Prime 77713 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,3,1619])
    ⟨p2,p2,p2,p2,p3,p1619,True.intro⟩ (by decide +kernel)

theorem p77867 : Nat.Prime 77867 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,38933])
    ⟨p2,p38933,True.intro⟩ (by decide +kernel)

theorem p77893 : Nat.Prime 77893 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,6491])
    ⟨p2,p2,p3,p6491,True.intro⟩ (by decide +kernel)

theorem p77977 : Nat.Prime 77977 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,3,19,19])
    ⟨p2,p2,p2,p3,p3,p3,p19,p19,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
