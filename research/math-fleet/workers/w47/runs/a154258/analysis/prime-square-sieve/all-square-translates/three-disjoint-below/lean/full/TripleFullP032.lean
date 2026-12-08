import AllSquareTriples
import TripleFullP000
import TripleFullP010
import TripleFullP002
import TripleFullP001
import TripleFullP004
import TripleFullP003
import TripleFullP023
import TripleFullP014
import TripleFullP015
import TripleFullP008
import TripleFullP006
import TripleFullP011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p49639 : Nat.Prime 49639 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,8273])
    ⟨p2,p3,p8273,True.intro⟩ (by decide +kernel)

theorem p49667 : Nat.Prime 49667 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19,1307])
    ⟨p2,p19,p1307,True.intro⟩ (by decide +kernel)

theorem p49697 : Nat.Prime 49697 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1553])
    ⟨p2,p2,p2,p2,p2,p1553,True.intro⟩ (by decide +kernel)

theorem p49741 : Nat.Prime 49741 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,829])
    ⟨p2,p2,p3,p5,p829,True.intro⟩ (by decide +kernel)

theorem p49783 : Nat.Prime 49783 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,8297])
    ⟨p2,p3,p8297,True.intro⟩ (by decide +kernel)

theorem p49807 : Nat.Prime 49807 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,2767])
    ⟨p2,p3,p3,p2767,True.intro⟩ (by decide +kernel)

theorem p49811 : Nat.Prime 49811 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,17,293])
    ⟨p2,p5,p17,p293,True.intro⟩ (by decide +kernel)

theorem p49823 : Nat.Prime 49823 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,29,859])
    ⟨p2,p29,p859,True.intro⟩ (by decide +kernel)

theorem p49843 : Nat.Prime 49843 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,3,13,71])
    ⟨p2,p3,p3,p3,p13,p71,True.intro⟩ (by decide +kernel)

theorem p49853 : Nat.Prime 49853 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,11,103])
    ⟨p2,p2,p11,p11,p103,True.intro⟩ (by decide +kernel)

theorem p49957 : Nat.Prime 49957 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,23,181])
    ⟨p2,p2,p3,p23,p181,True.intro⟩ (by decide +kernel)

theorem p49999 : Nat.Prime 49999 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,13,641])
    ⟨p2,p3,p13,p641,True.intro⟩ (by decide +kernel)

theorem p50051 : Nat.Prime 50051 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,7,11,13])
    ⟨p2,p5,p5,p7,p11,p13,True.intro⟩ (by decide +kernel)

theorem p50053 : Nat.Prime 50053 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,43,97])
    ⟨p2,p2,p3,p43,p97,True.intro⟩ (by decide +kernel)

theorem p50087 : Nat.Prime 50087 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,79,317])
    ⟨p2,p79,p317,True.intro⟩ (by decide +kernel)

theorem p50123 : Nat.Prime 50123 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,19,1319])
    ⟨p2,p19,p1319,True.intro⟩ (by decide +kernel)

theorem p50131 : Nat.Prime 50131 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,5,557])
    ⟨p2,p3,p3,p5,p557,True.intro⟩ (by decide +kernel)

theorem p50227 : Nat.Prime 50227 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,11,761])
    ⟨p2,p3,p11,p761,True.intro⟩ (by decide +kernel)

theorem p50273 : Nat.Prime 50273 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,1571])
    ⟨p2,p2,p2,p2,p2,p1571,True.intro⟩ (by decide +kernel)

theorem p50311 : Nat.Prime 50311 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,5,13,43])
    ⟨p2,p3,p3,p5,p13,p43,True.intro⟩ (by decide +kernel)

theorem p50321 : Nat.Prime 50321 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,2,5,17,37])
    ⟨p2,p2,p2,p2,p5,p17,p37,True.intro⟩ (by decide +kernel)

theorem p50377 : Nat.Prime 50377 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,2099])
    ⟨p2,p2,p2,p3,p2099,True.intro⟩ (by decide +kernel)

theorem p50411 : Nat.Prime 50411 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,71,71])
    ⟨p2,p5,p71,p71,True.intro⟩ (by decide +kernel)

theorem p50503 : Nat.Prime 50503 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,19,443])
    ⟨p2,p3,p19,p443,True.intro⟩ (by decide +kernel)

theorem p50587 : Nat.Prime 50587 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,3,8431])
    ⟨p2,p3,p8431,True.intro⟩ (by decide +kernel)

theorem p50627 : Nat.Prime 50627 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17,1489])
    ⟨p2,p17,p1489,True.intro⟩ (by decide +kernel)

theorem p50647 : Nat.Prime 50647 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,23,367])
    ⟨p2,p3,p23,p367,True.intro⟩ (by decide +kernel)

theorem p50683 : Nat.Prime 50683 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,8447])
    ⟨p2,p3,p8447,True.intro⟩ (by decide +kernel)

theorem p50753 : Nat.Prime 50753 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,13,61])
    ⟨p2,p2,p2,p2,p2,p2,p13,p61,True.intro⟩ (by decide +kernel)

theorem p50767 : Nat.Prime 50767 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,8461])
    ⟨p2,p3,p8461,True.intro⟩ (by decide +kernel)

theorem p50839 : Nat.Prime 50839 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,37,229])
    ⟨p2,p3,p37,p229,True.intro⟩ (by decide +kernel)

theorem p50849 : Nat.Prime 50849 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,7,227])
    ⟨p2,p2,p2,p2,p2,p7,p227,True.intro⟩ (by decide +kernel)

theorem p50867 : Nat.Prime 50867 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,29,877])
    ⟨p2,p29,p877,True.intro⟩ (by decide +kernel)

theorem p50909 : Nat.Prime 50909 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,13,89])
    ⟨p2,p2,p11,p13,p89,True.intro⟩ (by decide +kernel)

theorem p50969 : Nat.Prime 50969 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,23,277])
    ⟨p2,p2,p2,p23,p277,True.intro⟩ (by decide +kernel)

theorem p51193 : Nat.Prime 51193 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,3,3,79])
    ⟨p2,p2,p2,p3,p3,p3,p3,p79,True.intro⟩ (by decide +kernel)

theorem p51203 : Nat.Prime 51203 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,25601])
    ⟨p2,p25601,True.intro⟩ (by decide +kernel)

theorem p51229 : Nat.Prime 51229 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1423])
    ⟨p2,p2,p3,p3,p1423,True.intro⟩ (by decide +kernel)

theorem p51263 : Nat.Prime 51263 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,19,19,71])
    ⟨p2,p19,p19,p71,True.intro⟩ (by decide +kernel)

theorem p51283 : Nat.Prime 51283 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,7,11,37])
    ⟨p2,p3,p3,p7,p11,p37,True.intro⟩ (by decide +kernel)

theorem p51349 : Nat.Prime 51349 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,3,11,389])
    ⟨p2,p2,p3,p11,p389,True.intro⟩ (by decide +kernel)

theorem p51413 : Nat.Prime 51413 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12853])
    ⟨p2,p2,p12853,True.intro⟩ (by decide +kernel)

theorem p51481 : Nat.Prime 51481 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,3,3,5,11,13])
    ⟨p2,p2,p2,p3,p3,p5,p11,p13,True.intro⟩ (by decide +kernel)

theorem p51521 : Nat.Prime 51521 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,5,7,23])
    ⟨p2,p2,p2,p2,p2,p2,p5,p7,p23,True.intro⟩ (by decide +kernel)

theorem p51581 : Nat.Prime 51581 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,2579])
    ⟨p2,p2,p5,p2579,True.intro⟩ (by decide +kernel)

theorem p51599 : Nat.Prime 51599 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,25799])
    ⟨p2,p25799,True.intro⟩ (by decide +kernel)

theorem p51613 : Nat.Prime 51613 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,11,17,23])
    ⟨p2,p2,p3,p11,p17,p23,True.intro⟩ (by decide +kernel)

theorem p51659 : Nat.Prime 51659 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,23,1123])
    ⟨p2,p23,p1123,True.intro⟩ (by decide +kernel)

theorem p51769 : Nat.Prime 51769 :=
  prime_packet (g:=19) (width:=17) (qs:=[2,2,2,3,3,719])
    ⟨p2,p2,p2,p3,p3,p719,True.intro⟩ (by decide +kernel)

theorem p51869 : Nat.Prime 51869 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12967])
    ⟨p2,p2,p12967,True.intro⟩ (by decide +kernel)

theorem p51893 : Nat.Prime 51893 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,12973])
    ⟨p2,p2,p12973,True.intro⟩ (by decide +kernel)

theorem p51929 : Nat.Prime 51929 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,6491])
    ⟨p2,p2,p2,p6491,True.intro⟩ (by decide +kernel)

theorem p51941 : Nat.Prime 51941 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,7,7,53])
    ⟨p2,p2,p5,p7,p7,p53,True.intro⟩ (by decide +kernel)

theorem p51973 : Nat.Prime 51973 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,61,71])
    ⟨p2,p2,p3,p61,p71,True.intro⟩ (by decide +kernel)

theorem p52009 : Nat.Prime 52009 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,3,11,197])
    ⟨p2,p2,p2,p3,p11,p197,True.intro⟩ (by decide +kernel)

theorem p52069 : Nat.Prime 52069 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,4339])
    ⟨p2,p2,p3,p4339,True.intro⟩ (by decide +kernel)

theorem p52081 : Nat.Prime 52081 :=
  prime_packet (g:=17) (width:=17) (qs:=[2,2,2,2,3,5,7,31])
    ⟨p2,p2,p2,p2,p3,p5,p7,p31,True.intro⟩ (by decide +kernel)

theorem p52361 : Nat.Prime 52361 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,2,5,7,11,17])
    ⟨p2,p2,p2,p5,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p52457 : Nat.Prime 52457 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,79,83])
    ⟨p2,p2,p2,p79,p83,True.intro⟩ (by decide +kernel)

theorem p52489 : Nat.Prime 52489 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,3,3,3,3,3,3,3])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,True.intro⟩ (by decide +kernel)

theorem p52501 : Nat.Prime 52501 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,2,3,5,5,5,5,7])
    ⟨p2,p2,p3,p5,p5,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p52517 : Nat.Prime 52517 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,19,691])
    ⟨p2,p2,p19,p691,True.intro⟩ (by decide +kernel)

theorem p52579 : Nat.Prime 52579 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,3,23,127])
    ⟨p2,p3,p3,p23,p127,True.intro⟩ (by decide +kernel)

theorem p52627 : Nat.Prime 52627 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,7,179])
    ⟨p2,p3,p7,p7,p179,True.intro⟩ (by decide +kernel)

theorem p52667 : Nat.Prime 52667 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,17,1549])
    ⟨p2,p17,p1549,True.intro⟩ (by decide +kernel)

theorem p52691 : Nat.Prime 52691 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,11,479])
    ⟨p2,p5,p11,p479,True.intro⟩ (by decide +kernel)

theorem p52709 : Nat.Prime 52709 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13177])
    ⟨p2,p2,p13177,True.intro⟩ (by decide +kernel)

theorem p52727 : Nat.Prime 52727 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,41,643])
    ⟨p2,p41,p643,True.intro⟩ (by decide +kernel)

theorem p52837 : Nat.Prime 52837 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,7,17,37])
    ⟨p2,p2,p3,p7,p17,p37,True.intro⟩ (by decide +kernel)

theorem p52859 : Nat.Prime 52859 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,13,19,107])
    ⟨p2,p13,p19,p107,True.intro⟩ (by decide +kernel)

theorem p52861 : Nat.Prime 52861 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,3,5,881])
    ⟨p2,p2,p3,p5,p881,True.intro⟩ (by decide +kernel)

theorem p52879 : Nat.Prime 52879 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,1259])
    ⟨p2,p3,p7,p1259,True.intro⟩ (by decide +kernel)

theorem p52883 : Nat.Prime 52883 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,137,193])
    ⟨p2,p137,p193,True.intro⟩ (by decide +kernel)

theorem p52963 : Nat.Prime 52963 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,7,13,97])
    ⟨p2,p3,p7,p13,p97,True.intro⟩ (by decide +kernel)

theorem p53051 : Nat.Prime 53051 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,5,5,1061])
    ⟨p2,p5,p5,p1061,True.intro⟩ (by decide +kernel)

theorem p53069 : Nat.Prime 53069 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13267])
    ⟨p2,p2,p13267,True.intro⟩ (by decide +kernel)

theorem p53129 : Nat.Prime 53129 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,29,229])
    ⟨p2,p2,p2,p29,p229,True.intro⟩ (by decide +kernel)

theorem p53173 : Nat.Prime 53173 :=
  prime_packet (g:=18) (width:=17) (qs:=[2,2,3,3,7,211])
    ⟨p2,p2,p3,p3,p7,p211,True.intro⟩ (by decide +kernel)

theorem p53197 : Nat.Prime 53197 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,11,13,31])
    ⟨p2,p2,p3,p11,p13,p31,True.intro⟩ (by decide +kernel)

theorem p53359 : Nat.Prime 53359 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,8893])
    ⟨p2,p3,p8893,True.intro⟩ (by decide +kernel)

theorem p53411 : Nat.Prime 53411 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,7,7,109])
    ⟨p2,p5,p7,p7,p109,True.intro⟩ (by decide +kernel)

theorem p53507 : Nat.Prime 53507 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,31,863])
    ⟨p2,p31,p863,True.intro⟩ (by decide +kernel)

theorem p53527 : Nat.Prime 53527 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,11,811])
    ⟨p2,p3,p11,p811,True.intro⟩ (by decide +kernel)

theorem p53549 : Nat.Prime 53549 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,1217])
    ⟨p2,p2,p11,p1217,True.intro⟩ (by decide +kernel)

theorem p53611 : Nat.Prime 53611 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,3,5,1787])
    ⟨p2,p3,p5,p1787,True.intro⟩ (by decide +kernel)

theorem p53657 : Nat.Prime 53657 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,19,353])
    ⟨p2,p2,p2,p19,p353,True.intro⟩ (by decide +kernel)

theorem p53699 : Nat.Prime 53699 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,26849])
    ⟨p2,p26849,True.intro⟩ (by decide +kernel)

theorem p53831 : Nat.Prime 53831 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,7,769])
    ⟨p2,p5,p7,p769,True.intro⟩ (by decide +kernel)

theorem p53939 : Nat.Prime 53939 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,149,181])
    ⟨p2,p149,p181,True.intro⟩ (by decide +kernel)

theorem p53951 : Nat.Prime 53951 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,5,13,83])
    ⟨p2,p5,p5,p13,p83,True.intro⟩ (by decide +kernel)

theorem p53987 : Nat.Prime 53987 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,26993])
    ⟨p2,p26993,True.intro⟩ (by decide +kernel)

theorem p54001 : Nat.Prime 54001 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,3,3,5,5,5])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p54091 : Nat.Prime 54091 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,5,601])
    ⟨p2,p3,p3,p5,p601,True.intro⟩ (by decide +kernel)

theorem p54101 : Nat.Prime 54101 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,5,541])
    ⟨p2,p2,p5,p5,p541,True.intro⟩ (by decide +kernel)

theorem p54139 : Nat.Prime 54139 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,7,1289])
    ⟨p2,p3,p7,p1289,True.intro⟩ (by decide +kernel)

theorem p54251 : Nat.Prime 54251 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,5,5,7,31])
    ⟨p2,p5,p5,p5,p7,p31,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
