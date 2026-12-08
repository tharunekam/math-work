import AllSquareTriples
import TripleFullP000
import TripleFullP003
import TripleFullP001
import TripleFullP002
import TripleFullP008
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p11833 : Nat.Prime 11833 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,17,29])
    ⟨p2,p2,p2,p3,p17,p29,True.intro⟩ (by decide +kernel)

theorem p11839 : Nat.Prime 11839 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1973])
    ⟨p2,p3,p1973,True.intro⟩ (by decide +kernel)

theorem p11863 : Nat.Prime 11863 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,659])
    ⟨p2,p3,p3,p659,True.intro⟩ (by decide +kernel)

theorem p11887 : Nat.Prime 11887 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,283])
    ⟨p2,p3,p7,p283,True.intro⟩ (by decide +kernel)

theorem p11909 : Nat.Prime 11909 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,13,229])
    ⟨p2,p2,p13,p229,True.intro⟩ (by decide +kernel)

theorem p11923 : Nat.Prime 11923 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,1987])
    ⟨p2,p3,p1987,True.intro⟩ (by decide +kernel)

theorem p11927 : Nat.Prime 11927 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,67,89])
    ⟨p2,p67,p89,True.intro⟩ (by decide +kernel)

theorem p11933 : Nat.Prime 11933 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,157])
    ⟨p2,p2,p19,p157,True.intro⟩ (by decide +kernel)

theorem p11939 : Nat.Prime 11939 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,47,127])
    ⟨p2,p47,p127,True.intro⟩ (by decide +kernel)

theorem p11941 : Nat.Prime 11941 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,5,199])
    ⟨p2,p2,p3,p5,p199,True.intro⟩ (by decide +kernel)

theorem p11959 : Nat.Prime 11959 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1993])
    ⟨p2,p3,p1993,True.intro⟩ (by decide +kernel)

theorem p11971 : Nat.Prime 11971 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,3,3,5,7,19])
    ⟨p2,p3,p3,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p11981 : Nat.Prime 11981 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,599])
    ⟨p2,p2,p5,p599,True.intro⟩ (by decide +kernel)

theorem p11987 : Nat.Prime 11987 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,13,461])
    ⟨p2,p13,p461,True.intro⟩ (by decide +kernel)

theorem p12007 : Nat.Prime 12007 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,3,3,23,29])
    ⟨p2,p3,p3,p23,p29,True.intro⟩ (by decide +kernel)

theorem p12011 : Nat.Prime 12011 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1201])
    ⟨p2,p5,p1201,True.intro⟩ (by decide +kernel)

theorem p12041 : Nat.Prime 12041 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,7,43])
    ⟨p2,p2,p2,p5,p7,p43,True.intro⟩ (by decide +kernel)

theorem p12043 : Nat.Prime 12043 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,223])
    ⟨p2,p3,p3,p3,p223,True.intro⟩ (by decide +kernel)

theorem p12049 : Nat.Prime 12049 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,251])
    ⟨p2,p2,p2,p2,p3,p251,True.intro⟩ (by decide +kernel)

theorem p12071 : Nat.Prime 12071 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,17,71])
    ⟨p2,p5,p17,p71,True.intro⟩ (by decide +kernel)

theorem p12073 : Nat.Prime 12073 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,503])
    ⟨p2,p2,p2,p3,p503,True.intro⟩ (by decide +kernel)

theorem p12097 : Nat.Prime 12097 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,3,3,3,7])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7,True.intro⟩ (by decide +kernel)

theorem p12101 : Nat.Prime 12101 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,5,5,11,11])
    ⟨p2,p2,p5,p5,p11,p11,True.intro⟩ (by decide +kernel)

theorem p12107 : Nat.Prime 12107 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6053])
    ⟨p2,p6053,True.intro⟩ (by decide +kernel)

theorem p12113 : Nat.Prime 12113 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,757])
    ⟨p2,p2,p2,p2,p757,True.intro⟩ (by decide +kernel)

theorem p12119 : Nat.Prime 12119 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,73,83])
    ⟨p2,p73,p83,True.intro⟩ (by decide +kernel)

theorem p12143 : Nat.Prime 12143 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,13,467])
    ⟨p2,p13,p467,True.intro⟩ (by decide +kernel)

theorem p12157 : Nat.Prime 12157 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1013])
    ⟨p2,p2,p3,p1013,True.intro⟩ (by decide +kernel)

theorem p12161 : Nat.Prime 12161 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,5,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p19,True.intro⟩ (by decide +kernel)

theorem p12163 : Nat.Prime 12163 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,2027])
    ⟨p2,p3,p2027,True.intro⟩ (by decide +kernel)

theorem p12197 : Nat.Prime 12197 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3049])
    ⟨p2,p2,p3049,True.intro⟩ (by decide +kernel)

theorem p12203 : Nat.Prime 12203 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6101])
    ⟨p2,p6101,True.intro⟩ (by decide +kernel)

theorem p12211 : Nat.Prime 12211 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,11,37])
    ⟨p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p12227 : Nat.Prime 12227 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6113])
    ⟨p2,p6113,True.intro⟩ (by decide +kernel)

theorem p12239 : Nat.Prime 12239 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,29,211])
    ⟨p2,p29,p211,True.intro⟩ (by decide +kernel)

theorem p12241 : Nat.Prime 12241 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,3,5,17])
    ⟨p2,p2,p2,p2,p3,p3,p5,p17,True.intro⟩ (by decide +kernel)

theorem p12251 : Nat.Prime 12251 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,5,5,7,7])
    ⟨p2,p5,p5,p5,p7,p7,True.intro⟩ (by decide +kernel)

theorem p12269 : Nat.Prime 12269 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3067])
    ⟨p2,p2,p3067,True.intro⟩ (by decide +kernel)

theorem p12277 : Nat.Prime 12277 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,11,31])
    ⟨p2,p2,p3,p3,p11,p31,True.intro⟩ (by decide +kernel)

theorem p12289 : Nat.Prime 12289 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,3])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,True.intro⟩ (by decide +kernel)

theorem p12301 : Nat.Prime 12301 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,5,41])
    ⟨p2,p2,p3,p5,p5,p41,True.intro⟩ (by decide +kernel)

theorem p12323 : Nat.Prime 12323 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,61,101])
    ⟨p2,p61,p101,True.intro⟩ (by decide +kernel)

theorem p12329 : Nat.Prime 12329 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,23,67])
    ⟨p2,p2,p2,p23,p67,True.intro⟩ (by decide +kernel)

theorem p12343 : Nat.Prime 12343 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,11,11,17])
    ⟨p2,p3,p11,p11,p17,True.intro⟩ (by decide +kernel)

theorem p12347 : Nat.Prime 12347 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6173])
    ⟨p2,p6173,True.intro⟩ (by decide +kernel)

theorem p12373 : Nat.Prime 12373 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1031])
    ⟨p2,p2,p3,p1031,True.intro⟩ (by decide +kernel)

theorem p12379 : Nat.Prime 12379 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,2063])
    ⟨p2,p3,p2063,True.intro⟩ (by decide +kernel)

theorem p12391 : Nat.Prime 12391 :=
  prime_packet (g:=26) (width:=15) (qs:=[2,3,5,7,59])
    ⟨p2,p3,p5,p7,p59,True.intro⟩ (by decide +kernel)

theorem p12401 : Nat.Prime 12401 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,5,5,31])
    ⟨p2,p2,p2,p2,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p12409 : Nat.Prime 12409 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,11,47])
    ⟨p2,p2,p2,p3,p11,p47,True.intro⟩ (by decide +kernel)

theorem p12421 : Nat.Prime 12421 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,3,3,3,5,23])
    ⟨p2,p2,p3,p3,p3,p5,p23,True.intro⟩ (by decide +kernel)

theorem p12433 : Nat.Prime 12433 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,7,37])
    ⟨p2,p2,p2,p2,p3,p7,p37,True.intro⟩ (by decide +kernel)

theorem p12437 : Nat.Prime 12437 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3109])
    ⟨p2,p2,p3109,True.intro⟩ (by decide +kernel)

theorem p12451 : Nat.Prime 12451 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,83])
    ⟨p2,p3,p5,p5,p83,True.intro⟩ (by decide +kernel)

theorem p12457 : Nat.Prime 12457 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,3,3,173])
    ⟨p2,p2,p2,p3,p3,p173,True.intro⟩ (by decide +kernel)

theorem p12473 : Nat.Prime 12473 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1559])
    ⟨p2,p2,p2,p1559,True.intro⟩ (by decide +kernel)

theorem p12479 : Nat.Prime 12479 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,17,367])
    ⟨p2,p17,p367,True.intro⟩ (by decide +kernel)

theorem p12497 : Nat.Prime 12497 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,11,71])
    ⟨p2,p2,p2,p2,p11,p71,True.intro⟩ (by decide +kernel)

theorem p12503 : Nat.Prime 12503 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,19,47])
    ⟨p2,p7,p19,p47,True.intro⟩ (by decide +kernel)

theorem p12511 : Nat.Prime 12511 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,5,139])
    ⟨p2,p3,p3,p5,p139,True.intro⟩ (by decide +kernel)

theorem p12517 : Nat.Prime 12517 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,7,149])
    ⟨p2,p2,p3,p7,p149,True.intro⟩ (by decide +kernel)

theorem p12527 : Nat.Prime 12527 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6263])
    ⟨p2,p6263,True.intro⟩ (by decide +kernel)

theorem p12539 : Nat.Prime 12539 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6269])
    ⟨p2,p6269,True.intro⟩ (by decide +kernel)

theorem p12547 : Nat.Prime 12547 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,17,41])
    ⟨p2,p3,p3,p17,p41,True.intro⟩ (by decide +kernel)

theorem p12553 : Nat.Prime 12553 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,523])
    ⟨p2,p2,p2,p3,p523,True.intro⟩ (by decide +kernel)

theorem p12569 : Nat.Prime 12569 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1571])
    ⟨p2,p2,p2,p1571,True.intro⟩ (by decide +kernel)

theorem p12577 : Nat.Prime 12577 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,2,3,131])
    ⟨p2,p2,p2,p2,p2,p3,p131,True.intro⟩ (by decide +kernel)

theorem p12583 : Nat.Prime 12583 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,3,233])
    ⟨p2,p3,p3,p3,p233,True.intro⟩ (by decide +kernel)

theorem p12601 : Nat.Prime 12601 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,3,5,5,7])
    ⟨p2,p2,p2,p3,p3,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p12611 : Nat.Prime 12611 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,13,97])
    ⟨p2,p5,p13,p97,True.intro⟩ (by decide +kernel)

theorem p12619 : Nat.Prime 12619 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,701])
    ⟨p2,p3,p3,p701,True.intro⟩ (by decide +kernel)

theorem p12637 : Nat.Prime 12637 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,3,3,13])
    ⟨p2,p2,p3,p3,p3,p3,p3,p13,True.intro⟩ (by decide +kernel)

theorem p12641 : Nat.Prime 12641 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,5,79])
    ⟨p2,p2,p2,p2,p2,p5,p79,True.intro⟩ (by decide +kernel)

theorem p12653 : Nat.Prime 12653 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3163])
    ⟨p2,p2,p3163,True.intro⟩ (by decide +kernel)

theorem p12671 : Nat.Prime 12671 :=
  prime_packet (g:=14) (width:=15) (qs:=[2,5,7,181])
    ⟨p2,p5,p7,p181,True.intro⟩ (by decide +kernel)

theorem p12689 : Nat.Prime 12689 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,13,61])
    ⟨p2,p2,p2,p2,p13,p61,True.intro⟩ (by decide +kernel)

theorem p12703 : Nat.Prime 12703 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,29,73])
    ⟨p2,p3,p29,p73,True.intro⟩ (by decide +kernel)

theorem p12713 : Nat.Prime 12713 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,227])
    ⟨p2,p2,p2,p7,p227,True.intro⟩ (by decide +kernel)

theorem p12721 : Nat.Prime 12721 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,5,53])
    ⟨p2,p2,p2,p2,p3,p5,p53,True.intro⟩ (by decide +kernel)

theorem p12743 : Nat.Prime 12743 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,23,277])
    ⟨p2,p23,p277,True.intro⟩ (by decide +kernel)

theorem p12757 : Nat.Prime 12757 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1063])
    ⟨p2,p2,p3,p1063,True.intro⟩ (by decide +kernel)

theorem p12763 : Nat.Prime 12763 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,709])
    ⟨p2,p3,p3,p709,True.intro⟩ (by decide +kernel)

theorem p12791 : Nat.Prime 12791 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,1279])
    ⟨p2,p5,p1279,True.intro⟩ (by decide +kernel)

theorem p12799 : Nat.Prime 12799 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,3,3,3,3,79])
    ⟨p2,p3,p3,p3,p3,p79,True.intro⟩ (by decide +kernel)

theorem p12809 : Nat.Prime 12809 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1601])
    ⟨p2,p2,p2,p1601,True.intro⟩ (by decide +kernel)

theorem p12821 : Nat.Prime 12821 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,641])
    ⟨p2,p2,p5,p641,True.intro⟩ (by decide +kernel)

theorem p12823 : Nat.Prime 12823 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2137])
    ⟨p2,p3,p2137,True.intro⟩ (by decide +kernel)

theorem p12853 : Nat.Prime 12853 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,3,7,17])
    ⟨p2,p2,p3,p3,p3,p7,p17,True.intro⟩ (by decide +kernel)

theorem p12889 : Nat.Prime 12889 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,3,3,179])
    ⟨p2,p2,p2,p3,p3,p179,True.intro⟩ (by decide +kernel)

theorem p12893 : Nat.Prime 12893 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,11,293])
    ⟨p2,p2,p11,p293,True.intro⟩ (by decide +kernel)

theorem p12899 : Nat.Prime 12899 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6449])
    ⟨p2,p6449,True.intro⟩ (by decide +kernel)

theorem p12907 : Nat.Prime 12907 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,239])
    ⟨p2,p3,p3,p3,p239,True.intro⟩ (by decide +kernel)

theorem p12911 : Nat.Prime 12911 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,5,1291])
    ⟨p2,p5,p1291,True.intro⟩ (by decide +kernel)

theorem p12917 : Nat.Prime 12917 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3229])
    ⟨p2,p2,p3229,True.intro⟩ (by decide +kernel)

theorem p12919 : Nat.Prime 12919 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,2153])
    ⟨p2,p3,p2153,True.intro⟩ (by decide +kernel)

theorem p12923 : Nat.Prime 12923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,13,71])
    ⟨p2,p7,p13,p71,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
