import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP003
import TripleFullP008
import TripleFullP001
import TripleFullP004
import TripleFullP009
import TripleFullP005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p12953 : Nat.Prime 12953 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1619])
    ⟨p2,p2,p2,p1619,True.intro⟩ (by decide +kernel)

theorem p12959 : Nat.Prime 12959 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,11,19,31])
    ⟨p2,p11,p19,p31,True.intro⟩ (by decide +kernel)

theorem p12967 : Nat.Prime 12967 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2161])
    ⟨p2,p3,p2161,True.intro⟩ (by decide +kernel)

theorem p12973 : Nat.Prime 12973 :=
  prime_packet (g:=14) (width:=15) (qs:=[2,2,3,23,47])
    ⟨p2,p2,p3,p23,p47,True.intro⟩ (by decide +kernel)

theorem p12979 : Nat.Prime 12979 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,7,103])
    ⟨p2,p3,p3,p7,p103,True.intro⟩ (by decide +kernel)

theorem p12983 : Nat.Prime 12983 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6491])
    ⟨p2,p6491,True.intro⟩ (by decide +kernel)

theorem p13001 : Nat.Prime 13001 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,5,5,13])
    ⟨p2,p2,p2,p5,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p13003 : Nat.Prime 13003 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,11,197])
    ⟨p2,p3,p11,p197,True.intro⟩ (by decide +kernel)

theorem p13007 : Nat.Prime 13007 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,929])
    ⟨p2,p7,p929,True.intro⟩ (by decide +kernel)

theorem p13009 : Nat.Prime 13009 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,271])
    ⟨p2,p2,p2,p2,p3,p271,True.intro⟩ (by decide +kernel)

theorem p13037 : Nat.Prime 13037 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3259])
    ⟨p2,p2,p3259,True.intro⟩ (by decide +kernel)

theorem p13043 : Nat.Prime 13043 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6521])
    ⟨p2,p6521,True.intro⟩ (by decide +kernel)

theorem p13049 : Nat.Prime 13049 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,233])
    ⟨p2,p2,p2,p7,p233,True.intro⟩ (by decide +kernel)

theorem p13063 : Nat.Prime 13063 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,311])
    ⟨p2,p3,p7,p311,True.intro⟩ (by decide +kernel)

theorem p13093 : Nat.Prime 13093 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,1091])
    ⟨p2,p2,p3,p1091,True.intro⟩ (by decide +kernel)

theorem p13109 : Nat.Prime 13109 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,29,113])
    ⟨p2,p2,p29,p113,True.intro⟩ (by decide +kernel)

theorem p13121 : Nat.Prime 13121 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,2,5,41])
    ⟨p2,p2,p2,p2,p2,p2,p5,p41,True.intro⟩ (by decide +kernel)

theorem p13127 : Nat.Prime 13127 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6563])
    ⟨p2,p6563,True.intro⟩ (by decide +kernel)

theorem p13147 : Nat.Prime 13147 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,7,313])
    ⟨p2,p3,p7,p313,True.intro⟩ (by decide +kernel)

theorem p13177 : Nat.Prime 13177 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,3,61])
    ⟨p2,p2,p2,p3,p3,p3,p61,True.intro⟩ (by decide +kernel)

theorem p13183 : Nat.Prime 13183 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,13,13,13])
    ⟨p2,p3,p13,p13,p13,True.intro⟩ (by decide +kernel)

theorem p13187 : Nat.Prime 13187 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,19,347])
    ⟨p2,p19,p347,True.intro⟩ (by decide +kernel)

theorem p13229 : Nat.Prime 13229 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3307])
    ⟨p2,p2,p3307,True.intro⟩ (by decide +kernel)

theorem p13259 : Nat.Prime 13259 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,7,947])
    ⟨p2,p7,p947,True.intro⟩ (by decide +kernel)

theorem p13267 : Nat.Prime 13267 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,11,67])
    ⟨p2,p3,p3,p11,p67,True.intro⟩ (by decide +kernel)

theorem p13297 : Nat.Prime 13297 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,277])
    ⟨p2,p2,p2,p2,p3,p277,True.intro⟩ (by decide +kernel)

theorem p13309 : Nat.Prime 13309 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,1109])
    ⟨p2,p2,p3,p1109,True.intro⟩ (by decide +kernel)

theorem p13313 : Nat.Prime 13313 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,2,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p13,True.intro⟩ (by decide +kernel)

theorem p13331 : Nat.Prime 13331 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,31,43])
    ⟨p2,p5,p31,p43,True.intro⟩ (by decide +kernel)

theorem p13337 : Nat.Prime 13337 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1667])
    ⟨p2,p2,p2,p1667,True.intro⟩ (by decide +kernel)

theorem p13367 : Nat.Prime 13367 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,41,163])
    ⟨p2,p41,p163,True.intro⟩ (by decide +kernel)

theorem p13381 : Nat.Prime 13381 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,5,223])
    ⟨p2,p2,p3,p5,p223,True.intro⟩ (by decide +kernel)

theorem p13397 : Nat.Prime 13397 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,17,197])
    ⟨p2,p2,p17,p197,True.intro⟩ (by decide +kernel)

theorem p13411 : Nat.Prime 13411 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,5,149])
    ⟨p2,p3,p3,p5,p149,True.intro⟩ (by decide +kernel)

theorem p13417 : Nat.Prime 13417 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,13,43])
    ⟨p2,p2,p2,p3,p13,p43,True.intro⟩ (by decide +kernel)

theorem p13421 : Nat.Prime 13421 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,5,11,61])
    ⟨p2,p2,p5,p11,p61,True.intro⟩ (by decide +kernel)

theorem p13441 : Nat.Prime 13441 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,2,3,5,7])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p13457 : Nat.Prime 13457 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,29,29])
    ⟨p2,p2,p2,p2,p29,p29,True.intro⟩ (by decide +kernel)

theorem p13463 : Nat.Prime 13463 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,53,127])
    ⟨p2,p53,p127,True.intro⟩ (by decide +kernel)

theorem p13513 : Nat.Prime 13513 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,563])
    ⟨p2,p2,p2,p3,p563,True.intro⟩ (by decide +kernel)

theorem p13523 : Nat.Prime 13523 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6761])
    ⟨p2,p6761,True.intro⟩ (by decide +kernel)

theorem p13537 : Nat.Prime 13537 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,3,3,47])
    ⟨p2,p2,p2,p2,p2,p3,p3,p47,True.intro⟩ (by decide +kernel)

theorem p13553 : Nat.Prime 13553 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,11,11])
    ⟨p2,p2,p2,p2,p7,p11,p11,True.intro⟩ (by decide +kernel)

theorem p13567 : Nat.Prime 13567 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,17,19])
    ⟨p2,p3,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p13591 : Nat.Prime 13591 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,5,151])
    ⟨p2,p3,p3,p5,p151,True.intro⟩ (by decide +kernel)

theorem p13613 : Nat.Prime 13613 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,41,83])
    ⟨p2,p2,p41,p83,True.intro⟩ (by decide +kernel)

theorem p13619 : Nat.Prime 13619 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,11,619])
    ⟨p2,p11,p619,True.intro⟩ (by decide +kernel)

theorem p13627 : Nat.Prime 13627 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,757])
    ⟨p2,p3,p3,p757,True.intro⟩ (by decide +kernel)

theorem p13633 : Nat.Prime 13633 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,3,71])
    ⟨p2,p2,p2,p2,p2,p2,p3,p71,True.intro⟩ (by decide +kernel)

theorem p13649 : Nat.Prime 13649 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,853])
    ⟨p2,p2,p2,p2,p853,True.intro⟩ (by decide +kernel)

theorem p13669 : Nat.Prime 13669 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,17,67])
    ⟨p2,p2,p3,p17,p67,True.intro⟩ (by decide +kernel)

theorem p13679 : Nat.Prime 13679 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,7,977])
    ⟨p2,p7,p977,True.intro⟩ (by decide +kernel)

theorem p13681 : Nat.Prime 13681 :=
  prime_packet (g:=22) (width:=15) (qs:=[2,2,2,2,3,3,5,19])
    ⟨p2,p2,p2,p2,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p13687 : Nat.Prime 13687 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2281])
    ⟨p2,p3,p2281,True.intro⟩ (by decide +kernel)

theorem p13691 : Nat.Prime 13691 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,37,37])
    ⟨p2,p5,p37,p37,True.intro⟩ (by decide +kernel)

theorem p13693 : Nat.Prime 13693 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,7,163])
    ⟨p2,p2,p3,p7,p163,True.intro⟩ (by decide +kernel)

theorem p13709 : Nat.Prime 13709 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,23,149])
    ⟨p2,p2,p23,p149,True.intro⟩ (by decide +kernel)

theorem p13711 : Nat.Prime 13711 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,5,457])
    ⟨p2,p3,p5,p457,True.intro⟩ (by decide +kernel)

theorem p13721 : Nat.Prime 13721 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,7,7,7])
    ⟨p2,p2,p2,p5,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p13723 : Nat.Prime 13723 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,2287])
    ⟨p2,p3,p2287,True.intro⟩ (by decide +kernel)

theorem p13729 : Nat.Prime 13729 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,2,2,2,2,3,11,13])
    ⟨p2,p2,p2,p2,p2,p3,p11,p13,True.intro⟩ (by decide +kernel)

theorem p13751 : Nat.Prime 13751 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,5,5,5,11])
    ⟨p2,p5,p5,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p13757 : Nat.Prime 13757 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,181])
    ⟨p2,p2,p19,p181,True.intro⟩ (by decide +kernel)

theorem p13759 : Nat.Prime 13759 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,2293])
    ⟨p2,p3,p2293,True.intro⟩ (by decide +kernel)

theorem p13781 : Nat.Prime 13781 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,5,13,53])
    ⟨p2,p2,p5,p13,p53,True.intro⟩ (by decide +kernel)

theorem p13789 : Nat.Prime 13789 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,3,3,383])
    ⟨p2,p2,p3,p3,p383,True.intro⟩ (by decide +kernel)

theorem p13799 : Nat.Prime 13799 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,6899])
    ⟨p2,p6899,True.intro⟩ (by decide +kernel)

theorem p13831 : Nat.Prime 13831 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,5,461])
    ⟨p2,p3,p5,p461,True.intro⟩ (by decide +kernel)

theorem p13841 : Nat.Prime 13841 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,2,5,173])
    ⟨p2,p2,p2,p2,p5,p173,True.intro⟩ (by decide +kernel)

theorem p13859 : Nat.Prime 13859 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,13,13,41])
    ⟨p2,p13,p13,p41,True.intro⟩ (by decide +kernel)

theorem p13873 : Nat.Prime 13873 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,17,17])
    ⟨p2,p2,p2,p2,p3,p17,p17,True.intro⟩ (by decide +kernel)

theorem p13879 : Nat.Prime 13879 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,3,3,257])
    ⟨p2,p3,p3,p3,p257,True.intro⟩ (by decide +kernel)

theorem p13883 : Nat.Prime 13883 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,11,631])
    ⟨p2,p11,p631,True.intro⟩ (by decide +kernel)

theorem p13901 : Nat.Prime 13901 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,5,139])
    ⟨p2,p2,p5,p5,p139,True.intro⟩ (by decide +kernel)

theorem p13903 : Nat.Prime 13903 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,331])
    ⟨p2,p3,p7,p331,True.intro⟩ (by decide +kernel)

theorem p13907 : Nat.Prime 13907 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,17,409])
    ⟨p2,p17,p409,True.intro⟩ (by decide +kernel)

theorem p13913 : Nat.Prime 13913 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,37,47])
    ⟨p2,p2,p2,p37,p47,True.intro⟩ (by decide +kernel)

theorem p13931 : Nat.Prime 13931 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,7,199])
    ⟨p2,p5,p7,p199,True.intro⟩ (by decide +kernel)

theorem p13963 : Nat.Prime 13963 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,13,179])
    ⟨p2,p3,p13,p179,True.intro⟩ (by decide +kernel)

theorem p13967 : Nat.Prime 13967 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,6983])
    ⟨p2,p6983,True.intro⟩ (by decide +kernel)

theorem p13997 : Nat.Prime 13997 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3499])
    ⟨p2,p2,p3499,True.intro⟩ (by decide +kernel)

theorem p14009 : Nat.Prime 14009 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,17,103])
    ⟨p2,p2,p2,p17,p103,True.intro⟩ (by decide +kernel)

theorem p14011 : Nat.Prime 14011 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,467])
    ⟨p2,p3,p5,p467,True.intro⟩ (by decide +kernel)

theorem p14033 : Nat.Prime 14033 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,877])
    ⟨p2,p2,p2,p2,p877,True.intro⟩ (by decide +kernel)

theorem p14051 : Nat.Prime 14051 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,5,281])
    ⟨p2,p5,p5,p281,True.intro⟩ (by decide +kernel)

theorem p14071 : Nat.Prime 14071 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,5,7,67])
    ⟨p2,p3,p5,p7,p67,True.intro⟩ (by decide +kernel)

theorem p14081 : Nat.Prime 14081 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,5,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p11,True.intro⟩ (by decide +kernel)

theorem p14083 : Nat.Prime 14083 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2347])
    ⟨p2,p3,p2347,True.intro⟩ (by decide +kernel)

theorem p14087 : Nat.Prime 14087 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7043])
    ⟨p2,p7043,True.intro⟩ (by decide +kernel)

theorem p14143 : Nat.Prime 14143 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2357])
    ⟨p2,p3,p2357,True.intro⟩ (by decide +kernel)

theorem p14149 : Nat.Prime 14149 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,3,3,131])
    ⟨p2,p2,p3,p3,p3,p131,True.intro⟩ (by decide +kernel)

theorem p14153 : Nat.Prime 14153 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,29,61])
    ⟨p2,p2,p2,p29,p61,True.intro⟩ (by decide +kernel)

theorem p14159 : Nat.Prime 14159 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,7079])
    ⟨p2,p7079,True.intro⟩ (by decide +kernel)

theorem p14173 : Nat.Prime 14173 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1181])
    ⟨p2,p2,p3,p1181,True.intro⟩ (by decide +kernel)

theorem p14177 : Nat.Prime 14177 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,443])
    ⟨p2,p2,p2,p2,p2,p443,True.intro⟩ (by decide +kernel)

theorem p14197 : Nat.Prime 14197 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,3,7,13,13])
    ⟨p2,p2,p3,p7,p13,p13,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
