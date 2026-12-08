import AllSquareTriples
import TripleFullP000
import TripleFullP003
import TripleFullP001
import TripleFullP041
import TripleFullP026
import TripleFullP017
import TripleFullP002
import TripleFullP005
import TripleFullP032
import TripleFullP011
import TripleFullP014
import TripleFullP022
import TripleFullP013
import TripleFullP004
import TripleFullP006
import TripleFullP010
import TripleFullP015
import TripleFullP008
import TripleFullP027

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p196477 : Nat.Prime 196477 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,7,2339])
    ⟨p2,p2,p3,p7,p2339,True.intro⟩ (by decide +kernel)

theorem p196523 : Nat.Prime 196523 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,97,1013])
    ⟨p2,p97,p1013,True.intro⟩ (by decide +kernel)

theorem p196597 : Nat.Prime 196597 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,3,43,127])
    ⟨p2,p2,p3,p3,p43,p127,True.intro⟩ (by decide +kernel)

theorem p196739 : Nat.Prime 196739 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,98369])
    ⟨p2,p98369,True.intro⟩ (by decide +kernel)

theorem p196771 : Nat.Prime 196771 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,7,937])
    ⟨p2,p3,p5,p7,p937,True.intro⟩ (by decide +kernel)

theorem p196873 : Nat.Prime 196873 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,13,631])
    ⟨p2,p2,p2,p3,p13,p631,True.intro⟩ (by decide +kernel)

theorem p197207 : Nat.Prime 197207 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,151,653])
    ⟨p2,p151,p653,True.intro⟩ (by decide +kernel)

theorem p197341 : Nat.Prime 197341 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,11,13,23])
    ⟨p2,p2,p3,p5,p11,p13,p23,True.intro⟩ (by decide +kernel)

theorem p197521 : Nat.Prime 197521 :=
  prime_packet (g:=23) (width:=19) (qs:=[2,2,2,2,3,5,823])
    ⟨p2,p2,p2,p2,p3,p5,p823,True.intro⟩ (by decide +kernel)

theorem p197711 : Nat.Prime 197711 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,5,17,1163])
    ⟨p2,p5,p17,p1163,True.intro⟩ (by decide +kernel)

theorem p198223 : Nat.Prime 198223 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,33037])
    ⟨p2,p3,p33037,True.intro⟩ (by decide +kernel)

theorem p198323 : Nat.Prime 198323 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,17,19,307])
    ⟨p2,p17,p19,p307,True.intro⟩ (by decide +kernel)

theorem p198349 : Nat.Prime 198349 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,16529])
    ⟨p2,p2,p3,p16529,True.intro⟩ (by decide +kernel)

theorem p198971 : Nat.Prime 198971 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,101,197])
    ⟨p2,p5,p101,p197,True.intro⟩ (by decide +kernel)

theorem p199207 : Nat.Prime 199207 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,3,7,17,31])
    ⟨p2,p3,p3,p3,p7,p17,p31,True.intro⟩ (by decide +kernel)

theorem p199247 : Nat.Prime 199247 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,99623])
    ⟨p2,p99623,True.intro⟩ (by decide +kernel)

theorem p199673 : Nat.Prime 199673 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,11,2269])
    ⟨p2,p2,p2,p11,p2269,True.intro⟩ (by decide +kernel)

theorem p199687 : Nat.Prime 199687 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,23,1447])
    ⟨p2,p3,p23,p1447,True.intro⟩ (by decide +kernel)

theorem p199777 : Nat.Prime 199777 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,2,2,3,2081])
    ⟨p2,p2,p2,p2,p2,p3,p2081,True.intro⟩ (by decide +kernel)

theorem p199999 : Nat.Prime 199999 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,41,271])
    ⟨p2,p3,p3,p41,p271,True.intro⟩ (by decide +kernel)

theorem p200009 : Nat.Prime 200009 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,23,1087])
    ⟨p2,p2,p2,p23,p1087,True.intro⟩ (by decide +kernel)

theorem p200017 : Nat.Prime 200017 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,3,3,3,463])
    ⟨p2,p2,p2,p2,p3,p3,p3,p463,True.intro⟩ (by decide +kernel)

theorem p200033 : Nat.Prime 200033 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,7,19,47])
    ⟨p2,p2,p2,p2,p2,p7,p19,p47,True.intro⟩ (by decide +kernel)

theorem p200063 : Nat.Prime 200063 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,67,1493])
    ⟨p2,p67,p1493,True.intro⟩ (by decide +kernel)

theorem p200341 : Nat.Prime 200341 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,3,5,7,53])
    ⟨p2,p2,p3,p3,p3,p5,p7,p53,True.intro⟩ (by decide +kernel)

theorem p200351 : Nat.Prime 200351 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,5,4007])
    ⟨p2,p5,p5,p4007,True.intro⟩ (by decide +kernel)

theorem p200483 : Nat.Prime 200483 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,59,1699])
    ⟨p2,p59,p1699,True.intro⟩ (by decide +kernel)

theorem p200867 : Nat.Prime 200867 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,67,1499])
    ⟨p2,p67,p1499,True.intro⟩ (by decide +kernel)

theorem p200909 : Nat.Prime 200909 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,50227])
    ⟨p2,p2,p50227,True.intro⟩ (by decide +kernel)

theorem p200927 : Nat.Prime 200927 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,9133])
    ⟨p2,p11,p9133,True.intro⟩ (by decide +kernel)

theorem p201329 : Nat.Prime 201329 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,12583])
    ⟨p2,p2,p2,p2,p12583,True.intro⟩ (by decide +kernel)

theorem p201403 : Nat.Prime 201403 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,67,167])
    ⟨p2,p3,p3,p67,p167,True.intro⟩ (by decide +kernel)

theorem p201413 : Nat.Prime 201413 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,43,1171])
    ⟨p2,p2,p43,p1171,True.intro⟩ (by decide +kernel)

theorem p201451 : Nat.Prime 201451 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,5,17,79])
    ⟨p2,p3,p5,p5,p17,p79,True.intro⟩ (by decide +kernel)

theorem p201557 : Nat.Prime 201557 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,41,1229])
    ⟨p2,p2,p41,p1229,True.intro⟩ (by decide +kernel)

theorem p201667 : Nat.Prime 201667 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,19,29,61])
    ⟨p2,p3,p19,p29,p61,True.intro⟩ (by decide +kernel)

theorem p201787 : Nat.Prime 201787 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,13,13,199])
    ⟨p2,p3,p13,p13,p199,True.intro⟩ (by decide +kernel)

theorem p201791 : Nat.Prime 201791 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,17,1187])
    ⟨p2,p5,p17,p1187,True.intro⟩ (by decide +kernel)

theorem p201823 : Nat.Prime 201823 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,33637])
    ⟨p2,p3,p33637,True.intro⟩ (by decide +kernel)

theorem p202031 : Nat.Prime 202031 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,89,227])
    ⟨p2,p5,p89,p227,True.intro⟩ (by decide +kernel)

theorem p202409 : Nat.Prime 202409 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,25301])
    ⟨p2,p2,p2,p25301,True.intro⟩ (by decide +kernel)

theorem p202519 : Nat.Prime 202519 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,11251])
    ⟨p2,p3,p3,p11251,True.intro⟩ (by decide +kernel)

theorem p202577 : Nat.Prime 202577 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,11,1151])
    ⟨p2,p2,p2,p2,p11,p1151,True.intro⟩ (by decide +kernel)

theorem p202591 : Nat.Prime 202591 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,2251])
    ⟨p2,p3,p3,p5,p2251,True.intro⟩ (by decide +kernel)

theorem p202817 : Nat.Prime 202817 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,3169])
    ⟨p2,p2,p2,p2,p2,p2,p3169,True.intro⟩ (by decide +kernel)

theorem p202931 : Nat.Prime 202931 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,5,7,13,223])
    ⟨p2,p5,p7,p13,p223,True.intro⟩ (by decide +kernel)

theorem p202999 : Nat.Prime 202999 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,23,1471])
    ⟨p2,p3,p23,p1471,True.intro⟩ (by decide +kernel)

theorem p203117 : Nat.Prime 203117 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,29,103])
    ⟨p2,p2,p17,p29,p103,True.intro⟩ (by decide +kernel)

theorem p203233 : Nat.Prime 203233 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,2,2,3,29,73])
    ⟨p2,p2,p2,p2,p2,p3,p29,p73,True.intro⟩ (by decide +kernel)

theorem p203953 : Nat.Prime 203953 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,2,3,7,607])
    ⟨p2,p2,p2,p2,p3,p7,p607,True.intro⟩ (by decide +kernel)

theorem p204047 : Nat.Prime 204047 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,102023])
    ⟨p2,p102023,True.intro⟩ (by decide +kernel)

theorem p204101 : Nat.Prime 204101 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,5,13,157])
    ⟨p2,p2,p5,p5,p13,p157,True.intro⟩ (by decide +kernel)

theorem p204143 : Nat.Prime 204143 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,102071])
    ⟨p2,p102071,True.intro⟩ (by decide +kernel)

theorem p204301 : Nat.Prime 204301 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,5,5,227])
    ⟨p2,p2,p3,p3,p5,p5,p227,True.intro⟩ (by decide +kernel)

theorem p204583 : Nat.Prime 204583 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,3,7,4871])
    ⟨p2,p3,p7,p4871,True.intro⟩ (by decide +kernel)

theorem p204983 : Nat.Prime 204983 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,113,907])
    ⟨p2,p113,p907,True.intro⟩ (by decide +kernel)

theorem p205033 : Nat.Prime 205033 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,8543])
    ⟨p2,p2,p2,p3,p8543,True.intro⟩ (by decide +kernel)

theorem p205111 : Nat.Prime 205111 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,43,53])
    ⟨p2,p3,p3,p5,p43,p53,True.intro⟩ (by decide +kernel)

theorem p205427 : Nat.Prime 205427 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,13,7901])
    ⟨p2,p13,p7901,True.intro⟩ (by decide +kernel)

theorem p205493 : Nat.Prime 205493 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,7,41,179])
    ⟨p2,p2,p7,p41,p179,True.intro⟩ (by decide +kernel)

theorem p205633 : Nat.Prime 205633 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,2,2,2,3,3,3,7,17])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7,p17,True.intro⟩ (by decide +kernel)

theorem p205957 : Nat.Prime 205957 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,1907])
    ⟨p2,p2,p3,p3,p3,p1907,True.intro⟩ (by decide +kernel)

theorem p205981 : Nat.Prime 205981 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,3433])
    ⟨p2,p2,p3,p5,p3433,True.intro⟩ (by decide +kernel)

theorem p206191 : Nat.Prime 206191 :=
  prime_packet (g:=12) (width:=19) (qs:=[2,3,3,5,29,79])
    ⟨p2,p3,p3,p5,p29,p79,True.intro⟩ (by decide +kernel)

theorem p206341 : Nat.Prime 206341 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,19,181])
    ⟨p2,p2,p3,p5,p19,p181,True.intro⟩ (by decide +kernel)

theorem p206407 : Nat.Prime 206407 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,11467])
    ⟨p2,p3,p3,p11467,True.intro⟩ (by decide +kernel)

theorem p206489 : Nat.Prime 206489 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,53,487])
    ⟨p2,p2,p2,p53,p487,True.intro⟩ (by decide +kernel)

theorem p206603 : Nat.Prime 206603 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,9391])
    ⟨p2,p11,p9391,True.intro⟩ (by decide +kernel)

theorem p206911 : Nat.Prime 206911 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,5,11,11,19])
    ⟨p2,p3,p3,p5,p11,p11,p19,True.intro⟩ (by decide +kernel)

theorem p206917 : Nat.Prime 206917 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,43,401])
    ⟨p2,p2,p3,p43,p401,True.intro⟩ (by decide +kernel)

theorem p207041 : Nat.Prime 207041 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,5,647])
    ⟨p2,p2,p2,p2,p2,p2,p5,p647,True.intro⟩ (by decide +kernel)

theorem p207139 : Nat.Prime 207139 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,19,23,79])
    ⟨p2,p3,p19,p23,p79,True.intro⟩ (by decide +kernel)

theorem p207287 : Nat.Prime 207287 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,103643])
    ⟨p2,p103643,True.intro⟩ (by decide +kernel)

theorem p207967 : Nat.Prime 207967 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,11,23,137])
    ⟨p2,p3,p11,p23,p137,True.intro⟩ (by decide +kernel)

theorem p208049 : Nat.Prime 208049 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,13003])
    ⟨p2,p2,p2,p2,p13003,True.intro⟩ (by decide +kernel)

theorem p208231 : Nat.Prime 208231 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,11,631])
    ⟨p2,p3,p5,p11,p631,True.intro⟩ (by decide +kernel)

theorem p208279 : Nat.Prime 208279 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,3,3,3,7,19,29])
    ⟨p2,p3,p3,p3,p7,p19,p29,True.intro⟩ (by decide +kernel)

theorem p208283 : Nat.Prime 208283 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,223,467])
    ⟨p2,p223,p467,True.intro⟩ (by decide +kernel)

theorem p208291 : Nat.Prime 208291 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,53,131])
    ⟨p2,p3,p5,p53,p131,True.intro⟩ (by decide +kernel)

theorem p208457 : Nat.Prime 208457 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,71,367])
    ⟨p2,p2,p2,p71,p367,True.intro⟩ (by decide +kernel)

theorem p208511 : Nat.Prime 208511 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,29,719])
    ⟨p2,p5,p29,p719,True.intro⟩ (by decide +kernel)

theorem p208627 : Nat.Prime 208627 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,11,29,109])
    ⟨p2,p3,p11,p29,p109,True.intro⟩ (by decide +kernel)

theorem p208631 : Nat.Prime 208631 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,31,673])
    ⟨p2,p5,p31,p673,True.intro⟩ (by decide +kernel)

theorem p208673 : Nat.Prime 208673 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,6521])
    ⟨p2,p2,p2,p2,p2,p6521,True.intro⟩ (by decide +kernel)

theorem p208843 : Nat.Prime 208843 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,34807])
    ⟨p2,p3,p34807,True.intro⟩ (by decide +kernel)

theorem p209543 : Nat.Prime 209543 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,17,6163])
    ⟨p2,p17,p6163,True.intro⟩ (by decide +kernel)

theorem p209563 : Nat.Prime 209563 :=
  prime_packet (g:=26) (width:=19) (qs:=[2,3,53,659])
    ⟨p2,p3,p53,p659,True.intro⟩ (by decide +kernel)

theorem p209801 : Nat.Prime 209801 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,5,1049])
    ⟨p2,p2,p2,p5,p5,p1049,True.intro⟩ (by decide +kernel)

theorem p209819 : Nat.Prime 209819 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,7,2141])
    ⟨p2,p7,p7,p2141,True.intro⟩ (by decide +kernel)

theorem p210257 : Nat.Prime 210257 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,17,773])
    ⟨p2,p2,p2,p2,p17,p773,True.intro⟩ (by decide +kernel)

theorem p210277 : Nat.Prime 210277 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3,3,11,59])
    ⟨p2,p2,p3,p3,p3,p3,p11,p59,True.intro⟩ (by decide +kernel)

theorem p210407 : Nat.Prime 210407 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,7,7,19,113])
    ⟨p2,p7,p7,p19,p113,True.intro⟩ (by decide +kernel)

theorem p210481 : Nat.Prime 210481 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,5,877])
    ⟨p2,p2,p2,p2,p3,p5,p877,True.intro⟩ (by decide +kernel)

theorem p210901 : Nat.Prime 210901 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,5,19,37])
    ⟨p2,p2,p3,p5,p5,p19,p37,True.intro⟩ (by decide +kernel)

theorem p210907 : Nat.Prime 210907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,11717])
    ⟨p2,p3,p3,p11717,True.intro⟩ (by decide +kernel)

theorem p211039 : Nat.Prime 211039 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,17,2069])
    ⟨p2,p3,p17,p2069,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
