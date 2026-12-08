import AllSquareTriples
import TripleFullP000
import TripleFullP020
import TripleFullP004
import TripleFullP024
import TripleFullP036
import TripleFullP001
import TripleFullP027
import TripleFullP010
import TripleFullP022
import TripleFullP003
import TripleFullP046
import TripleFullP031
import TripleFullP002
import TripleFullP016
import TripleFullP037
import TripleFullP019
import TripleFullP015
import TripleFullP017
import TripleFullP032
import TripleFullP007
import TripleFullP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p283487 : Nat.Prime 283487 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,20249])
    ⟨p2,p7,p20249,True.intro⟩ (by decide +kernel)

theorem p283637 : Nat.Prime 283637 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,23,3083])
    ⟨p2,p2,p23,p3083,True.intro⟩ (by decide +kernel)

theorem p283669 : Nat.Prime 283669 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,7,11,307])
    ⟨p2,p2,p3,p7,p11,p307,True.intro⟩ (by decide +kernel)

theorem p283813 : Nat.Prime 283813 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,67,353])
    ⟨p2,p2,p3,p67,p353,True.intro⟩ (by decide +kernel)

theorem p284111 : Nat.Prime 284111 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,5,28411])
    ⟨p2,p5,p28411,True.intro⟩ (by decide +kernel)

theorem p284237 : Nat.Prime 284237 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,71059])
    ⟨p2,p2,p71059,True.intro⟩ (by decide +kernel)

theorem p284483 : Nat.Prime 284483 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,67,193])
    ⟨p2,p11,p67,p193,True.intro⟩ (by decide +kernel)

theorem p284633 : Nat.Prime 284633 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,47,757])
    ⟨p2,p2,p2,p47,p757,True.intro⟩ (by decide +kernel)

theorem p284729 : Nat.Prime 284729 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,35591])
    ⟨p2,p2,p2,p35591,True.intro⟩ (by decide +kernel)

theorem p284777 : Nat.Prime 284777 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,35597])
    ⟨p2,p2,p2,p35597,True.intro⟩ (by decide +kernel)

theorem p284819 : Nat.Prime 284819 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,17,8377])
    ⟨p2,p17,p8377,True.intro⟩ (by decide +kernel)

theorem p285469 : Nat.Prime 285469 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,23789])
    ⟨p2,p2,p3,p23789,True.intro⟩ (by decide +kernel)

theorem p285997 : Nat.Prime 285997 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,23833])
    ⟨p2,p2,p3,p23833,True.intro⟩ (by decide +kernel)

theorem p287179 : Nat.Prime 287179 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,23,2081])
    ⟨p2,p3,p23,p2081,True.intro⟩ (by decide +kernel)

theorem p287219 : Nat.Prime 287219 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,143609])
    ⟨p2,p143609,True.intro⟩ (by decide +kernel)

theorem p287321 : Nat.Prime 287321 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,11,653])
    ⟨p2,p2,p2,p5,p11,p653,True.intro⟩ (by decide +kernel)

theorem p287701 : Nat.Prime 287701 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,5,5,7,137])
    ⟨p2,p2,p3,p5,p5,p7,p137,True.intro⟩ (by decide +kernel)

theorem p287863 : Nat.Prime 287863 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,47977])
    ⟨p2,p3,p47977,True.intro⟩ (by decide +kernel)

theorem p288007 : Nat.Prime 288007 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,23,2087])
    ⟨p2,p3,p23,p2087,True.intro⟩ (by decide +kernel)

theorem p288307 : Nat.Prime 288307 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,19,281])
    ⟨p2,p3,p3,p3,p19,p281,True.intro⟩ (by decide +kernel)

theorem p288413 : Nat.Prime 288413 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,72103])
    ⟨p2,p2,p72103,True.intro⟩ (by decide +kernel)

theorem p288539 : Nat.Prime 288539 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,89,1621])
    ⟨p2,p89,p1621,True.intro⟩ (by decide +kernel)

theorem p289001 : Nat.Prime 289001 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,5,5,17,17])
    ⟨p2,p2,p2,p5,p5,p5,p17,p17,True.intro⟩ (by decide +kernel)

theorem p289039 : Nat.Prime 289039 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,67,719])
    ⟨p2,p3,p67,p719,True.intro⟩ (by decide +kernel)

theorem p289171 : Nat.Prime 289171 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,3,3,5,7,17])
    ⟨p2,p3,p3,p3,p3,p3,p5,p7,p17,True.intro⟩ (by decide +kernel)

theorem p289193 : Nat.Prime 289193 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,37,977])
    ⟨p2,p2,p2,p37,p977,True.intro⟩ (by decide +kernel)

theorem p289297 : Nat.Prime 289297 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,3,7,7,41])
    ⟨p2,p2,p2,p2,p3,p3,p7,p7,p41,True.intro⟩ (by decide +kernel)

theorem p289309 : Nat.Prime 289309 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,24109])
    ⟨p2,p2,p3,p24109,True.intro⟩ (by decide +kernel)

theorem p289477 : Nat.Prime 289477 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,11,17,43])
    ⟨p2,p2,p3,p3,p11,p17,p43,True.intro⟩ (by decide +kernel)

theorem p289559 : Nat.Prime 289559 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,144779])
    ⟨p2,p144779,True.intro⟩ (by decide +kernel)

theorem p290057 : Nat.Prime 290057 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,13,2789])
    ⟨p2,p2,p2,p13,p2789,True.intro⟩ (by decide +kernel)

theorem p290119 : Nat.Prime 290119 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,48353])
    ⟨p2,p3,p48353,True.intro⟩ (by decide +kernel)

theorem p290141 : Nat.Prime 290141 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,89,163])
    ⟨p2,p2,p5,p89,p163,True.intro⟩ (by decide +kernel)

theorem p290209 : Nat.Prime 290209 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,3,3023])
    ⟨p2,p2,p2,p2,p2,p3,p3023,True.intro⟩ (by decide +kernel)

theorem p290861 : Nat.Prime 290861 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,14543])
    ⟨p2,p2,p5,p14543,True.intro⟩ (by decide +kernel)

theorem p291253 : Nat.Prime 291253 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,13,1867])
    ⟨p2,p2,p3,p13,p1867,True.intro⟩ (by decide +kernel)

theorem p291899 : Nat.Prime 291899 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,145949])
    ⟨p2,p145949,True.intro⟩ (by decide +kernel)

theorem p292069 : Nat.Prime 292069 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,3,7,19,61])
    ⟨p2,p2,p3,p3,p7,p19,p61,True.intro⟩ (by decide +kernel)

theorem p292157 : Nat.Prime 292157 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,73039])
    ⟨p2,p2,p73039,True.intro⟩ (by decide +kernel)

theorem p292661 : Nat.Prime 292661 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,14633])
    ⟨p2,p2,p5,p14633,True.intro⟩ (by decide +kernel)

theorem p292727 : Nat.Prime 292727 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,7,29,103])
    ⟨p2,p7,p7,p29,p103,True.intro⟩ (by decide +kernel)

theorem p293633 : Nat.Prime 293633 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,2,2,2,31,37])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p31,p37,True.intro⟩ (by decide +kernel)

theorem p293749 : Nat.Prime 293749 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,7,13,269])
    ⟨p2,p2,p3,p7,p13,p269,True.intro⟩ (by decide +kernel)

theorem p294397 : Nat.Prime 294397 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,24533])
    ⟨p2,p2,p3,p24533,True.intro⟩ (by decide +kernel)

theorem p295313 : Nat.Prime 295313 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,18457])
    ⟨p2,p2,p2,p2,p18457,True.intro⟩ (by decide +kernel)

theorem p295703 : Nat.Prime 295703 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,13441])
    ⟨p2,p11,p13441,True.intro⟩ (by decide +kernel)

theorem p295777 : Nat.Prime 295777 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,2,3,3,13,79])
    ⟨p2,p2,p2,p2,p2,p3,p3,p13,p79,True.intro⟩ (by decide +kernel)

theorem p296353 : Nat.Prime 296353 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,3,3,3,7,7,7])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p7,p7,p7,True.intro⟩ (by decide +kernel)

theorem p296363 : Nat.Prime 296363 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,19,709])
    ⟨p2,p11,p19,p709,True.intro⟩ (by decide +kernel)

theorem p296767 : Nat.Prime 296767 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,3,16487])
    ⟨p2,p3,p3,p16487,True.intro⟩ (by decide +kernel)

theorem p297023 : Nat.Prime 297023 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,11,23,587])
    ⟨p2,p11,p23,p587,True.intro⟩ (by decide +kernel)

theorem p297257 : Nat.Prime 297257 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,73,509])
    ⟨p2,p2,p2,p73,p509,True.intro⟩ (by decide +kernel)

theorem p297533 : Nat.Prime 297533 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,74383])
    ⟨p2,p2,p74383,True.intro⟩ (by decide +kernel)

theorem p297779 : Nat.Prime 297779 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,13,13,881])
    ⟨p2,p13,p13,p881,True.intro⟩ (by decide +kernel)

theorem p297889 : Nat.Prime 297889 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,2,2,3,29,107])
    ⟨p2,p2,p2,p2,p2,p3,p29,p107,True.intro⟩ (by decide +kernel)

theorem p298099 : Nat.Prime 298099 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,16561])
    ⟨p2,p3,p3,p16561,True.intro⟩ (by decide +kernel)

theorem p298349 : Nat.Prime 298349 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,74587])
    ⟨p2,p2,p74587,True.intro⟩ (by decide +kernel)

theorem p298513 : Nat.Prime 298513 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,3,3,691])
    ⟨p2,p2,p2,p2,p3,p3,p3,p691,True.intro⟩ (by decide +kernel)

theorem p298799 : Nat.Prime 298799 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,149399])
    ⟨p2,p149399,True.intro⟩ (by decide +kernel)

theorem p298817 : Nat.Prime 298817 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,7,23,29])
    ⟨p2,p2,p2,p2,p2,p2,p7,p23,p29,True.intro⟩ (by decide +kernel)

theorem p298937 : Nat.Prime 298937 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,11,43,79])
    ⟨p2,p2,p2,p11,p43,p79,True.intro⟩ (by decide +kernel)

theorem p299029 : Nat.Prime 299029 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,24919])
    ⟨p2,p2,p3,p24919,True.intro⟩ (by decide +kernel)

theorem p299389 : Nat.Prime 299389 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,61,409])
    ⟨p2,p2,p3,p61,p409,True.intro⟩ (by decide +kernel)

theorem p299743 : Nat.Prime 299743 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,49957])
    ⟨p2,p3,p49957,True.intro⟩ (by decide +kernel)

theorem p299861 : Nat.Prime 299861 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,11,29,47])
    ⟨p2,p2,p5,p11,p29,p47,True.intro⟩ (by decide +kernel)

theorem p300017 : Nat.Prime 300017 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,17,1103])
    ⟨p2,p2,p2,p2,p17,p1103,True.intro⟩ (by decide +kernel)

theorem p300229 : Nat.Prime 300229 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,3,127,197])
    ⟨p2,p2,p3,p127,p197,True.intro⟩ (by decide +kernel)

theorem p300319 : Nat.Prime 300319 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,50053])
    ⟨p2,p3,p50053,True.intro⟩ (by decide +kernel)

theorem p300719 : Nat.Prime 300719 :=
  prime_packet (g:=19) (width:=20) (qs:=[2,11,13669])
    ⟨p2,p11,p13669,True.intro⟩ (by decide +kernel)

theorem p301153 : Nat.Prime 301153 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,3,3137])
    ⟨p2,p2,p2,p2,p2,p3,p3137,True.intro⟩ (by decide +kernel)

theorem p301319 : Nat.Prime 301319 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,150659])
    ⟨p2,p150659,True.intro⟩ (by decide +kernel)

theorem p301841 : Nat.Prime 301841 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,5,7,7,7,11])
    ⟨p2,p2,p2,p2,p5,p7,p7,p7,p11,True.intro⟩ (by decide +kernel)

theorem p302189 : Nat.Prime 302189 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,31,2437])
    ⟨p2,p2,p31,p2437,True.intro⟩ (by decide +kernel)

theorem p302399 : Nat.Prime 302399 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,47,3217])
    ⟨p2,p47,p3217,True.intro⟩ (by decide +kernel)

theorem p303011 : Nat.Prime 303011 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,157,193])
    ⟨p2,p5,p157,p193,True.intro⟩ (by decide +kernel)

theorem p303073 : Nat.Prime 303073 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,3,7,11,41])
    ⟨p2,p2,p2,p2,p2,p3,p7,p11,p41,True.intro⟩ (by decide +kernel)

theorem p303089 : Nat.Prime 303089 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,19,997])
    ⟨p2,p2,p2,p2,p19,p997,True.intro⟩ (by decide +kernel)

theorem p303157 : Nat.Prime 303157 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,3,7,401])
    ⟨p2,p2,p3,p3,p3,p7,p401,True.intro⟩ (by decide +kernel)

theorem p303781 : Nat.Prime 303781 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,5,61,83])
    ⟨p2,p2,p3,p5,p61,p83,True.intro⟩ (by decide +kernel)

theorem p304067 : Nat.Prime 304067 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,37,587])
    ⟨p2,p7,p37,p587,True.intro⟩ (by decide +kernel)

theorem p304069 : Nat.Prime 304069 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,25339])
    ⟨p2,p2,p3,p25339,True.intro⟩ (by decide +kernel)

theorem p304211 : Nat.Prime 304211 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,29,1049])
    ⟨p2,p5,p29,p1049,True.intro⟩ (by decide +kernel)

theorem p304517 : Nat.Prime 304517 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,76129])
    ⟨p2,p2,p76129,True.intro⟩ (by decide +kernel)

theorem p304687 : Nat.Prime 304687 :=
  prime_packet (g:=21) (width:=20) (qs:=[2,3,3,16927])
    ⟨p2,p3,p3,p16927,True.intro⟩ (by decide +kernel)

theorem p304757 : Nat.Prime 304757 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,61,1249])
    ⟨p2,p2,p61,p1249,True.intro⟩ (by decide +kernel)

theorem p305101 : Nat.Prime 305101 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,3,3,3,5,5,113])
    ⟨p2,p2,p3,p3,p3,p5,p5,p113,True.intro⟩ (by decide +kernel)

theorem p305237 : Nat.Prime 305237 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,137,557])
    ⟨p2,p2,p137,p557,True.intro⟩ (by decide +kernel)

theorem p305401 : Nat.Prime 305401 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,5,5,509])
    ⟨p2,p2,p2,p3,p5,p5,p509,True.intro⟩ (by decide +kernel)

theorem p305477 : Nat.Prime 305477 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,76369])
    ⟨p2,p2,p76369,True.intro⟩ (by decide +kernel)

theorem p305479 : Nat.Prime 305479 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,3,3,5657])
    ⟨p2,p3,p3,p3,p5657,True.intro⟩ (by decide +kernel)

theorem p305917 : Nat.Prime 305917 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,13,37,53])
    ⟨p2,p2,p3,p13,p37,p53,True.intro⟩ (by decide +kernel)

theorem p306359 : Nat.Prime 306359 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,13,11783])
    ⟨p2,p13,p11783,True.intro⟩ (by decide +kernel)

theorem p306517 : Nat.Prime 306517 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,7,41,89])
    ⟨p2,p2,p3,p7,p41,p89,True.intro⟩ (by decide +kernel)

theorem p306883 : Nat.Prime 306883 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,5683])
    ⟨p2,p3,p3,p3,p5683,True.intro⟩ (by decide +kernel)

theorem p306949 : Nat.Prime 306949 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,25579])
    ⟨p2,p2,p3,p25579,True.intro⟩ (by decide +kernel)

theorem p307121 : Nat.Prime 307121 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,5,11,349])
    ⟨p2,p2,p2,p2,p5,p11,p349,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
