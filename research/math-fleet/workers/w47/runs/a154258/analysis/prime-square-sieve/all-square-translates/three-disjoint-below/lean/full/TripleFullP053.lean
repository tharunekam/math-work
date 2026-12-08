import AllSquareTriples
import TripleFullP000
import TripleFullP005
import TripleFullP044
import TripleFullP001
import TripleFullP012
import TripleFullP004
import TripleFullP002
import TripleFullP029
import TripleFullP003
import TripleFullP020
import TripleFullP022
import TripleFullP015
import TripleFullP035
import TripleFullP023
import TripleFullP010
import TripleFullP006
import TripleFullP016
import TripleFullP013
import TripleFullP007
import TripleFullP017
import TripleFullP008
import TripleFullP026
import TripleFullP011

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p245771 : Nat.Prime 245771 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,7,3511])
    ⟨p2,p5,p7,p3511,True.intro⟩ (by decide +kernel)

theorem p246017 : Nat.Prime 246017 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,2,31,31])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p31,p31,True.intro⟩ (by decide +kernel)

theorem p246119 : Nat.Prime 246119 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,123059])
    ⟨p2,p123059,True.intro⟩ (by decide +kernel)

theorem p246469 : Nat.Prime 246469 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,19,23,47])
    ⟨p2,p2,p3,p19,p23,p47,True.intro⟩ (by decide +kernel)

theorem p247241 : Nat.Prime 247241 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,7,883])
    ⟨p2,p2,p2,p5,p7,p883,True.intro⟩ (by decide +kernel)

theorem p247369 : Nat.Prime 247369 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,3,11,937])
    ⟨p2,p2,p2,p3,p11,p937,True.intro⟩ (by decide +kernel)

theorem p247651 : Nat.Prime 247651 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,5,13,127])
    ⟨p2,p3,p5,p5,p13,p127,True.intro⟩ (by decide +kernel)

theorem p247781 : Nat.Prime 247781 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,13,953])
    ⟨p2,p2,p5,p13,p953,True.intro⟩ (by decide +kernel)

theorem p248089 : Nat.Prime 248089 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,2,2,3,10337])
    ⟨p2,p2,p2,p3,p10337,True.intro⟩ (by decide +kernel)

theorem p248179 : Nat.Prime 248179 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,7,19,311])
    ⟨p2,p3,p7,p19,p311,True.intro⟩ (by decide +kernel)

theorem p248267 : Nat.Prime 248267 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,124133])
    ⟨p2,p124133,True.intro⟩ (by decide +kernel)

theorem p248537 : Nat.Prime 248537 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,47,661])
    ⟨p2,p2,p2,p47,p661,True.intro⟩ (by decide +kernel)

theorem p248587 : Nat.Prime 248587 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,13,3187])
    ⟨p2,p3,p13,p3187,True.intro⟩ (by decide +kernel)

theorem p249133 : Nat.Prime 249133 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,13,1597])
    ⟨p2,p2,p3,p13,p1597,True.intro⟩ (by decide +kernel)

theorem p249181 : Nat.Prime 249181 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,5,4153])
    ⟨p2,p2,p3,p5,p4153,True.intro⟩ (by decide +kernel)

theorem p249397 : Nat.Prime 249397 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,7,2969])
    ⟨p2,p2,p3,p7,p2969,True.intro⟩ (by decide +kernel)

theorem p249421 : Nat.Prime 249421 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,5,4157])
    ⟨p2,p2,p3,p5,p4157,True.intro⟩ (by decide +kernel)

theorem p249703 : Nat.Prime 249703 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,41617])
    ⟨p2,p3,p41617,True.intro⟩ (by decide +kernel)

theorem p249859 : Nat.Prime 249859 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,7,661])
    ⟨p2,p3,p3,p3,p7,p661,True.intro⟩ (by decide +kernel)

theorem p249911 : Nat.Prime 249911 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,67,373])
    ⟨p2,p5,p67,p373,True.intro⟩ (by decide +kernel)

theorem p251483 : Nat.Prime 251483 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,11,23,71])
    ⟨p2,p7,p11,p23,p71,True.intro⟩ (by decide +kernel)

theorem p251623 : Nat.Prime 251623 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,3,3,7,1997])
    ⟨p2,p3,p3,p7,p1997,True.intro⟩ (by decide +kernel)

theorem p251791 : Nat.Prime 251791 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,7,11,109])
    ⟨p2,p3,p5,p7,p11,p109,True.intro⟩ (by decide +kernel)

theorem p252013 : Nat.Prime 252013 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,21001])
    ⟨p2,p2,p3,p21001,True.intro⟩ (by decide +kernel)

theorem p252181 : Nat.Prime 252181 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,3,5,467])
    ⟨p2,p2,p3,p3,p3,p5,p467,True.intro⟩ (by decide +kernel)

theorem p252401 : Nat.Prime 252401 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,5,5,631])
    ⟨p2,p2,p2,p2,p5,p5,p631,True.intro⟩ (by decide +kernel)

theorem p252431 : Nat.Prime 252431 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,25243])
    ⟨p2,p5,p25243,True.intro⟩ (by decide +kernel)

theorem p252893 : Nat.Prime 252893 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,17,3719])
    ⟨p2,p2,p17,p3719,True.intro⟩ (by decide +kernel)

theorem p252979 : Nat.Prime 252979 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,11,3833])
    ⟨p2,p3,p11,p3833,True.intro⟩ (by decide +kernel)

theorem p253367 : Nat.Prime 253367 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,126683])
    ⟨p2,p126683,True.intro⟩ (by decide +kernel)

theorem p253567 : Nat.Prime 253567 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,14087])
    ⟨p2,p3,p3,p14087,True.intro⟩ (by decide +kernel)

theorem p253801 : Nat.Prime 253801 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,2,2,3,3,3,5,5,47])
    ⟨p2,p2,p2,p3,p3,p3,p5,p5,p47,True.intro⟩ (by decide +kernel)

theorem p254699 : Nat.Prime 254699 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,347,367])
    ⟨p2,p347,p367,True.intro⟩ (by decide +kernel)

theorem p254783 : Nat.Prime 254783 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,37,313])
    ⟨p2,p11,p37,p313,True.intro⟩ (by decide +kernel)

theorem p254791 : Nat.Prime 254791 :=
  prime_packet (g:=12) (width:=19) (qs:=[2,3,3,5,19,149])
    ⟨p2,p3,p3,p5,p19,p149,True.intro⟩ (by decide +kernel)

theorem p255179 : Nat.Prime 255179 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,7,11,1657])
    ⟨p2,p7,p11,p1657,True.intro⟩ (by decide +kernel)

theorem p255247 : Nat.Prime 255247 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,19,2239])
    ⟨p2,p3,p19,p2239,True.intro⟩ (by decide +kernel)

theorem p255413 : Nat.Prime 255413 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,63853])
    ⟨p2,p2,p63853,True.intro⟩ (by decide +kernel)

theorem p255419 : Nat.Prime 255419 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,127709])
    ⟨p2,p127709,True.intro⟩ (by decide +kernel)

theorem p255613 : Nat.Prime 255613 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,7,17,179])
    ⟨p2,p2,p3,p7,p17,p179,True.intro⟩ (by decide +kernel)

theorem p255859 : Nat.Prime 255859 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,42643])
    ⟨p2,p3,p42643,True.intro⟩ (by decide +kernel)

theorem p256093 : Nat.Prime 256093 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,21341])
    ⟨p2,p2,p3,p21341,True.intro⟩ (by decide +kernel)

theorem p256423 : Nat.Prime 256423 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,42737])
    ⟨p2,p3,p42737,True.intro⟩ (by decide +kernel)

theorem p256687 : Nat.Prime 256687 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,179,239])
    ⟨p2,p3,p179,p239,True.intro⟩ (by decide +kernel)

theorem p256873 : Nat.Prime 256873 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,7,11,139])
    ⟨p2,p2,p2,p3,p7,p11,p139,True.intro⟩ (by decide +kernel)

theorem p257077 : Nat.Prime 257077 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,3,37,193])
    ⟨p2,p2,p3,p3,p37,p193,True.intro⟩ (by decide +kernel)

theorem p257107 : Nat.Prime 257107 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,73,587])
    ⟨p2,p3,p73,p587,True.intro⟩ (by decide +kernel)

theorem p257171 : Nat.Prime 257171 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,25717])
    ⟨p2,p5,p25717,True.intro⟩ (by decide +kernel)

theorem p257177 : Nat.Prime 257177 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,17,31,61])
    ⟨p2,p2,p2,p17,p31,p61,True.intro⟩ (by decide +kernel)

theorem p257249 : Nat.Prime 257249 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,8039])
    ⟨p2,p2,p2,p2,p2,p8039,True.intro⟩ (by decide +kernel)

theorem p257321 : Nat.Prime 257321 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,7,919])
    ⟨p2,p2,p2,p5,p7,p919,True.intro⟩ (by decide +kernel)

theorem p257657 : Nat.Prime 257657 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,43,107])
    ⟨p2,p2,p2,p7,p43,p107,True.intro⟩ (by decide +kernel)

theorem p257731 : Nat.Prime 257731 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,5,11,11,71])
    ⟨p2,p3,p5,p11,p11,p71,True.intro⟩ (by decide +kernel)

theorem p258101 : Nat.Prime 258101 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,5,5,29,89])
    ⟨p2,p2,p5,p5,p29,p89,True.intro⟩ (by decide +kernel)

theorem p258131 : Nat.Prime 258131 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,83,311])
    ⟨p2,p5,p83,p311,True.intro⟩ (by decide +kernel)

theorem p258173 : Nat.Prime 258173 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,19,43,79])
    ⟨p2,p2,p19,p43,p79,True.intro⟩ (by decide +kernel)

theorem p258211 : Nat.Prime 258211 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,5,19,151])
    ⟨p2,p3,p3,p5,p19,p151,True.intro⟩ (by decide +kernel)

theorem p258283 : Nat.Prime 258283 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,3,3,4783])
    ⟨p2,p3,p3,p3,p4783,True.intro⟩ (by decide +kernel)

theorem p258317 : Nat.Prime 258317 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,64579])
    ⟨p2,p2,p64579,True.intro⟩ (by decide +kernel)

theorem p258707 : Nat.Prime 258707 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,17,1087])
    ⟨p2,p7,p17,p1087,True.intro⟩ (by decide +kernel)

theorem p258959 : Nat.Prime 258959 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,7,53,349])
    ⟨p2,p7,p53,p349,True.intro⟩ (by decide +kernel)

theorem p258967 : Nat.Prime 258967 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,14387])
    ⟨p2,p3,p3,p14387,True.intro⟩ (by decide +kernel)

theorem p259123 : Nat.Prime 259123 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,19,2273])
    ⟨p2,p3,p19,p2273,True.intro⟩ (by decide +kernel)

theorem p259177 : Nat.Prime 259177 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,10799])
    ⟨p2,p2,p2,p3,p10799,True.intro⟩ (by decide +kernel)

theorem p259277 : Nat.Prime 259277 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,53,1223])
    ⟨p2,p2,p53,p1223,True.intro⟩ (by decide +kernel)

theorem p259907 : Nat.Prime 259907 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,129953])
    ⟨p2,p129953,True.intro⟩ (by decide +kernel)

theorem p260411 : Nat.Prime 260411 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,5,26041])
    ⟨p2,p5,p26041,True.intro⟩ (by decide +kernel)

theorem p260629 : Nat.Prime 260629 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,37,587])
    ⟨p2,p2,p3,p37,p587,True.intro⟩ (by decide +kernel)

theorem p260951 : Nat.Prime 260951 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,5,17,307])
    ⟨p2,p5,p5,p17,p307,True.intro⟩ (by decide +kernel)

theorem p261089 : Nat.Prime 261089 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,41,199])
    ⟨p2,p2,p2,p2,p2,p41,p199,True.intro⟩ (by decide +kernel)

theorem p261127 : Nat.Prime 261127 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,3,89,163])
    ⟨p2,p3,p3,p89,p163,True.intro⟩ (by decide +kernel)

theorem p261169 : Nat.Prime 261169 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,2,3,5441])
    ⟨p2,p2,p2,p2,p3,p5441,True.intro⟩ (by decide +kernel)

theorem p261223 : Nat.Prime 261223 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,13,17,197])
    ⟨p2,p3,p13,p17,p197,True.intro⟩ (by decide +kernel)

theorem p261329 : Nat.Prime 261329 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,16333])
    ⟨p2,p2,p2,p2,p16333,True.intro⟩ (by decide +kernel)

theorem p261917 : Nat.Prime 261917 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,65479])
    ⟨p2,p2,p65479,True.intro⟩ (by decide +kernel)

theorem p262369 : Nat.Prime 262369 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,3,3,911])
    ⟨p2,p2,p2,p2,p2,p3,p3,p911,True.intro⟩ (by decide +kernel)

theorem p262909 : Nat.Prime 262909 :=
  prime_packet (g:=18) (width:=20) (qs:=[2,2,3,3,67,109])
    ⟨p2,p2,p3,p3,p67,p109,True.intro⟩ (by decide +kernel)

theorem p263167 : Nat.Prime 263167 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,23,1907])
    ⟨p2,p3,p23,p1907,True.intro⟩ (by decide +kernel)

theorem p263383 : Nat.Prime 263383 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,7,6271])
    ⟨p2,p3,p7,p6271,True.intro⟩ (by decide +kernel)

theorem p263411 : Nat.Prime 263411 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,5,7,53,71])
    ⟨p2,p5,p7,p53,p71,True.intro⟩ (by decide +kernel)

theorem p263513 : Nat.Prime 263513 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,32939])
    ⟨p2,p2,p2,p32939,True.intro⟩ (by decide +kernel)

theorem p263761 : Nat.Prime 263761 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,2,2,2,3,5,7,157])
    ⟨p2,p2,p2,p2,p3,p5,p7,p157,True.intro⟩ (by decide +kernel)

theorem p263849 : Nat.Prime 263849 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,13,43,59])
    ⟨p2,p2,p2,p13,p43,p59,True.intro⟩ (by decide +kernel)

theorem p264029 : Nat.Prime 264029 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,149,443])
    ⟨p2,p2,p149,p443,True.intro⟩ (by decide +kernel)

theorem p264091 : Nat.Prime 264091 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,8803])
    ⟨p2,p3,p5,p8803,True.intro⟩ (by decide +kernel)

theorem p264331 : Nat.Prime 264331 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,3,3,5,11,89])
    ⟨p2,p3,p3,p3,p5,p11,p89,True.intro⟩ (by decide +kernel)

theorem p264631 : Nat.Prime 264631 :=
  prime_packet (g:=15) (width:=20) (qs:=[2,3,5,8821])
    ⟨p2,p3,p5,p8821,True.intro⟩ (by decide +kernel)

theorem p265037 : Nat.Prime 265037 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,173,383])
    ⟨p2,p2,p173,p383,True.intro⟩ (by decide +kernel)

theorem p266081 : Nat.Prime 266081 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,5,1663])
    ⟨p2,p2,p2,p2,p2,p5,p1663,True.intro⟩ (by decide +kernel)

theorem p266153 : Nat.Prime 266153 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,17,19,103])
    ⟨p2,p2,p2,p17,p19,p103,True.intro⟩ (by decide +kernel)

theorem p266281 : Nat.Prime 266281 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,3,5,7,317])
    ⟨p2,p2,p2,p3,p5,p7,p317,True.intro⟩ (by decide +kernel)

theorem p266449 : Nat.Prime 266449 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,3,7,13,61])
    ⟨p2,p2,p2,p2,p3,p7,p13,p61,True.intro⟩ (by decide +kernel)

theorem p266477 : Nat.Prime 266477 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,7,31,307])
    ⟨p2,p2,p7,p31,p307,True.intro⟩ (by decide +kernel)

theorem p266521 : Nat.Prime 266521 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,3,5,2221])
    ⟨p2,p2,p2,p3,p5,p2221,True.intro⟩ (by decide +kernel)

theorem p266641 : Nat.Prime 266641 :=
  prime_packet (g:=19) (width:=20) (qs:=[2,2,2,2,3,5,11,101])
    ⟨p2,p2,p2,p2,p3,p5,p11,p101,True.intro⟩ (by decide +kernel)

theorem p266663 : Nat.Prime 266663 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,11,17,23,31])
    ⟨p2,p11,p17,p23,p31,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
