import FourSetWitness
import FourProofP000
import FourProofP009
import FourProofP002
import FourProofP001
import FourProofP004
import FourProofP008
import FourProofP007
import FourProofP006
import FourProofP005
import FourProofP003
import FourProofP010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p196247 : Nat.Prime 196247 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,98123])
    ⟨p2,p98123,True.intro⟩ (by decide +kernel)

theorem p196271 : Nat.Prime 196271 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,5,19,1033])
    ⟨p2,p5,p19,p1033,True.intro⟩ (by decide +kernel)

theorem p196771 : Nat.Prime 196771 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,5,7,937])
    ⟨p2,p3,p5,p7,p937,True.intro⟩ (by decide +kernel)

theorem p196927 : Nat.Prime 196927 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,23,1427])
    ⟨p2,p3,p23,p1427,True.intro⟩ (by decide +kernel)

theorem p198017 : Nat.Prime 198017 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,2,2,2,2,2,7,13,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p13,p17,True.intro⟩ (by decide +kernel)

theorem p198659 : Nat.Prime 198659 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,71,1399])
    ⟨p2,p71,p1399,True.intro⟩ (by decide +kernel)

theorem p201599 : Nat.Prime 201599 :=
  prime_packet (g:=13) (width:=19) (qs:=[2,100799])
    ⟨p2,p100799,True.intro⟩ (by decide +kernel)

theorem p202931 : Nat.Prime 202931 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,5,7,13,223])
    ⟨p2,p5,p7,p13,p223,True.intro⟩ (by decide +kernel)

theorem p205237 : Nat.Prime 205237 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,3,3,5701])
    ⟨p2,p2,p3,p3,p5701,True.intro⟩ (by decide +kernel)

theorem p207433 : Nat.Prime 207433 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,3,43,67])
    ⟨p2,p2,p2,p3,p3,p43,p67,True.intro⟩ (by decide +kernel)

theorem p207469 : Nat.Prime 207469 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,3,17,113])
    ⟨p2,p2,p3,p3,p3,p17,p113,True.intro⟩ (by decide +kernel)

theorem p208843 : Nat.Prime 208843 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,34807])
    ⟨p2,p3,p34807,True.intro⟩ (by decide +kernel)

theorem p210191 : Nat.Prime 210191 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,5,21019])
    ⟨p2,p5,p21019,True.intro⟩ (by decide +kernel)

theorem p211493 : Nat.Prime 211493 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,37,1429])
    ⟨p2,p2,p37,p1429,True.intro⟩ (by decide +kernel)

theorem p211643 : Nat.Prime 211643 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,29,41,89])
    ⟨p2,p29,p41,p89,True.intro⟩ (by decide +kernel)

theorem p212507 : Nat.Prime 212507 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,7,43,353])
    ⟨p2,p7,p43,p353,True.intro⟩ (by decide +kernel)

theorem p213203 : Nat.Prime 213203 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,11,11,881])
    ⟨p2,p11,p11,p881,True.intro⟩ (by decide +kernel)

theorem p214363 : Nat.Prime 214363 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,3,3,11909])
    ⟨p2,p3,p3,p11909,True.intro⟩ (by decide +kernel)

theorem p215179 : Nat.Prime 215179 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,3,35863])
    ⟨p2,p3,p35863,True.intro⟩ (by decide +kernel)

theorem p218087 : Nat.Prime 218087 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,11,23,431])
    ⟨p2,p11,p23,p431,True.intro⟩ (by decide +kernel)

theorem p220613 : Nat.Prime 220613 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,7,7879])
    ⟨p2,p2,p7,p7879,True.intro⟩ (by decide +kernel)

theorem p220663 : Nat.Prime 220663 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,3,3,13,23,41])
    ⟨p2,p3,p3,p13,p23,p41,True.intro⟩ (by decide +kernel)

theorem p222041 : Nat.Prime 222041 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,5,7,13,61])
    ⟨p2,p2,p2,p5,p7,p13,p61,True.intro⟩ (by decide +kernel)

theorem p222941 : Nat.Prime 222941 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,71,157])
    ⟨p2,p2,p5,p71,p157,True.intro⟩ (by decide +kernel)

theorem p224461 : Nat.Prime 224461 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,3,5,29,43])
    ⟨p2,p2,p3,p3,p5,p29,p43,True.intro⟩ (by decide +kernel)

theorem p225427 : Nat.Prime 225427 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,37571])
    ⟨p2,p3,p37571,True.intro⟩ (by decide +kernel)

theorem p226141 : Nat.Prime 226141 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,5,3769])
    ⟨p2,p2,p3,p5,p3769,True.intro⟩ (by decide +kernel)

theorem p227693 : Nat.Prime 227693 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,56923])
    ⟨p2,p2,p56923,True.intro⟩ (by decide +kernel)

theorem p227869 : Nat.Prime 227869 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,17,1117])
    ⟨p2,p2,p3,p17,p1117,True.intro⟩ (by decide +kernel)

theorem p229433 : Nat.Prime 229433 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,7,17,241])
    ⟨p2,p2,p2,p7,p17,p241,True.intro⟩ (by decide +kernel)

theorem p237163 : Nat.Prime 237163 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,29,29,47])
    ⟨p2,p3,p29,p29,p47,True.intro⟩ (by decide +kernel)

theorem p241049 : Nat.Prime 241049 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,29,1039])
    ⟨p2,p2,p2,p29,p1039,True.intro⟩ (by decide +kernel)

theorem p241079 : Nat.Prime 241079 :=
  prime_packet (g:=11) (width:=19) (qs:=[2,120539])
    ⟨p2,p120539,True.intro⟩ (by decide +kernel)

theorem p248987 : Nat.Prime 248987 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,124493])
    ⟨p2,p124493,True.intro⟩ (by decide +kernel)

theorem p253003 : Nat.Prime 253003 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,3,149,283])
    ⟨p2,p3,p149,p283,True.intro⟩ (by decide +kernel)

theorem p253109 : Nat.Prime 253109 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,63277])
    ⟨p2,p2,p63277,True.intro⟩ (by decide +kernel)

theorem p253159 : Nat.Prime 253159 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,3,42193])
    ⟨p2,p3,p42193,True.intro⟩ (by decide +kernel)

theorem p254713 : Nat.Prime 254713 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,2,3,10613])
    ⟨p2,p2,p2,p3,p10613,True.intro⟩ (by decide +kernel)

theorem p254879 : Nat.Prime 254879 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,13,9803])
    ⟨p2,p13,p9803,True.intro⟩ (by decide +kernel)

theorem p256541 : Nat.Prime 256541 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,5,101,127])
    ⟨p2,p2,p5,p101,p127,True.intro⟩ (by decide +kernel)

theorem p257689 : Nat.Prime 257689 :=
  prime_packet (g:=7) (width:=19) (qs:=[2,2,2,3,3,3,1193])
    ⟨p2,p2,p2,p3,p3,p3,p1193,True.intro⟩ (by decide +kernel)

theorem p259019 : Nat.Prime 259019 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,129509])
    ⟨p2,p129509,True.intro⟩ (by decide +kernel)

theorem p259733 : Nat.Prime 259733 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,11,5903])
    ⟨p2,p2,p11,p5903,True.intro⟩ (by decide +kernel)

theorem p263803 : Nat.Prime 263803 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,7,11,571])
    ⟨p2,p3,p7,p11,p571,True.intro⟩ (by decide +kernel)

theorem p264263 : Nat.Prime 264263 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,71,1861])
    ⟨p2,p71,p1861,True.intro⟩ (by decide +kernel)

theorem p266083 : Nat.Prime 266083 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,61,727])
    ⟨p2,p3,p61,p727,True.intro⟩ (by decide +kernel)

theorem p268643 : Nat.Prime 268643 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,12211])
    ⟨p2,p11,p12211,True.intro⟩ (by decide +kernel)

theorem p271241 : Nat.Prime 271241 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,6781])
    ⟨p2,p2,p2,p5,p6781,True.intro⟩ (by decide +kernel)

theorem p271409 : Nat.Prime 271409 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,16963])
    ⟨p2,p2,p2,p2,p16963,True.intro⟩ (by decide +kernel)

theorem p273527 : Nat.Prime 273527 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,12433])
    ⟨p2,p11,p12433,True.intro⟩ (by decide +kernel)

theorem p275981 : Nat.Prime 275981 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,13799])
    ⟨p2,p2,p5,p13799,True.intro⟩ (by decide +kernel)

theorem p282239 : Nat.Prime 282239 :=
  prime_packet (g:=22) (width:=20) (qs:=[2,11,12829])
    ⟨p2,p11,p12829,True.intro⟩ (by decide +kernel)

theorem p282617 : Nat.Prime 282617 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,35327])
    ⟨p2,p2,p2,p35327,True.intro⟩ (by decide +kernel)

theorem p289559 : Nat.Prime 289559 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,144779])
    ⟨p2,p144779,True.intro⟩ (by decide +kernel)

theorem p289763 : Nat.Prime 289763 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,13171])
    ⟨p2,p11,p13171,True.intro⟩ (by decide +kernel)

theorem p290047 : Nat.Prime 290047 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,48341])
    ⟨p2,p3,p48341,True.intro⟩ (by decide +kernel)

theorem p291169 : Nat.Prime 291169 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,2,2,3,3,3,337])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p337,True.intro⟩ (by decide +kernel)

theorem p292679 : Nat.Prime 292679 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,61,2399])
    ⟨p2,p61,p2399,True.intro⟩ (by decide +kernel)

theorem p299147 : Nat.Prime 299147 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,373,401])
    ⟨p2,p373,p401,True.intro⟩ (by decide +kernel)

theorem p299171 : Nat.Prime 299171 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,5,29917])
    ⟨p2,p5,p29917,True.intro⟩ (by decide +kernel)

theorem p300317 : Nat.Prime 300317 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,75079])
    ⟨p2,p2,p75079,True.intro⟩ (by decide +kernel)

theorem p304663 : Nat.Prime 304663 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,50777])
    ⟨p2,p3,p50777,True.intro⟩ (by decide +kernel)

theorem p307939 : Nat.Prime 307939 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,17,3019])
    ⟨p2,p3,p17,p3019,True.intro⟩ (by decide +kernel)

theorem p310243 : Nat.Prime 310243 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,29,1783])
    ⟨p2,p3,p29,p1783,True.intro⟩ (by decide +kernel)

theorem p313037 : Nat.Prime 313037 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,78259])
    ⟨p2,p2,p78259,True.intro⟩ (by decide +kernel)

theorem p315451 : Nat.Prime 315451 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,5,5,701])
    ⟨p2,p3,p3,p5,p5,p701,True.intro⟩ (by decide +kernel)

theorem p316853 : Nat.Prime 316853 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,113,701])
    ⟨p2,p2,p113,p701,True.intro⟩ (by decide +kernel)

theorem p316961 : Nat.Prime 316961 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,5,7,283])
    ⟨p2,p2,p2,p2,p2,p5,p7,p283,True.intro⟩ (by decide +kernel)

theorem p321203 : Nat.Prime 321203 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,22943])
    ⟨p2,p7,p22943,True.intro⟩ (by decide +kernel)

theorem p323759 : Nat.Prime 323759 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,161879])
    ⟨p2,p161879,True.intro⟩ (by decide +kernel)

theorem p325987 : Nat.Prime 325987 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,54331])
    ⟨p2,p3,p54331,True.intro⟩ (by decide +kernel)

theorem p326087 : Nat.Prime 326087 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,47,3469])
    ⟨p2,p47,p3469,True.intro⟩ (by decide +kernel)

theorem p327419 : Nat.Prime 327419 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,7,13,257])
    ⟨p2,p7,p7,p13,p257,True.intro⟩ (by decide +kernel)

theorem p327583 : Nat.Prime 327583 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,18199])
    ⟨p2,p3,p3,p18199,True.intro⟩ (by decide +kernel)

theorem p329663 : Nat.Prime 329663 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,164831])
    ⟨p2,p164831,True.intro⟩ (by decide +kernel)

theorem p330887 : Nat.Prime 330887 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,165443])
    ⟨p2,p165443,True.intro⟩ (by decide +kernel)

theorem p332207 : Nat.Prime 332207 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,61,389])
    ⟨p2,p7,p61,p389,True.intro⟩ (by decide +kernel)

theorem p332641 : Nat.Prime 332641 :=
  prime_packet (g:=19) (width:=20) (qs:=[2,2,2,2,2,3,3,3,5,7,11])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p332921 : Nat.Prime 332921 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,2,5,7,29,41])
    ⟨p2,p2,p2,p5,p7,p29,p41,True.intro⟩ (by decide +kernel)

theorem p339023 : Nat.Prime 339023 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,337,503])
    ⟨p2,p337,p503,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
