import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP004
import TripleFullP021
import TripleFullP009
import TripleFullP015
import TripleFullP049
import TripleFullP006
import TripleFullP019
import TripleFullP012
import TripleFullP002
import TripleFullP031
import TripleFullP013
import TripleFullP023
import TripleFullP011
import TripleFullP007
import TripleFullP016
import TripleFullP010
import TripleFullP020
import TripleFullP003
import TripleFullP026
import TripleFullP005
import TripleFullP028
import TripleFullP017
import TripleFullP035
import TripleFullP050

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p367561 : Nat.Prime 367561 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,3,5,1021])
    ⟨p2,p2,p2,p3,p3,p5,p1021,True.intro⟩ (by decide +kernel)

theorem p367711 : Nat.Prime 367711 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,7,17,103])
    ⟨p2,p3,p5,p7,p17,p103,True.intro⟩ (by decide +kernel)

theorem p368149 : Nat.Prime 368149 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,11,2789])
    ⟨p2,p2,p3,p11,p2789,True.intro⟩ (by decide +kernel)

theorem p368243 : Nat.Prime 368243 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,29,907])
    ⟨p2,p7,p29,p907,True.intro⟩ (by decide +kernel)

theorem p368273 : Nat.Prime 368273 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,23017])
    ⟨p2,p2,p2,p2,p23017,True.intro⟩ (by decide +kernel)

theorem p368443 : Nat.Prime 368443 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,6823])
    ⟨p2,p3,p3,p3,p6823,True.intro⟩ (by decide +kernel)

theorem p368491 : Nat.Prime 368491 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,71,173])
    ⟨p2,p3,p5,p71,p173,True.intro⟩ (by decide +kernel)

theorem p368957 : Nat.Prime 368957 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,13177])
    ⟨p2,p2,p7,p13177,True.intro⟩ (by decide +kernel)

theorem p369407 : Nat.Prime 369407 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,184703])
    ⟨p2,p184703,True.intro⟩ (by decide +kernel)

theorem p370067 : Nat.Prime 370067 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,41,4513])
    ⟨p2,p41,p4513,True.intro⟩ (by decide +kernel)

theorem p370421 : Nat.Prime 370421 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,18521])
    ⟨p2,p2,p5,p18521,True.intro⟩ (by decide +kernel)

theorem p370837 : Nat.Prime 370837 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,10301])
    ⟨p2,p2,p3,p3,p10301,True.intro⟩ (by decide +kernel)

theorem p371153 : Nat.Prime 371153 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,23197])
    ⟨p2,p2,p2,p2,p23197,True.intro⟩ (by decide +kernel)

theorem p372037 : Nat.Prime 372037 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,7,43,103])
    ⟨p2,p2,p3,p7,p43,p103,True.intro⟩ (by decide +kernel)

theorem p372709 : Nat.Prime 372709 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,3,7,17,29])
    ⟨p2,p2,p3,p3,p3,p7,p17,p29,True.intro⟩ (by decide +kernel)

theorem p372719 : Nat.Prime 372719 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,157,1187])
    ⟨p2,p157,p1187,True.intro⟩ (by decide +kernel)

theorem p373379 : Nat.Prime 373379 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,186689])
    ⟨p2,p186689,True.intro⟩ (by decide +kernel)

theorem p373693 : Nat.Prime 373693 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,11,19,149])
    ⟨p2,p2,p3,p11,p19,p149,True.intro⟩ (by decide +kernel)

theorem p373951 : Nat.Prime 373951 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,3,5,5,277])
    ⟨p2,p3,p3,p3,p5,p5,p277,True.intro⟩ (by decide +kernel)

theorem p374009 : Nat.Prime 374009 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,46751])
    ⟨p2,p2,p2,p46751,True.intro⟩ (by decide +kernel)

theorem p374041 : Nat.Prime 374041 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,3,5,1039])
    ⟨p2,p2,p2,p3,p3,p5,p1039,True.intro⟩ (by decide +kernel)

theorem p375059 : Nat.Prime 375059 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,277,677])
    ⟨p2,p277,p677,True.intro⟩ (by decide +kernel)

theorem p375569 : Nat.Prime 375569 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,23473])
    ⟨p2,p2,p2,p2,p23473,True.intro⟩ (by decide +kernel)

theorem p376679 : Nat.Prime 376679 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,331,569])
    ⟨p2,p331,p569,True.intro⟩ (by decide +kernel)

theorem p377711 : Nat.Prime 377711 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,5,107,353])
    ⟨p2,p5,p107,p353,True.intro⟩ (by decide +kernel)

theorem p377843 : Nat.Prime 377843 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,17,11113])
    ⟨p2,p17,p11113,True.intro⟩ (by decide +kernel)

theorem p379441 : Nat.Prime 379441 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,3,3,5,17,31])
    ⟨p2,p2,p2,p2,p3,p3,p5,p17,p31,True.intro⟩ (by decide +kernel)

theorem p379499 : Nat.Prime 379499 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,7,27107])
    ⟨p2,p7,p27107,True.intro⟩ (by decide +kernel)

theorem p379579 : Nat.Prime 379579 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,41,1543])
    ⟨p2,p3,p41,p1543,True.intro⟩ (by decide +kernel)

theorem p379787 : Nat.Prime 379787 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,61,283])
    ⟨p2,p11,p61,p283,True.intro⟩ (by decide +kernel)

theorem p379849 : Nat.Prime 379849 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,3,7,7,17,19])
    ⟨p2,p2,p2,p3,p7,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p379877 : Nat.Prime 379877 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,13567])
    ⟨p2,p2,p7,p13567,True.intro⟩ (by decide +kernel)

theorem p380059 : Nat.Prime 380059 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,7,9049])
    ⟨p2,p3,p7,p9049,True.intro⟩ (by decide +kernel)

theorem p380557 : Nat.Prime 380557 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,3,3,11,31,31])
    ⟨p2,p2,p3,p3,p11,p31,p31,True.intro⟩ (by decide +kernel)

theorem p380837 : Nat.Prime 380837 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,19,5011])
    ⟨p2,p2,p19,p5011,True.intro⟩ (by decide +kernel)

theorem p380869 : Nat.Prime 380869 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,17,1867])
    ⟨p2,p2,p3,p17,p1867,True.intro⟩ (by decide +kernel)

theorem p381323 : Nat.Prime 381323 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,37,5153])
    ⟨p2,p37,p5153,True.intro⟩ (by decide +kernel)

theorem p381389 : Nat.Prime 381389 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,53,257])
    ⟨p2,p2,p7,p53,p257,True.intro⟩ (by decide +kernel)

theorem p382507 : Nat.Prime 382507 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,37,1723])
    ⟨p2,p3,p37,p1723,True.intro⟩ (by decide +kernel)

theorem p382813 : Nat.Prime 382813 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,19,23,73])
    ⟨p2,p2,p3,p19,p23,p73,True.intro⟩ (by decide +kernel)

theorem p383083 : Nat.Prime 383083 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,7,7,1303])
    ⟨p2,p3,p7,p7,p1303,True.intro⟩ (by decide +kernel)

theorem p383267 : Nat.Prime 383267 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,13,14741])
    ⟨p2,p13,p14741,True.intro⟩ (by decide +kernel)

theorem p383399 : Nat.Prime 383399 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,191699])
    ⟨p2,p191699,True.intro⟩ (by decide +kernel)

theorem p383909 : Nat.Prime 383909 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,13711])
    ⟨p2,p2,p7,p13711,True.intro⟩ (by decide +kernel)

theorem p384067 : Nat.Prime 384067 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,3,19,1123])
    ⟨p2,p3,p3,p19,p1123,True.intro⟩ (by decide +kernel)

theorem p384473 : Nat.Prime 384473 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,11,17,257])
    ⟨p2,p2,p2,p11,p17,p257,True.intro⟩ (by decide +kernel)

theorem p384773 : Nat.Prime 384773 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,29,31,107])
    ⟨p2,p2,p29,p31,p107,True.intro⟩ (by decide +kernel)

theorem p384817 : Nat.Prime 384817 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,8017])
    ⟨p2,p2,p2,p2,p3,p8017,True.intro⟩ (by decide +kernel)

theorem p385079 : Nat.Prime 385079 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,192539])
    ⟨p2,p192539,True.intro⟩ (by decide +kernel)

theorem p385433 : Nat.Prime 385433 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,48179])
    ⟨p2,p2,p2,p48179,True.intro⟩ (by decide +kernel)

theorem p385519 : Nat.Prime 385519 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,7,67,137])
    ⟨p2,p3,p7,p67,p137,True.intro⟩ (by decide +kernel)

theorem p385579 : Nat.Prime 385579 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,31,691])
    ⟨p2,p3,p3,p31,p691,True.intro⟩ (by decide +kernel)

theorem p385607 : Nat.Prime 385607 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,13,14831])
    ⟨p2,p13,p14831,True.intro⟩ (by decide +kernel)

theorem p386117 : Nat.Prime 386117 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,83,1163])
    ⟨p2,p2,p83,p1163,True.intro⟩ (by decide +kernel)

theorem p386651 : Nat.Prime 386651 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,5,11,19,37])
    ⟨p2,p5,p5,p11,p19,p37,True.intro⟩ (by decide +kernel)

theorem p387307 : Nat.Prime 387307 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,21517])
    ⟨p2,p3,p3,p21517,True.intro⟩ (by decide +kernel)

theorem p387449 : Nat.Prime 387449 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,19,2549])
    ⟨p2,p2,p2,p19,p2549,True.intro⟩ (by decide +kernel)

theorem p387631 : Nat.Prime 387631 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,3,5,59,73])
    ⟨p2,p3,p3,p5,p59,p73,True.intro⟩ (by decide +kernel)

theorem p388259 : Nat.Prime 388259 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,13,109,137])
    ⟨p2,p13,p109,p137,True.intro⟩ (by decide +kernel)

theorem p388519 : Nat.Prime 388519 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,13,17,293])
    ⟨p2,p3,p13,p17,p293,True.intro⟩ (by decide +kernel)

theorem p388859 : Nat.Prime 388859 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,17,11437])
    ⟨p2,p17,p11437,True.intro⟩ (by decide +kernel)

theorem p388933 : Nat.Prime 388933 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,32411])
    ⟨p2,p2,p3,p32411,True.intro⟩ (by decide +kernel)

theorem p389539 : Nat.Prime 389539 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,17,19,67])
    ⟨p2,p3,p3,p17,p19,p67,True.intro⟩ (by decide +kernel)

theorem p389629 : Nat.Prime 389629 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,3,79,137])
    ⟨p2,p2,p3,p3,p79,p137,True.intro⟩ (by decide +kernel)

theorem p389743 : Nat.Prime 389743 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,17,3821])
    ⟨p2,p3,p17,p3821,True.intro⟩ (by decide +kernel)

theorem p389839 : Nat.Prime 389839 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,43,1511])
    ⟨p2,p3,p43,p1511,True.intro⟩ (by decide +kernel)

theorem p389897 : Nat.Prime 389897 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,13,23,163])
    ⟨p2,p2,p2,p13,p23,p163,True.intro⟩ (by decide +kernel)

theorem p390209 : Nat.Prime 390209 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,7,13,67])
    ⟨p2,p2,p2,p2,p2,p2,p7,p13,p67,True.intro⟩ (by decide +kernel)

theorem p390281 : Nat.Prime 390281 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,11,887])
    ⟨p2,p2,p2,p5,p11,p887,True.intro⟩ (by decide +kernel)

theorem p390289 : Nat.Prime 390289 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,2,2,2,3,47,173])
    ⟨p2,p2,p2,p2,p3,p47,p173,True.intro⟩ (by decide +kernel)

theorem p390653 : Nat.Prime 390653 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,127,769])
    ⟨p2,p2,p127,p769,True.intro⟩ (by decide +kernel)

theorem p390707 : Nat.Prime 390707 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,195353])
    ⟨p2,p195353,True.intro⟩ (by decide +kernel)

theorem p390751 : Nat.Prime 390751 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,5,5,521])
    ⟨p2,p3,p5,p5,p5,p521,True.intro⟩ (by decide +kernel)

theorem p391019 : Nat.Prime 391019 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,193,1013])
    ⟨p2,p193,p1013,True.intro⟩ (by decide +kernel)

theorem p391031 : Nat.Prime 391031 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,39103])
    ⟨p2,p5,p39103,True.intro⟩ (by decide +kernel)

theorem p391151 : Nat.Prime 391151 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,5,5,7823])
    ⟨p2,p5,p5,p7823,True.intro⟩ (by decide +kernel)

theorem p391331 : Nat.Prime 391331 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,5,39133])
    ⟨p2,p5,p39133,True.intro⟩ (by decide +kernel)

theorem p391553 : Nat.Prime 391553 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,2,2,7,19,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p19,p23,True.intro⟩ (by decide +kernel)

theorem p391679 : Nat.Prime 391679 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,101,277])
    ⟨p2,p7,p101,p277,True.intro⟩ (by decide +kernel)

theorem p391693 : Nat.Prime 391693 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,7,4663])
    ⟨p2,p2,p3,p7,p4663,True.intro⟩ (by decide +kernel)

theorem p392159 : Nat.Prime 392159 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,13,15083])
    ⟨p2,p13,p15083,True.intro⟩ (by decide +kernel)

theorem p392201 : Nat.Prime 392201 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,5,37,53])
    ⟨p2,p2,p2,p5,p5,p37,p53,True.intro⟩ (by decide +kernel)

theorem p393059 : Nat.Prime 393059 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,59,3331])
    ⟨p2,p59,p3331,True.intro⟩ (by decide +kernel)

theorem p393403 : Nat.Prime 393403 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,173,379])
    ⟨p2,p3,p173,p379,True.intro⟩ (by decide +kernel)

theorem p393521 : Nat.Prime 393521 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,5,4919])
    ⟨p2,p2,p2,p2,p5,p4919,True.intro⟩ (by decide +kernel)

theorem p394153 : Nat.Prime 394153 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,11,1493])
    ⟨p2,p2,p2,p3,p11,p1493,True.intro⟩ (by decide +kernel)

theorem p394241 : Nat.Prime 394241 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,2,2,2,2,5,7,11])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p394393 : Nat.Prime 394393 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,16433])
    ⟨p2,p2,p2,p3,p16433,True.intro⟩ (by decide +kernel)

theorem p394897 : Nat.Prime 394897 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,3,19,433])
    ⟨p2,p2,p2,p2,p3,p19,p433,True.intro⟩ (by decide +kernel)

theorem p395107 : Nat.Prime 395107 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,65851])
    ⟨p2,p3,p65851,True.intro⟩ (by decide +kernel)

theorem p396061 : Nat.Prime 396061 :=
  prime_packet (g:=14) (width:=20) (qs:=[2,2,3,5,7,23,41])
    ⟨p2,p2,p3,p5,p7,p23,p41,True.intro⟩ (by decide +kernel)

theorem p396523 : Nat.Prime 396523 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,7,1049])
    ⟨p2,p3,p3,p3,p7,p1049,True.intro⟩ (by decide +kernel)

theorem p396647 : Nat.Prime 396647 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,198323])
    ⟨p2,p198323,True.intro⟩ (by decide +kernel)

theorem p398171 : Nat.Prime 398171 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,29,1373])
    ⟨p2,p5,p29,p1373,True.intro⟩ (by decide +kernel)

theorem p398467 : Nat.Prime 398467 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,3,47,157])
    ⟨p2,p3,p3,p3,p47,p157,True.intro⟩ (by decide +kernel)

theorem p398549 : Nat.Prime 398549 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,17,5861])
    ⟨p2,p2,p17,p5861,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
