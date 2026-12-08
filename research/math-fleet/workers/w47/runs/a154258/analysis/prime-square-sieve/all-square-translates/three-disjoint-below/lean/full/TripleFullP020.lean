import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP012
import TripleFullP001
import TripleFullP003
import TripleFullP004
import TripleFullP007
import TripleFullP005
import TripleFullP013

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p20047 : Nat.Prime 20047 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,13,257])
    ⟨p2,p3,p13,p257,True.intro⟩ (by decide +kernel)

theorem p20063 : Nat.Prime 20063 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1433])
    ⟨p2,p7,p1433,True.intro⟩ (by decide +kernel)

theorem p20071 : Nat.Prime 20071 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3,5,223])
    ⟨p2,p3,p3,p5,p223,True.intro⟩ (by decide +kernel)

theorem p20113 : Nat.Prime 20113 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,2,3,419])
    ⟨p2,p2,p2,p2,p3,p419,True.intro⟩ (by decide +kernel)

theorem p20117 : Nat.Prime 20117 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,47,107])
    ⟨p2,p2,p47,p107,True.intro⟩ (by decide +kernel)

theorem p20123 : Nat.Prime 20123 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10061])
    ⟨p2,p10061,True.intro⟩ (by decide +kernel)

theorem p20129 : Nat.Prime 20129 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,17,37])
    ⟨p2,p2,p2,p2,p2,p17,p37,True.intro⟩ (by decide +kernel)

theorem p20147 : Nat.Prime 20147 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,7,1439])
    ⟨p2,p7,p1439,True.intro⟩ (by decide +kernel)

theorem p20161 : Nat.Prime 20161 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,2,2,2,3,3,5,7])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p20173 : Nat.Prime 20173 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,41,41])
    ⟨p2,p2,p3,p41,p41,True.intro⟩ (by decide +kernel)

theorem p20177 : Nat.Prime 20177 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,13,97])
    ⟨p2,p2,p2,p2,p13,p97,True.intro⟩ (by decide +kernel)

theorem p20219 : Nat.Prime 20219 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,11,919])
    ⟨p2,p11,p919,True.intro⟩ (by decide +kernel)

theorem p20231 : Nat.Prime 20231 :=
  prime_packet (g:=29) (width:=16) (qs:=[2,5,7,17,17])
    ⟨p2,p5,p7,p17,p17,True.intro⟩ (by decide +kernel)

theorem p20233 : Nat.Prime 20233 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,3,281])
    ⟨p2,p2,p2,p3,p3,p281,True.intro⟩ (by decide +kernel)

theorem p20249 : Nat.Prime 20249 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2531])
    ⟨p2,p2,p2,p2531,True.intro⟩ (by decide +kernel)

theorem p20261 : Nat.Prime 20261 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1013])
    ⟨p2,p2,p5,p1013,True.intro⟩ (by decide +kernel)

theorem p20269 : Nat.Prime 20269 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,3,563])
    ⟨p2,p2,p3,p3,p563,True.intro⟩ (by decide +kernel)

theorem p20287 : Nat.Prime 20287 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,3,7,7,23])
    ⟨p2,p3,p3,p7,p7,p23,True.intro⟩ (by decide +kernel)

theorem p20323 : Nat.Prime 20323 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,1129])
    ⟨p2,p3,p3,p1129,True.intro⟩ (by decide +kernel)

theorem p20333 : Nat.Prime 20333 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,13,17,23])
    ⟨p2,p2,p13,p17,p23,True.intro⟩ (by decide +kernel)

theorem p20347 : Nat.Prime 20347 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3391])
    ⟨p2,p3,p3391,True.intro⟩ (by decide +kernel)

theorem p20353 : Nat.Prime 20353 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,2,2,3,53])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p53,True.intro⟩ (by decide +kernel)

theorem p20357 : Nat.Prime 20357 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,7,727])
    ⟨p2,p2,p7,p727,True.intro⟩ (by decide +kernel)

theorem p20359 : Nat.Prime 20359 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,3,3,3,13,29])
    ⟨p2,p3,p3,p3,p13,p29,True.intro⟩ (by decide +kernel)

theorem p20393 : Nat.Prime 20393 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2549])
    ⟨p2,p2,p2,p2549,True.intro⟩ (by decide +kernel)

theorem p20407 : Nat.Prime 20407 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,3,19,179])
    ⟨p2,p3,p19,p179,True.intro⟩ (by decide +kernel)

theorem p20411 : Nat.Prime 20411 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,5,13,157])
    ⟨p2,p5,p13,p157,True.intro⟩ (by decide +kernel)

theorem p20441 : Nat.Prime 20441 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,7,73])
    ⟨p2,p2,p2,p5,p7,p73,True.intro⟩ (by decide +kernel)

theorem p20443 : Nat.Prime 20443 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3407])
    ⟨p2,p3,p3407,True.intro⟩ (by decide +kernel)

theorem p20479 : Nat.Prime 20479 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3413])
    ⟨p2,p3,p3413,True.intro⟩ (by decide +kernel)

theorem p20483 : Nat.Prime 20483 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,7,11,19])
    ⟨p2,p7,p7,p11,p19,True.intro⟩ (by decide +kernel)

theorem p20521 : Nat.Prime 20521 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,3,5,19])
    ⟨p2,p2,p2,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p20533 : Nat.Prime 20533 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,29,59])
    ⟨p2,p2,p3,p29,p59,True.intro⟩ (by decide +kernel)

theorem p20543 : Nat.Prime 20543 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,10271])
    ⟨p2,p10271,True.intro⟩ (by decide +kernel)

theorem p20551 : Nat.Prime 20551 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,5,5,137])
    ⟨p2,p3,p5,p5,p137,True.intro⟩ (by decide +kernel)

theorem p20563 : Nat.Prime 20563 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,23,149])
    ⟨p2,p3,p23,p149,True.intro⟩ (by decide +kernel)

theorem p20593 : Nat.Prime 20593 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,3,3,11,13])
    ⟨p2,p2,p2,p2,p3,p3,p11,p13,True.intro⟩ (by decide +kernel)

theorem p20599 : Nat.Prime 20599 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3433])
    ⟨p2,p3,p3433,True.intro⟩ (by decide +kernel)

theorem p20611 : Nat.Prime 20611 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,5,229])
    ⟨p2,p3,p3,p5,p229,True.intro⟩ (by decide +kernel)

theorem p20627 : Nat.Prime 20627 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10313])
    ⟨p2,p10313,True.intro⟩ (by decide +kernel)

theorem p20681 : Nat.Prime 20681 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,11,47])
    ⟨p2,p2,p2,p5,p11,p47,True.intro⟩ (by decide +kernel)

theorem p20717 : Nat.Prime 20717 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5179])
    ⟨p2,p2,p5179,True.intro⟩ (by decide +kernel)

theorem p20731 : Nat.Prime 20731 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,691])
    ⟨p2,p3,p5,p691,True.intro⟩ (by decide +kernel)

theorem p20747 : Nat.Prime 20747 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,11,23,41])
    ⟨p2,p11,p23,p41,True.intro⟩ (by decide +kernel)

theorem p20749 : Nat.Prime 20749 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,13,19])
    ⟨p2,p2,p3,p7,p13,p19,True.intro⟩ (by decide +kernel)

theorem p20753 : Nat.Prime 20753 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,1297])
    ⟨p2,p2,p2,p2,p1297,True.intro⟩ (by decide +kernel)

theorem p20759 : Nat.Prime 20759 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,97,107])
    ⟨p2,p97,p107,True.intro⟩ (by decide +kernel)

theorem p20789 : Nat.Prime 20789 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5197])
    ⟨p2,p2,p5197,True.intro⟩ (by decide +kernel)

theorem p20809 : Nat.Prime 20809 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,3,3,17,17])
    ⟨p2,p2,p2,p3,p3,p17,p17,True.intro⟩ (by decide +kernel)

theorem p20857 : Nat.Prime 20857 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,11,79])
    ⟨p2,p2,p2,p3,p11,p79,True.intro⟩ (by decide +kernel)

theorem p20879 : Nat.Prime 20879 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,11,13,73])
    ⟨p2,p11,p13,p73,True.intro⟩ (by decide +kernel)

theorem p20887 : Nat.Prime 20887 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,59,59])
    ⟨p2,p3,p59,p59,True.intro⟩ (by decide +kernel)

theorem p20897 : Nat.Prime 20897 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,653])
    ⟨p2,p2,p2,p2,p2,p653,True.intro⟩ (by decide +kernel)

theorem p20899 : Nat.Prime 20899 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3,3,3,3,43])
    ⟨p2,p3,p3,p3,p3,p3,p43,True.intro⟩ (by decide +kernel)

theorem p20903 : Nat.Prime 20903 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,7,1493])
    ⟨p2,p7,p1493,True.intro⟩ (by decide +kernel)

theorem p20921 : Nat.Prime 20921 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,5,523])
    ⟨p2,p2,p2,p5,p523,True.intro⟩ (by decide +kernel)

theorem p20929 : Nat.Prime 20929 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,2,2,2,2,2,3,109])
    ⟨p2,p2,p2,p2,p2,p2,p3,p109,True.intro⟩ (by decide +kernel)

theorem p20947 : Nat.Prime 20947 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3491])
    ⟨p2,p3,p3491,True.intro⟩ (by decide +kernel)

theorem p20959 : Nat.Prime 20959 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,3,7,499])
    ⟨p2,p3,p7,p499,True.intro⟩ (by decide +kernel)

theorem p20981 : Nat.Prime 20981 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,1049])
    ⟨p2,p2,p5,p1049,True.intro⟩ (by decide +kernel)

theorem p21001 : Nat.Prime 21001 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,5,5,5,7])
    ⟨p2,p2,p2,p3,p5,p5,p5,p7,True.intro⟩ (by decide +kernel)

theorem p21011 : Nat.Prime 21011 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,11,191])
    ⟨p2,p5,p11,p191,True.intro⟩ (by decide +kernel)

theorem p21013 : Nat.Prime 21013 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,17,103])
    ⟨p2,p2,p3,p17,p103,True.intro⟩ (by decide +kernel)

theorem p21017 : Nat.Prime 21017 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,37,71])
    ⟨p2,p2,p2,p37,p71,True.intro⟩ (by decide +kernel)

theorem p21031 : Nat.Prime 21031 :=
  prime_packet (g:=12) (width:=16) (qs:=[2,3,5,701])
    ⟨p2,p3,p5,p701,True.intro⟩ (by decide +kernel)

theorem p21089 : Nat.Prime 21089 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,659])
    ⟨p2,p2,p2,p2,p2,p659,True.intro⟩ (by decide +kernel)

theorem p21101 : Nat.Prime 21101 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,5,211])
    ⟨p2,p2,p5,p5,p211,True.intro⟩ (by decide +kernel)

theorem p21139 : Nat.Prime 21139 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,13,271])
    ⟨p2,p3,p13,p271,True.intro⟩ (by decide +kernel)

theorem p21143 : Nat.Prime 21143 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,11,31,31])
    ⟨p2,p11,p31,p31,True.intro⟩ (by decide +kernel)

theorem p21163 : Nat.Prime 21163 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,3527])
    ⟨p2,p3,p3527,True.intro⟩ (by decide +kernel)

theorem p21191 : Nat.Prime 21191 :=
  prime_packet (g:=7) (width:=16) (qs:=[2,5,13,163])
    ⟨p2,p5,p13,p163,True.intro⟩ (by decide +kernel)

theorem p21193 : Nat.Prime 21193 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,883])
    ⟨p2,p2,p2,p3,p883,True.intro⟩ (by decide +kernel)

theorem p21211 : Nat.Prime 21211 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,5,7,101])
    ⟨p2,p3,p5,p7,p101,True.intro⟩ (by decide +kernel)

theorem p21269 : Nat.Prime 21269 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,13,409])
    ⟨p2,p2,p13,p409,True.intro⟩ (by decide +kernel)

theorem p21277 : Nat.Prime 21277 :=
  prime_packet (g:=6) (width:=16) (qs:=[2,2,3,3,3,197])
    ⟨p2,p2,p3,p3,p3,p197,True.intro⟩ (by decide +kernel)

theorem p21313 : Nat.Prime 21313 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,2,2,2,3,3,37])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p37,True.intro⟩ (by decide +kernel)

theorem p21319 : Nat.Prime 21319 :=
  prime_packet (g:=14) (width:=16) (qs:=[2,3,11,17,19])
    ⟨p2,p3,p11,p17,p19,True.intro⟩ (by decide +kernel)

theorem p21341 : Nat.Prime 21341 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,5,11,97])
    ⟨p2,p2,p5,p11,p97,True.intro⟩ (by decide +kernel)

theorem p21377 : Nat.Prime 21377 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,2,2,2,2,2,2,167])
    ⟨p2,p2,p2,p2,p2,p2,p2,p167,True.intro⟩ (by decide +kernel)

theorem p21379 : Nat.Prime 21379 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,7,509])
    ⟨p2,p3,p7,p509,True.intro⟩ (by decide +kernel)

theorem p21397 : Nat.Prime 21397 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1783])
    ⟨p2,p2,p3,p1783,True.intro⟩ (by decide +kernel)

theorem p21433 : Nat.Prime 21433 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,2,3,19,47])
    ⟨p2,p2,p2,p3,p19,p47,True.intro⟩ (by decide +kernel)

theorem p21467 : Nat.Prime 21467 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10733])
    ⟨p2,p10733,True.intro⟩ (by decide +kernel)

theorem p21481 : Nat.Prime 21481 :=
  prime_packet (g:=13) (width:=16) (qs:=[2,2,2,3,5,179])
    ⟨p2,p2,p2,p3,p5,p179,True.intro⟩ (by decide +kernel)

theorem p21487 : Nat.Prime 21487 :=
  prime_packet (g:=3) (width:=16) (qs:=[2,3,3581])
    ⟨p2,p3,p3581,True.intro⟩ (by decide +kernel)

theorem p21517 : Nat.Prime 21517 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,2,3,11,163])
    ⟨p2,p2,p3,p11,p163,True.intro⟩ (by decide +kernel)

theorem p21523 : Nat.Prime 21523 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,3,17,211])
    ⟨p2,p3,p17,p211,True.intro⟩ (by decide +kernel)

theorem p21529 : Nat.Prime 21529 :=
  prime_packet (g:=11) (width:=16) (qs:=[2,2,2,3,3,13,23])
    ⟨p2,p2,p2,p3,p3,p13,p23,True.intro⟩ (by decide +kernel)

theorem p21557 : Nat.Prime 21557 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,17,317])
    ⟨p2,p2,p17,p317,True.intro⟩ (by decide +kernel)

theorem p21563 : Nat.Prime 21563 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,10781])
    ⟨p2,p10781,True.intro⟩ (by decide +kernel)

theorem p21589 : Nat.Prime 21589 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,7,257])
    ⟨p2,p2,p3,p7,p257,True.intro⟩ (by decide +kernel)

theorem p21611 : Nat.Prime 21611 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,5,2161])
    ⟨p2,p5,p2161,True.intro⟩ (by decide +kernel)

theorem p21613 : Nat.Prime 21613 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,1801])
    ⟨p2,p2,p3,p1801,True.intro⟩ (by decide +kernel)

theorem p21647 : Nat.Prime 21647 :=
  prime_packet (g:=5) (width:=16) (qs:=[2,79,137])
    ⟨p2,p79,p137,True.intro⟩ (by decide +kernel)

theorem p21661 : Nat.Prime 21661 :=
  prime_packet (g:=2) (width:=16) (qs:=[2,2,3,5,19,19])
    ⟨p2,p2,p3,p5,p19,p19,True.intro⟩ (by decide +kernel)

theorem p21673 : Nat.Prime 21673 :=
  prime_packet (g:=10) (width:=16) (qs:=[2,2,2,3,3,7,43])
    ⟨p2,p2,p2,p3,p3,p7,p43,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
