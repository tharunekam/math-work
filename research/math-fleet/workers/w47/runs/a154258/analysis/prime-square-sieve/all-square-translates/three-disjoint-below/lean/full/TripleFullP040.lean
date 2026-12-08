import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP006
import TripleFullP009
import TripleFullP004
import TripleFullP011
import TripleFullP030
import TripleFullP001
import TripleFullP016
import TripleFullP008
import TripleFullP003
import TripleFullP021
import TripleFullP031
import TripleFullP007
import TripleFullP010
import TripleFullP022
import TripleFullP017
import TripleFullP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p89591 : Nat.Prime 89591 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,17,17,31])
    ⟨p2,p5,p17,p17,p31,True.intro⟩ (by decide +kernel)

theorem p89653 : Nat.Prime 89653 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,2,3,31,241])
    ⟨p2,p2,p3,p31,p241,True.intro⟩ (by decide +kernel)

theorem p89657 : Nat.Prime 89657 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1601])
    ⟨p2,p2,p2,p7,p1601,True.intro⟩ (by decide +kernel)

theorem p89783 : Nat.Prime 89783 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,11,11,53])
    ⟨p2,p7,p11,p11,p53,True.intro⟩ (by decide +kernel)

theorem p89867 : Nat.Prime 89867 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,7,7,131])
    ⟨p2,p7,p7,p7,p131,True.intro⟩ (by decide +kernel)

theorem p89909 : Nat.Prime 89909 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,13,13,19])
    ⟨p2,p2,p7,p13,p13,p19,True.intro⟩ (by decide +kernel)

theorem p89959 : Nat.Prime 89959 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,11,29,47])
    ⟨p2,p3,p11,p29,p47,True.intro⟩ (by decide +kernel)

theorem p89983 : Nat.Prime 89983 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,4999])
    ⟨p2,p3,p3,p4999,True.intro⟩ (by decide +kernel)

theorem p89989 : Nat.Prime 89989 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7499])
    ⟨p2,p2,p3,p7499,True.intro⟩ (by decide +kernel)

theorem p90017 : Nat.Prime 90017 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,29,97])
    ⟨p2,p2,p2,p2,p2,p29,p97,True.intro⟩ (by decide +kernel)

theorem p90031 : Nat.Prime 90031 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,3001])
    ⟨p2,p3,p5,p3001,True.intro⟩ (by decide +kernel)

theorem p90071 : Nat.Prime 90071 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,9007])
    ⟨p2,p5,p9007,True.intro⟩ (by decide +kernel)

theorem p90271 : Nat.Prime 90271 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5,17,59])
    ⟨p2,p3,p3,p5,p17,p59,True.intro⟩ (by decide +kernel)

theorem p90281 : Nat.Prime 90281 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,37,61])
    ⟨p2,p2,p2,p5,p37,p61,True.intro⟩ (by decide +kernel)

theorem p90373 : Nat.Prime 90373 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,17,443])
    ⟨p2,p2,p3,p17,p443,True.intro⟩ (by decide +kernel)

theorem p90527 : Nat.Prime 90527 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,45263])
    ⟨p2,p45263,True.intro⟩ (by decide +kernel)

theorem p90533 : Nat.Prime 90533 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,1741])
    ⟨p2,p2,p13,p1741,True.intro⟩ (by decide +kernel)

theorem p90583 : Nat.Prime 90583 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,31,487])
    ⟨p2,p3,p31,p487,True.intro⟩ (by decide +kernel)

theorem p90647 : Nat.Prime 90647 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,61,743])
    ⟨p2,p61,p743,True.intro⟩ (by decide +kernel)

theorem p90787 : Nat.Prime 90787 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,15131])
    ⟨p2,p3,p15131,True.intro⟩ (by decide +kernel)

theorem p90803 : Nat.Prime 90803 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,83,547])
    ⟨p2,p83,p547,True.intro⟩ (by decide +kernel)

theorem p90887 : Nat.Prime 90887 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,29,1567])
    ⟨p2,p29,p1567,True.intro⟩ (by decide +kernel)

theorem p90931 : Nat.Prime 90931 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,5,7,433])
    ⟨p2,p3,p5,p7,p433,True.intro⟩ (by decide +kernel)

theorem p90997 : Nat.Prime 90997 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,7583])
    ⟨p2,p2,p3,p7583,True.intro⟩ (by decide +kernel)

theorem p91121 : Nat.Prime 91121 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,5,17,67])
    ⟨p2,p2,p2,p2,p5,p17,p67,True.intro⟩ (by decide +kernel)

theorem p91283 : Nat.Prime 91283 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,45641])
    ⟨p2,p45641,True.intro⟩ (by decide +kernel)

theorem p91291 : Nat.Prime 91291 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,17,179])
    ⟨p2,p3,p5,p17,p179,True.intro⟩ (by decide +kernel)

theorem p91373 : Nat.Prime 91373 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,53,431])
    ⟨p2,p2,p53,p431,True.intro⟩ (by decide +kernel)

theorem p91423 : Nat.Prime 91423 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,1693])
    ⟨p2,p3,p3,p3,p1693,True.intro⟩ (by decide +kernel)

theorem p91513 : Nat.Prime 91513 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,3,31,41])
    ⟨p2,p2,p2,p3,p3,p31,p41,True.intro⟩ (by decide +kernel)

theorem p91631 : Nat.Prime 91631 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,7,11,17])
    ⟨p2,p5,p7,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p91673 : Nat.Prime 91673 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1637])
    ⟨p2,p2,p2,p7,p1637,True.intro⟩ (by decide +kernel)

theorem p91711 : Nat.Prime 91711 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,3,5,1019])
    ⟨p2,p3,p3,p5,p1019,True.intro⟩ (by decide +kernel)

theorem p91771 : Nat.Prime 91771 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,7,19,23])
    ⟨p2,p3,p5,p7,p19,p23,True.intro⟩ (by decide +kernel)

theorem p92041 : Nat.Prime 92041 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,13,59])
    ⟨p2,p2,p2,p3,p5,p13,p59,True.intro⟩ (by decide +kernel)

theorem p92051 : Nat.Prime 92051 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,5,5,7,263])
    ⟨p2,p5,p5,p7,p263,True.intro⟩ (by decide +kernel)

theorem p92203 : Nat.Prime 92203 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11,11,127])
    ⟨p2,p3,p11,p11,p127,True.intro⟩ (by decide +kernel)

theorem p92219 : Nat.Prime 92219 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,7,941])
    ⟨p2,p7,p7,p941,True.intro⟩ (by decide +kernel)

theorem p92297 : Nat.Prime 92297 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,83,139])
    ⟨p2,p2,p2,p83,p139,True.intro⟩ (by decide +kernel)

theorem p92387 : Nat.Prime 92387 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,6599])
    ⟨p2,p7,p6599,True.intro⟩ (by decide +kernel)

theorem p92431 : Nat.Prime 92431 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,5,13,79])
    ⟨p2,p3,p3,p5,p13,p79,True.intro⟩ (by decide +kernel)

theorem p92489 : Nat.Prime 92489 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,11,1051])
    ⟨p2,p2,p2,p11,p1051,True.intro⟩ (by decide +kernel)

theorem p92507 : Nat.Prime 92507 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,23,2011])
    ⟨p2,p23,p2011,True.intro⟩ (by decide +kernel)

theorem p92767 : Nat.Prime 92767 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,15461])
    ⟨p2,p3,p15461,True.intro⟩ (by decide +kernel)

theorem p92789 : Nat.Prime 92789 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,23197])
    ⟨p2,p2,p23197,True.intro⟩ (by decide +kernel)

theorem p92809 : Nat.Prime 92809 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,2,2,3,3,1289])
    ⟨p2,p2,p2,p3,p3,p1289,True.intro⟩ (by decide +kernel)

theorem p92849 : Nat.Prime 92849 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7,829])
    ⟨p2,p2,p2,p2,p7,p829,True.intro⟩ (by decide +kernel)

theorem p93097 : Nat.Prime 93097 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,3,3,431])
    ⟨p2,p2,p2,p3,p3,p3,p431,True.intro⟩ (by decide +kernel)

theorem p93139 : Nat.Prime 93139 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,19,19,43])
    ⟨p2,p3,p19,p19,p43,True.intro⟩ (by decide +kernel)

theorem p93179 : Nat.Prime 93179 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,46589])
    ⟨p2,p46589,True.intro⟩ (by decide +kernel)

theorem p93329 : Nat.Prime 93329 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,19,307])
    ⟨p2,p2,p2,p2,p19,p307,True.intro⟩ (by decide +kernel)

theorem p93371 : Nat.Prime 93371 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,9337])
    ⟨p2,p5,p9337,True.intro⟩ (by decide +kernel)

theorem p93407 : Nat.Prime 93407 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,46703])
    ⟨p2,p46703,True.intro⟩ (by decide +kernel)

theorem p93503 : Nat.Prime 93503 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,46751])
    ⟨p2,p46751,True.intro⟩ (by decide +kernel)

theorem p93581 : Nat.Prime 93581 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,5,4679])
    ⟨p2,p2,p5,p4679,True.intro⟩ (by decide +kernel)

theorem p93683 : Nat.Prime 93683 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,31,1511])
    ⟨p2,p31,p1511,True.intro⟩ (by decide +kernel)

theorem p93763 : Nat.Prime 93763 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5209])
    ⟨p2,p3,p3,p5209,True.intro⟩ (by decide +kernel)

theorem p93809 : Nat.Prime 93809 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,11,13,41])
    ⟨p2,p2,p2,p2,p11,p13,p41,True.intro⟩ (by decide +kernel)

theorem p93811 : Nat.Prime 93811 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,53,59])
    ⟨p2,p3,p5,p53,p59,True.intro⟩ (by decide +kernel)

theorem p94111 : Nat.Prime 94111 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,3137])
    ⟨p2,p3,p5,p3137,True.intro⟩ (by decide +kernel)

theorem p94117 : Nat.Prime 94117 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,23,31])
    ⟨p2,p2,p3,p11,p23,p31,True.intro⟩ (by decide +kernel)

theorem p94121 : Nat.Prime 94121 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,13,181])
    ⟨p2,p2,p2,p5,p13,p181,True.intro⟩ (by decide +kernel)

theorem p94351 : Nat.Prime 94351 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,17,37])
    ⟨p2,p3,p5,p5,p17,p37,True.intro⟩ (by decide +kernel)

theorem p94477 : Nat.Prime 94477 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7873])
    ⟨p2,p2,p3,p7873,True.intro⟩ (by decide +kernel)

theorem p94613 : Nat.Prime 94613 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,7,31,109])
    ⟨p2,p2,p7,p31,p109,True.intro⟩ (by decide +kernel)

theorem p94693 : Nat.Prime 94693 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,13,607])
    ⟨p2,p2,p3,p13,p607,True.intro⟩ (by decide +kernel)

theorem p94709 : Nat.Prime 94709 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,23677])
    ⟨p2,p2,p23677,True.intro⟩ (by decide +kernel)

theorem p94837 : Nat.Prime 94837 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7,1129])
    ⟨p2,p2,p3,p7,p1129,True.intro⟩ (by decide +kernel)

theorem p94889 : Nat.Prime 94889 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,29,409])
    ⟨p2,p2,p2,p29,p409,True.intro⟩ (by decide +kernel)

theorem p94951 : Nat.Prime 94951 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,5,5,211])
    ⟨p2,p3,p3,p5,p5,p211,True.intro⟩ (by decide +kernel)

theorem p94961 : Nat.Prime 94961 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,1187])
    ⟨p2,p2,p2,p2,p5,p1187,True.intro⟩ (by decide +kernel)

theorem p95063 : Nat.Prime 95063 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,29,149])
    ⟨p2,p11,p29,p149,True.intro⟩ (by decide +kernel)

theorem p95089 : Nat.Prime 95089 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,3,7,283])
    ⟨p2,p2,p2,p2,p3,p7,p283,True.intro⟩ (by decide +kernel)

theorem p95153 : Nat.Prime 95153 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,19,313])
    ⟨p2,p2,p2,p2,p19,p313,True.intro⟩ (by decide +kernel)

theorem p95191 : Nat.Prime 95191 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,3,5,19,167])
    ⟨p2,p3,p5,p19,p167,True.intro⟩ (by decide +kernel)

theorem p95369 : Nat.Prime 95369 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,13,131])
    ⟨p2,p2,p2,p7,p13,p131,True.intro⟩ (by decide +kernel)

theorem p95383 : Nat.Prime 95383 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,7,757])
    ⟨p2,p3,p3,p7,p757,True.intro⟩ (by decide +kernel)

theorem p95393 : Nat.Prime 95393 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,11,271])
    ⟨p2,p2,p2,p2,p2,p11,p271,True.intro⟩ (by decide +kernel)

theorem p95527 : Nat.Prime 95527 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,29,61])
    ⟨p2,p3,p3,p3,p29,p61,True.intro⟩ (by decide +kernel)

theorem p95621 : Nat.Prime 95621 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,5,7,683])
    ⟨p2,p2,p5,p7,p683,True.intro⟩ (by decide +kernel)

theorem p95651 : Nat.Prime 95651 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,1913])
    ⟨p2,p5,p5,p1913,True.intro⟩ (by decide +kernel)

theorem p95791 : Nat.Prime 95791 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,31,103])
    ⟨p2,p3,p5,p31,p103,True.intro⟩ (by decide +kernel)

theorem p95803 : Nat.Prime 95803 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,2281])
    ⟨p2,p3,p7,p2281,True.intro⟩ (by decide +kernel)

theorem p95857 : Nat.Prime 95857 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,2,3,1997])
    ⟨p2,p2,p2,p2,p3,p1997,True.intro⟩ (by decide +kernel)

theorem p95873 : Nat.Prime 95873 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,7,107])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p107,True.intro⟩ (by decide +kernel)

theorem p95917 : Nat.Prime 95917 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7993])
    ⟨p2,p2,p3,p7993,True.intro⟩ (by decide +kernel)

theorem p95947 : Nat.Prime 95947 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,15991])
    ⟨p2,p3,p15991,True.intro⟩ (by decide +kernel)

theorem p96001 : Nat.Prime 96001 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,2,2,2,3,5,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p96053 : Nat.Prime 96053 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,11,37,59])
    ⟨p2,p2,p11,p37,p59,True.intro⟩ (by decide +kernel)

theorem p96149 : Nat.Prime 96149 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,43,43])
    ⟨p2,p2,p13,p43,p43,True.intro⟩ (by decide +kernel)

theorem p96181 : Nat.Prime 96181 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,5,7,229])
    ⟨p2,p2,p3,p5,p7,p229,True.intro⟩ (by decide +kernel)

theorem p96269 : Nat.Prime 96269 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,41,587])
    ⟨p2,p2,p41,p587,True.intro⟩ (by decide +kernel)

theorem p96289 : Nat.Prime 96289 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,2,3,17,59])
    ⟨p2,p2,p2,p2,p2,p3,p17,p59,True.intro⟩ (by decide +kernel)

theorem p96293 : Nat.Prime 96293 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,19,181])
    ⟨p2,p2,p7,p19,p181,True.intro⟩ (by decide +kernel)

theorem p96329 : Nat.Prime 96329 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,12041])
    ⟨p2,p2,p2,p12041,True.intro⟩ (by decide +kernel)

theorem p96377 : Nat.Prime 96377 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1721])
    ⟨p2,p2,p2,p7,p1721,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
