import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP010
import TripleFullP012
import TripleFullP033
import TripleFullP002
import TripleFullP013
import TripleFullP029
import TripleFullP003
import TripleFullP008
import TripleFullP019
import TripleFullP036
import TripleFullP057
import TripleFullP015
import TripleFullP004
import TripleFullP043
import TripleFullP028
import TripleFullP030
import TripleFullP006
import TripleFullP005
import TripleFullP009
import TripleFullP011
import TripleFullP034
import TripleFullP007
import TripleFullP048
import TripleFullP027
import TripleFullP026
import TripleFullP022
import TripleFullP049
import TripleFullP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p671651 : Nat.Prime 671651 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,5,5,7,19,101])
    ⟨p2,p5,p5,p7,p19,p101,True.intro⟩ (by decide +kernel)

theorem p671791 : Nat.Prime 671791 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,5,7,7,457])
    ⟨p2,p3,p5,p7,p7,p457,True.intro⟩ (by decide +kernel)

theorem p671933 : Nat.Prime 671933 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,173,971])
    ⟨p2,p2,p173,p971,True.intro⟩ (by decide +kernel)

theorem p672587 : Nat.Prime 672587 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,37,61,149])
    ⟨p2,p37,p61,p149,True.intro⟩ (by decide +kernel)

theorem p673781 : Nat.Prime 673781 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,59,571])
    ⟨p2,p2,p5,p59,p571,True.intro⟩ (by decide +kernel)

theorem p674321 : Nat.Prime 674321 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,2,5,8429])
    ⟨p2,p2,p2,p2,p5,p8429,True.intro⟩ (by decide +kernel)

theorem p674833 : Nat.Prime 674833 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,3,17,827])
    ⟨p2,p2,p2,p2,p3,p17,p827,True.intro⟩ (by decide +kernel)

theorem p675173 : Nat.Prime 675173 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,17,9929])
    ⟨p2,p2,p17,p9929,True.intro⟩ (by decide +kernel)

theorem p678229 : Nat.Prime 678229 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,56519])
    ⟨p2,p2,p3,p56519,True.intro⟩ (by decide +kernel)

theorem p679067 : Nat.Prime 679067 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,263,1291])
    ⟨p2,p263,p1291,True.intro⟩ (by decide +kernel)

theorem p679741 : Nat.Prime 679741 :=
  prime_packet (g:=23) (width:=21) (qs:=[2,2,3,5,11329])
    ⟨p2,p2,p3,p5,p11329,True.intro⟩ (by decide +kernel)

theorem p679793 : Nat.Prime 679793 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,42487])
    ⟨p2,p2,p2,p2,p42487,True.intro⟩ (by decide +kernel)

theorem p679823 : Nat.Prime 679823 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,11,13,2377])
    ⟨p2,p11,p13,p2377,True.intro⟩ (by decide +kernel)

theorem p680027 : Nat.Prime 680027 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,41,8293])
    ⟨p2,p41,p8293,True.intro⟩ (by decide +kernel)

theorem p680293 : Nat.Prime 680293 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,3,6299])
    ⟨p2,p2,p3,p3,p3,p6299,True.intro⟩ (by decide +kernel)

theorem p680387 : Nat.Prime 680387 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,23,2113])
    ⟨p2,p7,p23,p2113,True.intro⟩ (by decide +kernel)

theorem p680987 : Nat.Prime 680987 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,17,20029])
    ⟨p2,p17,p20029,True.intro⟩ (by decide +kernel)

theorem p682811 : Nat.Prime 682811 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,68281])
    ⟨p2,p5,p68281,True.intro⟩ (by decide +kernel)

theorem p683653 : Nat.Prime 683653 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,23,2477])
    ⟨p2,p2,p3,p23,p2477,True.intro⟩ (by decide +kernel)

theorem p683759 : Nat.Prime 683759 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,341879])
    ⟨p2,p341879,True.intro⟩ (by decide +kernel)

theorem p685231 : Nat.Prime 685231 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,7,13,251])
    ⟨p2,p3,p5,p7,p13,p251,True.intro⟩ (by decide +kernel)

theorem p686051 : Nat.Prime 686051 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,5,13721])
    ⟨p2,p5,p5,p13721,True.intro⟩ (by decide +kernel)

theorem p687073 : Nat.Prime 687073 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,17,421])
    ⟨p2,p2,p2,p2,p2,p3,p17,p421,True.intro⟩ (by decide +kernel)

theorem p687721 : Nat.Prime 687721 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,5,11,521])
    ⟨p2,p2,p2,p3,p5,p11,p521,True.intro⟩ (by decide +kernel)

theorem p687829 : Nat.Prime 687829 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,31,43,43])
    ⟨p2,p2,p3,p31,p43,p43,True.intro⟩ (by decide +kernel)

theorem p688333 : Nat.Prime 688333 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,19,3019])
    ⟨p2,p2,p3,p19,p3019,True.intro⟩ (by decide +kernel)

theorem p688447 : Nat.Prime 688447 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,3,11,19,61])
    ⟨p2,p3,p3,p3,p11,p19,p61,True.intro⟩ (by decide +kernel)

theorem p688999 : Nat.Prime 688999 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,114833])
    ⟨p2,p3,p114833,True.intro⟩ (by decide +kernel)

theorem p689201 : Nat.Prime 689201 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,5,5,1723])
    ⟨p2,p2,p2,p2,p5,p5,p1723,True.intro⟩ (by decide +kernel)

theorem p689383 : Nat.Prime 689383 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,3,3,38299])
    ⟨p2,p3,p3,p38299,True.intro⟩ (by decide +kernel)

theorem p689873 : Nat.Prime 689873 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,43117])
    ⟨p2,p2,p2,p2,p43117,True.intro⟩ (by decide +kernel)

theorem p690269 : Nat.Prime 690269 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,17,10151])
    ⟨p2,p2,p17,p10151,True.intro⟩ (by decide +kernel)

theorem p690689 : Nat.Prime 690689 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,2,2,19,71])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p19,p71,True.intro⟩ (by decide +kernel)

theorem p691499 : Nat.Prime 691499 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,345749])
    ⟨p2,p345749,True.intro⟩ (by decide +kernel)

theorem p692407 : Nat.Prime 692407 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,11,13,269])
    ⟨p2,p3,p3,p11,p13,p269,True.intro⟩ (by decide +kernel)

theorem p693779 : Nat.Prime 693779 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,79,4391])
    ⟨p2,p79,p4391,True.intro⟩ (by decide +kernel)

theorem p693809 : Nat.Prime 693809 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,103,421])
    ⟨p2,p2,p2,p2,p103,p421,True.intro⟩ (by decide +kernel)

theorem p694919 : Nat.Prime 694919 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,7,7,7,1013])
    ⟨p2,p7,p7,p7,p1013,True.intro⟩ (by decide +kernel)

theorem p695087 : Nat.Prime 695087 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,131,379])
    ⟨p2,p7,p131,p379,True.intro⟩ (by decide +kernel)

theorem p695281 : Nat.Prime 695281 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,2,3,5,2897])
    ⟨p2,p2,p2,p2,p3,p5,p2897,True.intro⟩ (by decide +kernel)

theorem p696991 : Nat.Prime 696991 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,7,3319])
    ⟨p2,p3,p5,p7,p3319,True.intro⟩ (by decide +kernel)

theorem p697583 : Nat.Prime 697583 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,89,3919])
    ⟨p2,p89,p3919,True.intro⟩ (by decide +kernel)

theorem p697637 : Nat.Prime 697637 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,23,7583])
    ⟨p2,p2,p23,p7583,True.intro⟩ (by decide +kernel)

theorem p697993 : Nat.Prime 697993 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,127,229])
    ⟨p2,p2,p2,p3,p127,p229,True.intro⟩ (by decide +kernel)

theorem p698339 : Nat.Prime 698339 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,37,9437])
    ⟨p2,p37,p9437,True.intro⟩ (by decide +kernel)

theorem p698729 : Nat.Prime 698729 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,167,523])
    ⟨p2,p2,p2,p167,p523,True.intro⟩ (by decide +kernel)

theorem p698773 : Nat.Prime 698773 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,58231])
    ⟨p2,p2,p3,p58231,True.intro⟩ (by decide +kernel)

theorem p700571 : Nat.Prime 700571 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,5,13,17,317])
    ⟨p2,p5,p13,p17,p317,True.intro⟩ (by decide +kernel)

theorem p703691 : Nat.Prime 703691 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,13,5413])
    ⟨p2,p5,p13,p5413,True.intro⟩ (by decide +kernel)

theorem p705421 : Nat.Prime 705421 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,5,3919])
    ⟨p2,p2,p3,p3,p5,p3919,True.intro⟩ (by decide +kernel)

theorem p706229 : Nat.Prime 706229 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,176557])
    ⟨p2,p2,p176557,True.intro⟩ (by decide +kernel)

theorem p707933 : Nat.Prime 707933 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,176983])
    ⟨p2,p2,p176983,True.intro⟩ (by decide +kernel)

theorem p708023 : Nat.Prime 708023 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,7,103,491])
    ⟨p2,p7,p103,p491,True.intro⟩ (by decide +kernel)

theorem p708179 : Nat.Prime 708179 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,317,1117])
    ⟨p2,p317,p1117,True.intro⟩ (by decide +kernel)

theorem p710399 : Nat.Prime 710399 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,13,89,307])
    ⟨p2,p13,p89,p307,True.intro⟩ (by decide +kernel)

theorem p710933 : Nat.Prime 710933 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,89,1997])
    ⟨p2,p2,p89,p1997,True.intro⟩ (by decide +kernel)

theorem p710959 : Nat.Prime 710959 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,3,118493])
    ⟨p2,p3,p118493,True.intro⟩ (by decide +kernel)

theorem p711397 : Nat.Prime 711397 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,3,3,3,7,941])
    ⟨p2,p2,p3,p3,p3,p7,p941,True.intro⟩ (by decide +kernel)

theorem p712739 : Nat.Prime 712739 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,13,79,347])
    ⟨p2,p13,p79,p347,True.intro⟩ (by decide +kernel)

theorem p713411 : Nat.Prime 713411 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,71341])
    ⟨p2,p5,p71341,True.intro⟩ (by decide +kernel)

theorem p715567 : Nat.Prime 715567 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,239,499])
    ⟨p2,p3,p239,p499,True.intro⟩ (by decide +kernel)

theorem p716483 : Nat.Prime 716483 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,13,17,1621])
    ⟨p2,p13,p17,p1621,True.intro⟩ (by decide +kernel)

theorem p717919 : Nat.Prime 717919 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,119653])
    ⟨p2,p3,p119653,True.intro⟩ (by decide +kernel)

theorem p718007 : Nat.Prime 718007 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,359003])
    ⟨p2,p359003,True.intro⟩ (by decide +kernel)

theorem p718391 : Nat.Prime 718391 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,19,19,199])
    ⟨p2,p5,p19,p19,p199,True.intro⟩ (by decide +kernel)

theorem p718411 : Nat.Prime 718411 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,3,5,7,11,311])
    ⟨p2,p3,p5,p7,p11,p311,True.intro⟩ (by decide +kernel)

theorem p718661 : Nat.Prime 718661 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,35933])
    ⟨p2,p2,p5,p35933,True.intro⟩ (by decide +kernel)

theorem p720397 : Nat.Prime 720397 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,20011])
    ⟨p2,p2,p3,p3,p20011,True.intro⟩ (by decide +kernel)

theorem p720763 : Nat.Prime 720763 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,7,131,131])
    ⟨p2,p3,p7,p131,p131,True.intro⟩ (by decide +kernel)

theorem p722459 : Nat.Prime 722459 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,32839])
    ⟨p2,p11,p32839,True.intro⟩ (by decide +kernel)

theorem p722783 : Nat.Prime 722783 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,283,1277])
    ⟨p2,p283,p1277,True.intro⟩ (by decide +kernel)

theorem p722819 : Nat.Prime 722819 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,361409])
    ⟨p2,p361409,True.intro⟩ (by decide +kernel)

theorem p723127 : Nat.Prime 723127 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,191,631])
    ⟨p2,p3,p191,p631,True.intro⟩ (by decide +kernel)

theorem p723421 : Nat.Prime 723421 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,3,5,4019])
    ⟨p2,p2,p3,p3,p5,p4019,True.intro⟩ (by decide +kernel)

theorem p724403 : Nat.Prime 724403 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,59,877])
    ⟨p2,p7,p59,p877,True.intro⟩ (by decide +kernel)

theorem p724499 : Nat.Prime 724499 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,151,2399])
    ⟨p2,p151,p2399,True.intro⟩ (by decide +kernel)

theorem p725119 : Nat.Prime 725119 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,17,7109])
    ⟨p2,p3,p17,p7109,True.intro⟩ (by decide +kernel)

theorem p726527 : Nat.Prime 726527 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,47,59,131])
    ⟨p2,p47,p59,p131,True.intro⟩ (by decide +kernel)

theorem p727003 : Nat.Prime 727003 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,13463])
    ⟨p2,p3,p3,p3,p13463,True.intro⟩ (by decide +kernel)

theorem p727169 : Nat.Prime 727169 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,13,19,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p13,p19,p23,True.intro⟩ (by decide +kernel)

theorem p727211 : Nat.Prime 727211 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,11,11,601])
    ⟨p2,p5,p11,p11,p601,True.intro⟩ (by decide +kernel)

theorem p727621 : Nat.Prime 727621 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,5,67,181])
    ⟨p2,p2,p3,p5,p67,p181,True.intro⟩ (by decide +kernel)

theorem p728173 : Nat.Prime 728173 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,113,179])
    ⟨p2,p2,p3,p3,p113,p179,True.intro⟩ (by decide +kernel)

theorem p728207 : Nat.Prime 728207 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,364103])
    ⟨p2,p364103,True.intro⟩ (by decide +kernel)

theorem p728423 : Nat.Prime 728423 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,19,29,661])
    ⟨p2,p19,p29,p661,True.intro⟩ (by decide +kernel)

theorem p731041 : Nat.Prime 731041 :=
  prime_packet (g:=21) (width:=21) (qs:=[2,2,2,2,2,3,5,1523])
    ⟨p2,p2,p2,p2,p2,p3,p5,p1523,True.intro⟩ (by decide +kernel)

theorem p731191 : Nat.Prime 731191 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,24373])
    ⟨p2,p3,p5,p24373,True.intro⟩ (by decide +kernel)

theorem p731597 : Nat.Prime 731597 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,182899])
    ⟨p2,p2,p182899,True.intro⟩ (by decide +kernel)

theorem p732287 : Nat.Prime 732287 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,281,1303])
    ⟨p2,p281,p1303,True.intro⟩ (by decide +kernel)

theorem p733793 : Nat.Prime 733793 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,23,997])
    ⟨p2,p2,p2,p2,p2,p23,p997,True.intro⟩ (by decide +kernel)

theorem p733921 : Nat.Prime 733921 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,2,2,2,2,3,5,11,139])
    ⟨p2,p2,p2,p2,p2,p3,p5,p11,p139,True.intro⟩ (by decide +kernel)

theorem p734177 : Nat.Prime 734177 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,22943])
    ⟨p2,p2,p2,p2,p2,p22943,True.intro⟩ (by decide +kernel)

theorem p734431 : Nat.Prime 734431 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,24481])
    ⟨p2,p3,p5,p24481,True.intro⟩ (by decide +kernel)

theorem p734803 : Nat.Prime 734803 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,29,41,103])
    ⟨p2,p3,p29,p41,p103,True.intro⟩ (by decide +kernel)

theorem p734819 : Nat.Prime 734819 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,73,719])
    ⟨p2,p7,p73,p719,True.intro⟩ (by decide +kernel)

theorem p735083 : Nat.Prime 735083 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,367541])
    ⟨p2,p367541,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
