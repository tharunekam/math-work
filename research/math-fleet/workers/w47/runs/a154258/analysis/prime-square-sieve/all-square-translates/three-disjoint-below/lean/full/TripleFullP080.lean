import AllSquareTriples
import TripleFullP000
import TripleFullP035
import TripleFullP002
import TripleFullP014
import TripleFullP001
import TripleFullP009
import TripleFullP004
import TripleFullP030
import TripleFullP015
import TripleFullP003
import TripleFullP012
import TripleFullP006
import TripleFullP048
import TripleFullP054
import TripleFullP026
import TripleFullP017
import TripleFullP062
import TripleFullP074
import TripleFullP013
import TripleFullP067
import TripleFullP056
import TripleFullP052
import TripleFullP025
import TripleFullP049
import TripleFullP027
import TripleFullP043
import TripleFullP039
import TripleFullP031
import TripleFullP008
import TripleFullP042
import TripleFullP063
import TripleFullP034
import TripleFullP005
import TripleFullP010
import TripleFullP068
import TripleFullP020
import TripleFullP007
import TripleFullP075
import TripleFullP038
import TripleFullP046
import TripleFullP057
import TripleFullP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p3171409 : Nat.Prime 3171409 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,2,3,66071])
    ⟨p2,p2,p2,p2,p3,p66071,True.intro⟩ (by decide +kernel)

theorem p3176681 : Nat.Prime 3176681 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,5,13,41,149])
    ⟨p2,p2,p2,p5,p13,p41,p149,True.intro⟩ (by decide +kernel)

theorem p3179717 : Nat.Prime 3179717 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,491,1619])
    ⟨p2,p2,p491,p1619,True.intro⟩ (by decide +kernel)

theorem p3180251 : Nat.Prime 3180251 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,5,5,5,12721])
    ⟨p2,p5,p5,p5,p12721,True.intro⟩ (by decide +kernel)

theorem p3181691 : Nat.Prime 3181691 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,5,373,853])
    ⟨p2,p5,p373,p853,True.intro⟩ (by decide +kernel)

theorem p3183409 : Nat.Prime 3183409 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,2,3,3,3,7369])
    ⟨p2,p2,p2,p2,p3,p3,p3,p7369,True.intro⟩ (by decide +kernel)

theorem p3184619 : Nat.Prime 3184619 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,499,3191])
    ⟨p2,p499,p3191,True.intro⟩ (by decide +kernel)

theorem p3188249 : Nat.Prime 3188249 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,7,17,17,197])
    ⟨p2,p2,p2,p7,p17,p17,p197,True.intro⟩ (by decide +kernel)

theorem p3193033 : Nat.Prime 3193033 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,3,233,571])
    ⟨p2,p2,p2,p3,p233,p571,True.intro⟩ (by decide +kernel)

theorem p3212857 : Nat.Prime 3212857 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,2,2,3,3,44623])
    ⟨p2,p2,p2,p3,p3,p44623,True.intro⟩ (by decide +kernel)

theorem p3221747 : Nat.Prime 3221747 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,11,11,13313])
    ⟨p2,p11,p11,p13313,True.intro⟩ (by decide +kernel)

theorem p3226829 : Nat.Prime 3226829 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,11,11,59,113])
    ⟨p2,p2,p11,p11,p59,p113,True.intro⟩ (by decide +kernel)

theorem p3232429 : Nat.Prime 3232429 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,97,2777])
    ⟨p2,p2,p3,p97,p2777,True.intro⟩ (by decide +kernel)

theorem p3233773 : Nat.Prime 3233773 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,43,2089])
    ⟨p2,p2,p3,p3,p43,p2089,True.intro⟩ (by decide +kernel)

theorem p3234677 : Nat.Prime 3234677 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,83,9743])
    ⟨p2,p2,p83,p9743,True.intro⟩ (by decide +kernel)

theorem p3244859 : Nat.Prime 3244859 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,17,19,5023])
    ⟨p2,p17,p19,p5023,True.intro⟩ (by decide +kernel)

theorem p3248431 : Nat.Prime 3248431 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,5,19,41,139])
    ⟨p2,p3,p5,p19,p41,p139,True.intro⟩ (by decide +kernel)

theorem p3249847 : Nat.Prime 3249847 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,180547])
    ⟨p2,p3,p3,p180547,True.intro⟩ (by decide +kernel)

theorem p3249997 : Nat.Prime 3249997 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,270833])
    ⟨p2,p2,p3,p270833,True.intro⟩ (by decide +kernel)

theorem p3252619 : Nat.Prime 3252619 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,180701])
    ⟨p2,p3,p3,p180701,True.intro⟩ (by decide +kernel)

theorem p3258113 : Nat.Prime 3258113 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,2,2,11,13,89])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p11,p13,p89,True.intro⟩ (by decide +kernel)

theorem p3261743 : Nat.Prime 3261743 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,173,857])
    ⟨p2,p11,p173,p857,True.intro⟩ (by decide +kernel)

theorem p3263713 : Nat.Prime 3263713 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,2,2,3,33997])
    ⟨p2,p2,p2,p2,p2,p3,p33997,True.intro⟩ (by decide +kernel)

theorem p3268781 : Nat.Prime 3268781 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,5,353,463])
    ⟨p2,p2,p5,p353,p463,True.intro⟩ (by decide +kernel)

theorem p3284201 : Nat.Prime 3284201 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,2,2,5,5,16421])
    ⟨p2,p2,p2,p5,p5,p16421,True.intro⟩ (by decide +kernel)

theorem p3284657 : Nat.Prime 3284657 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,29,7079])
    ⟨p2,p2,p2,p2,p29,p7079,True.intro⟩ (by decide +kernel)

theorem p3293057 : Nat.Prime 3293057 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,2,13,1979])
    ⟨p2,p2,p2,p2,p2,p2,p2,p13,p1979,True.intro⟩ (by decide +kernel)

theorem p3297319 : Nat.Prime 3297319 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,549553])
    ⟨p2,p3,p549553,True.intro⟩ (by decide +kernel)

theorem p3302303 : Nat.Prime 3302303 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1651151])
    ⟨p2,p1651151,True.intro⟩ (by decide +kernel)

theorem p3304759 : Nat.Prime 3304759 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,3,47,11719])
    ⟨p2,p3,p47,p11719,True.intro⟩ (by decide +kernel)

theorem p3307853 : Nat.Prime 3307853 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,826963])
    ⟨p2,p2,p826963,True.intro⟩ (by decide +kernel)

theorem p3311831 : Nat.Prime 3311831 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,5,331183])
    ⟨p2,p5,p331183,True.intro⟩ (by decide +kernel)

theorem p3312833 : Nat.Prime 3312833 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,37,1399])
    ⟨p2,p2,p2,p2,p2,p2,p37,p1399,True.intro⟩ (by decide +kernel)

theorem p3320651 : Nat.Prime 3320651 :=
  prime_packet (g:=10) (width:=23) (qs:=[2,5,5,66413])
    ⟨p2,p5,p5,p66413,True.intro⟩ (by decide +kernel)

theorem p3333527 : Nat.Prime 3333527 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,7,238109])
    ⟨p2,p7,p238109,True.intro⟩ (by decide +kernel)

theorem p3339653 : Nat.Prime 3339653 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,834913])
    ⟨p2,p2,p834913,True.intro⟩ (by decide +kernel)

theorem p3343559 : Nat.Prime 3343559 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,53,31543])
    ⟨p2,p53,p31543,True.intro⟩ (by decide +kernel)

theorem p3353599 : Nat.Prime 3353599 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,186311])
    ⟨p2,p3,p3,p186311,True.intro⟩ (by decide +kernel)

theorem p3354119 : Nat.Prime 3354119 :=
  prime_packet (g:=13) (width:=23) (qs:=[2,587,2857])
    ⟨p2,p587,p2857,True.intro⟩ (by decide +kernel)

theorem p3355459 : Nat.Prime 3355459 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,559243])
    ⟨p2,p3,p559243,True.intro⟩ (by decide +kernel)

theorem p3366619 : Nat.Prime 3366619 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,561103])
    ⟨p2,p3,p561103,True.intro⟩ (by decide +kernel)

theorem p3371233 : Nat.Prime 3371233 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,2,2,3,35117])
    ⟨p2,p2,p2,p2,p2,p3,p35117,True.intro⟩ (by decide +kernel)

theorem p3372983 : Nat.Prime 3372983 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1686491])
    ⟨p2,p1686491,True.intro⟩ (by decide +kernel)

theorem p3382777 : Nat.Prime 3382777 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,3,3,3,15661])
    ⟨p2,p2,p2,p3,p3,p3,p15661,True.intro⟩ (by decide +kernel)

theorem p3383207 : Nat.Prime 3383207 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,37,131,349])
    ⟨p2,p37,p131,p349,True.intro⟩ (by decide +kernel)

theorem p3387281 : Nat.Prime 3387281 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,2,2,2,5,13,3257])
    ⟨p2,p2,p2,p2,p5,p13,p3257,True.intro⟩ (by decide +kernel)

theorem p3387467 : Nat.Prime 3387467 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,163,10391])
    ⟨p2,p163,p10391,True.intro⟩ (by decide +kernel)

theorem p3388351 : Nat.Prime 3388351 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,5,5,7,7,461])
    ⟨p2,p3,p5,p5,p7,p7,p461,True.intro⟩ (by decide +kernel)

theorem p3393713 : Nat.Prime 3393713 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,7,157,193])
    ⟨p2,p2,p2,p2,p7,p157,p193,True.intro⟩ (by decide +kernel)

theorem p3394591 : Nat.Prime 3394591 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,5,113153])
    ⟨p2,p3,p5,p113153,True.intro⟩ (by decide +kernel)

theorem p3397759 : Nat.Prime 3397759 :=
  prime_packet (g:=15) (width:=23) (qs:=[2,3,7,7,7,13,127])
    ⟨p2,p3,p7,p7,p7,p13,p127,True.intro⟩ (by decide +kernel)

theorem p3405881 : Nat.Prime 3405881 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,5,85147])
    ⟨p2,p2,p2,p5,p85147,True.intro⟩ (by decide +kernel)

theorem p3415931 : Nat.Prime 3415931 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,5,7,48799])
    ⟨p2,p5,p7,p48799,True.intro⟩ (by decide +kernel)

theorem p3417023 : Nat.Prime 3417023 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,7,41,5953])
    ⟨p2,p7,p41,p5953,True.intro⟩ (by decide +kernel)

theorem p3421499 : Nat.Prime 3421499 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,509,3361])
    ⟨p2,p509,p3361,True.intro⟩ (by decide +kernel)

theorem p3422633 : Nat.Prime 3422633 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,173,2473])
    ⟨p2,p2,p2,p173,p2473,True.intro⟩ (by decide +kernel)

theorem p3425129 : Nat.Prime 3425129 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,7,31,1973])
    ⟨p2,p2,p2,p7,p31,p1973,True.intro⟩ (by decide +kernel)

theorem p3430433 : Nat.Prime 3430433 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,107201])
    ⟨p2,p2,p2,p2,p2,p107201,True.intro⟩ (by decide +kernel)

theorem p3430663 : Nat.Prime 3430663 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,3,571777])
    ⟨p2,p3,p571777,True.intro⟩ (by decide +kernel)

theorem p3433517 : Nat.Prime 3433517 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,269,3191])
    ⟨p2,p2,p269,p3191,True.intro⟩ (by decide +kernel)

theorem p3445499 : Nat.Prime 3445499 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,7,19,12953])
    ⟨p2,p7,p19,p12953,True.intro⟩ (by decide +kernel)

theorem p3445807 : Nat.Prime 3445807 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,3,7,13,6311])
    ⟨p2,p3,p7,p13,p6311,True.intro⟩ (by decide +kernel)

theorem p3445919 : Nat.Prime 3445919 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,7,101,2437])
    ⟨p2,p7,p101,p2437,True.intro⟩ (by decide +kernel)

theorem p3450607 : Nat.Prime 3450607 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,191,3011])
    ⟨p2,p3,p191,p3011,True.intro⟩ (by decide +kernel)

theorem p3475469 : Nat.Prime 3475469 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,868867])
    ⟨p2,p2,p868867,True.intro⟩ (by decide +kernel)

theorem p3478381 : Nat.Prime 3478381 :=
  prime_packet (g:=14) (width:=23) (qs:=[2,2,3,5,57973])
    ⟨p2,p2,p3,p5,p57973,True.intro⟩ (by decide +kernel)

theorem p3479933 : Nat.Prime 3479933 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,869983])
    ⟨p2,p2,p869983,True.intro⟩ (by decide +kernel)

theorem p3484913 : Nat.Prime 3484913 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,173,1259])
    ⟨p2,p2,p2,p2,p173,p1259,True.intro⟩ (by decide +kernel)

theorem p3489487 : Nat.Prime 3489487 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,7,7,11,13,83])
    ⟨p2,p3,p7,p7,p11,p13,p83,True.intro⟩ (by decide +kernel)

theorem p3494089 : Nat.Prime 3494089 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,2,2,3,3,13,3733])
    ⟨p2,p2,p2,p3,p3,p13,p3733,True.intro⟩ (by decide +kernel)

theorem p3494999 : Nat.Prime 3494999 :=
  prime_packet (g:=14) (width:=23) (qs:=[2,13,229,587])
    ⟨p2,p13,p229,p587,True.intro⟩ (by decide +kernel)

theorem p3495413 : Nat.Prime 3495413 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,109,8017])
    ⟨p2,p2,p109,p8017,True.intro⟩ (by decide +kernel)

theorem p3498577 : Nat.Prime 3498577 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,2,3,23,3169])
    ⟨p2,p2,p2,p2,p3,p23,p3169,True.intro⟩ (by decide +kernel)

theorem p3504317 : Nat.Prime 3504317 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,876079])
    ⟨p2,p2,p876079,True.intro⟩ (by decide +kernel)

theorem p3505829 : Nat.Prime 3505829 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,41,21377])
    ⟨p2,p2,p41,p21377,True.intro⟩ (by decide +kernel)

theorem p3518699 : Nat.Prime 3518699 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1759349])
    ⟨p2,p1759349,True.intro⟩ (by decide +kernel)

theorem p3518759 : Nat.Prime 3518759 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,1759379])
    ⟨p2,p1759379,True.intro⟩ (by decide +kernel)

theorem p3527507 : Nat.Prime 3527507 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,37,73,653])
    ⟨p2,p37,p73,p653,True.intro⟩ (by decide +kernel)

theorem p3527803 : Nat.Prime 3527803 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,37,5297])
    ⟨p2,p3,p3,p37,p5297,True.intro⟩ (by decide +kernel)

theorem p3528347 : Nat.Prime 3528347 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1764173])
    ⟨p2,p1764173,True.intro⟩ (by decide +kernel)

theorem p3543811 : Nat.Prime 3543811 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,5,118127])
    ⟨p2,p3,p5,p118127,True.intro⟩ (by decide +kernel)

theorem p3549131 : Nat.Prime 3549131 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,5,13,23,1187])
    ⟨p2,p5,p13,p23,p1187,True.intro⟩ (by decide +kernel)

theorem p3549341 : Nat.Prime 3549341 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,5,177467])
    ⟨p2,p2,p5,p177467,True.intro⟩ (by decide +kernel)

theorem p3551767 : Nat.Prime 3551767 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,3,101,5861])
    ⟨p2,p3,p101,p5861,True.intro⟩ (by decide +kernel)

theorem p3561053 : Nat.Prime 3561053 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,11,80933])
    ⟨p2,p2,p11,p80933,True.intro⟩ (by decide +kernel)

theorem p3568403 : Nat.Prime 3568403 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,17,104953])
    ⟨p2,p17,p104953,True.intro⟩ (by decide +kernel)

theorem p3583417 : Nat.Prime 3583417 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,3,149309])
    ⟨p2,p2,p2,p3,p149309,True.intro⟩ (by decide +kernel)

theorem p3585749 : Nat.Prime 3585749 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,541,1657])
    ⟨p2,p2,p541,p1657,True.intro⟩ (by decide +kernel)

theorem p3592009 : Nat.Prime 3592009 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,2,2,3,3,7,7127])
    ⟨p2,p2,p2,p3,p3,p7,p7127,True.intro⟩ (by decide +kernel)

theorem p3596693 : Nat.Prime 3596693 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,11,43,1901])
    ⟨p2,p2,p11,p43,p1901,True.intro⟩ (by decide +kernel)

theorem p3598691 : Nat.Prime 3598691 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,5,359869])
    ⟨p2,p5,p359869,True.intro⟩ (by decide +kernel)

theorem p3598801 : Nat.Prime 3598801 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,2,2,2,3,5,5,2999])
    ⟨p2,p2,p2,p2,p3,p5,p5,p2999,True.intro⟩ (by decide +kernel)

theorem p3601693 : Nat.Prime 3601693 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,3,33349])
    ⟨p2,p2,p3,p3,p3,p33349,True.intro⟩ (by decide +kernel)

theorem p3611287 : Nat.Prime 3611287 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,7,28661])
    ⟨p2,p3,p3,p7,p28661,True.intro⟩ (by decide +kernel)

theorem p3613079 : Nat.Prime 3613079 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,7,17,17,19,47])
    ⟨p2,p7,p17,p17,p19,p47,True.intro⟩ (by decide +kernel)

theorem p3622121 : Nat.Prime 3622121 :=
  prime_packet (g:=6) (width:=23) (qs:=[2,2,2,5,83,1091])
    ⟨p2,p2,p2,p5,p83,p1091,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
