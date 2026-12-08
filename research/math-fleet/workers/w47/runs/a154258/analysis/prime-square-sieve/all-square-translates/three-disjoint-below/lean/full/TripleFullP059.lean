import AllSquareTriples
import TripleFullP000
import TripleFullP041
import TripleFullP001
import TripleFullP003
import TripleFullP013
import TripleFullP035
import TripleFullP050
import TripleFullP006
import TripleFullP011
import TripleFullP008
import TripleFullP002
import TripleFullP009
import TripleFullP036
import TripleFullP004
import TripleFullP021
import TripleFullP020
import TripleFullP005
import TripleFullP010
import TripleFullP029
import TripleFullP042
import TripleFullP017
import TripleFullP051
import TripleFullP030
import TripleFullP027

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p399149 : Nat.Prime 399149 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,99787])
    ⟨p2,p2,p99787,True.intro⟩ (by decide +kernel)

theorem p399979 : Nat.Prime 399979 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,3,3,823])
    ⟨p2,p3,p3,p3,p3,p3,p823,True.intro⟩ (by decide +kernel)

theorem p399989 : Nat.Prime 399989 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,19,19,277])
    ⟨p2,p2,p19,p19,p277,True.intro⟩ (by decide +kernel)

theorem p400009 : Nat.Prime 400009 :=
  prime_packet (g:=19) (width:=20) (qs:=[2,2,2,3,7,2381])
    ⟨p2,p2,p2,p3,p7,p2381,True.intro⟩ (by decide +kernel)

theorem p400069 : Nat.Prime 400069 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,3,3,11113])
    ⟨p2,p2,p3,p3,p11113,True.intro⟩ (by decide +kernel)

theorem p400093 : Nat.Prime 400093 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,7,11,433])
    ⟨p2,p2,p3,p7,p11,p433,True.intro⟩ (by decide +kernel)

theorem p400207 : Nat.Prime 400207 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,66701])
    ⟨p2,p3,p66701,True.intro⟩ (by decide +kernel)

theorem p400619 : Nat.Prime 400619 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,383,523])
    ⟨p2,p383,p523,True.intro⟩ (by decide +kernel)

theorem p400703 : Nat.Prime 400703 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,200351])
    ⟨p2,p200351,True.intro⟩ (by decide +kernel)

theorem p401309 : Nat.Prime 401309 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,41,2447])
    ⟨p2,p2,p41,p2447,True.intro⟩ (by decide +kernel)

theorem p401321 : Nat.Prime 401321 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,79,127])
    ⟨p2,p2,p2,p5,p79,p127,True.intro⟩ (by decide +kernel)

theorem p401347 : Nat.Prime 401347 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,11,2027])
    ⟨p2,p3,p3,p11,p2027,True.intro⟩ (by decide +kernel)

theorem p401593 : Nat.Prime 401593 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,29,577])
    ⟨p2,p2,p2,p3,p29,p577,True.intro⟩ (by decide +kernel)

theorem p401773 : Nat.Prime 401773 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,7,4783])
    ⟨p2,p2,p3,p7,p4783,True.intro⟩ (by decide +kernel)

theorem p401827 : Nat.Prime 401827 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,193,347])
    ⟨p2,p3,p193,p347,True.intro⟩ (by decide +kernel)

theorem p402053 : Nat.Prime 402053 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,7,83,173])
    ⟨p2,p2,p7,p83,p173,True.intro⟩ (by decide +kernel)

theorem p403219 : Nat.Prime 403219 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,3,19,131])
    ⟨p2,p3,p3,p3,p3,p19,p131,True.intro⟩ (by decide +kernel)

theorem p403243 : Nat.Prime 403243 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,7,9601])
    ⟨p2,p3,p7,p9601,True.intro⟩ (by decide +kernel)

theorem p403331 : Nat.Prime 403331 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,53,761])
    ⟨p2,p5,p53,p761,True.intro⟩ (by decide +kernel)

theorem p403681 : Nat.Prime 403681 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,2,2,3,5,29,29])
    ⟨p2,p2,p2,p2,p2,p3,p5,p29,p29,True.intro⟩ (by decide +kernel)

theorem p404017 : Nat.Prime 404017 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,19,443])
    ⟨p2,p2,p2,p2,p3,p19,p443,True.intro⟩ (by decide +kernel)

theorem p404221 : Nat.Prime 404221 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,5,6737])
    ⟨p2,p2,p3,p5,p6737,True.intro⟩ (by decide +kernel)

theorem p404429 : Nat.Prime 404429 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,101107])
    ⟨p2,p2,p101107,True.intro⟩ (by decide +kernel)

theorem p404539 : Nat.Prime 404539 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,191,353])
    ⟨p2,p3,p191,p353,True.intro⟩ (by decide +kernel)

theorem p405269 : Nat.Prime 405269 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,71,1427])
    ⟨p2,p2,p71,p1427,True.intro⟩ (by decide +kernel)

theorem p405827 : Nat.Prime 405827 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,29,6997])
    ⟨p2,p29,p6997,True.intro⟩ (by decide +kernel)

theorem p405863 : Nat.Prime 405863 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,202931])
    ⟨p2,p202931,True.intro⟩ (by decide +kernel)

theorem p406579 : Nat.Prime 406579 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,3,67763])
    ⟨p2,p3,p67763,True.intro⟩ (by decide +kernel)

theorem p407509 : Nat.Prime 407509 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,29,1171])
    ⟨p2,p2,p3,p29,p1171,True.intro⟩ (by decide +kernel)

theorem p407573 : Nat.Prime 407573 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,11,59,157])
    ⟨p2,p2,p11,p59,p157,True.intro⟩ (by decide +kernel)

theorem p408701 : Nat.Prime 408701 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,5,61,67])
    ⟨p2,p2,p5,p5,p61,p67,True.intro⟩ (by decide +kernel)

theorem p409121 : Nat.Prime 409121 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,2,2,2,5,2557])
    ⟨p2,p2,p2,p2,p2,p5,p2557,True.intro⟩ (by decide +kernel)

theorem p409529 : Nat.Prime 409529 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,2,7,71,103])
    ⟨p2,p2,p2,p7,p71,p103,True.intro⟩ (by decide +kernel)

theorem p409867 : Nat.Prime 409867 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,68311])
    ⟨p2,p3,p68311,True.intro⟩ (by decide +kernel)

theorem p410009 : Nat.Prime 410009 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,53,967])
    ⟨p2,p2,p2,p53,p967,True.intro⟩ (by decide +kernel)

theorem p410149 : Nat.Prime 410149 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,3,11393])
    ⟨p2,p2,p3,p3,p11393,True.intro⟩ (by decide +kernel)

theorem p410383 : Nat.Prime 410383 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,7,3257])
    ⟨p2,p3,p3,p7,p3257,True.intro⟩ (by decide +kernel)

theorem p410477 : Nat.Prime 410477 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,11,19,491])
    ⟨p2,p2,p11,p19,p491,True.intro⟩ (by decide +kernel)

theorem p410687 : Nat.Prime 410687 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,17,47,257])
    ⟨p2,p17,p47,p257,True.intro⟩ (by decide +kernel)

theorem p411557 : Nat.Prime 411557 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,31,3319])
    ⟨p2,p2,p31,p3319,True.intro⟩ (by decide +kernel)

theorem p412123 : Nat.Prime 412123 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,68687])
    ⟨p2,p3,p68687,True.intro⟩ (by decide +kernel)

theorem p412603 : Nat.Prime 412603 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,68767])
    ⟨p2,p3,p68767,True.intro⟩ (by decide +kernel)

theorem p413293 : Nat.Prime 413293 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,11,31,101])
    ⟨p2,p2,p3,p11,p31,p101,True.intro⟩ (by decide +kernel)

theorem p413981 : Nat.Prime 413981 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,7,2957])
    ⟨p2,p2,p5,p7,p2957,True.intro⟩ (by decide +kernel)

theorem p414083 : Nat.Prime 414083 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,207041])
    ⟨p2,p207041,True.intro⟩ (by decide +kernel)

theorem p414643 : Nat.Prime 414643 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,29,2383])
    ⟨p2,p3,p29,p2383,True.intro⟩ (by decide +kernel)

theorem p414703 : Nat.Prime 414703 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,3,23039])
    ⟨p2,p3,p3,p23039,True.intro⟩ (by decide +kernel)

theorem p415013 : Nat.Prime 415013 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,13,23,347])
    ⟨p2,p2,p13,p23,p347,True.intro⟩ (by decide +kernel)

theorem p415031 : Nat.Prime 415031 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,7,7,7,11,11])
    ⟨p2,p5,p7,p7,p7,p11,p11,True.intro⟩ (by decide +kernel)

theorem p415201 : Nat.Prime 415201 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,3,5,5,173])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p173,True.intro⟩ (by decide +kernel)

theorem p415319 : Nat.Prime 415319 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,281,739])
    ⟨p2,p281,p739,True.intro⟩ (by decide +kernel)

theorem p415427 : Nat.Prime 415427 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,11,23,821])
    ⟨p2,p11,p23,p821,True.intro⟩ (by decide +kernel)

theorem p415603 : Nat.Prime 415603 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,11,2099])
    ⟨p2,p3,p3,p11,p2099,True.intro⟩ (by decide +kernel)

theorem p415759 : Nat.Prime 415759 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,7,19,521])
    ⟨p2,p3,p7,p19,p521,True.intro⟩ (by decide +kernel)

theorem p415969 : Nat.Prime 415969 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,2,2,3,7,619])
    ⟨p2,p2,p2,p2,p2,p3,p7,p619,True.intro⟩ (by decide +kernel)

theorem p416201 : Nat.Prime 416201 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,2,5,5,2081])
    ⟨p2,p2,p2,p5,p5,p2081,True.intro⟩ (by decide +kernel)

theorem p416441 : Nat.Prime 416441 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,29,359])
    ⟨p2,p2,p2,p5,p29,p359,True.intro⟩ (by decide +kernel)

theorem p416761 : Nat.Prime 416761 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,2,2,3,5,23,151])
    ⟨p2,p2,p2,p3,p5,p23,p151,True.intro⟩ (by decide +kernel)

theorem p416833 : Nat.Prime 416833 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,2,2,3,13,167])
    ⟨p2,p2,p2,p2,p2,p2,p3,p13,p167,True.intro⟩ (by decide +kernel)

theorem p417113 : Nat.Prime 417113 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,17,3067])
    ⟨p2,p2,p2,p17,p3067,True.intro⟩ (by decide +kernel)

theorem p417623 : Nat.Prime 417623 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,17,71,173])
    ⟨p2,p17,p71,p173,True.intro⟩ (by decide +kernel)

theorem p417941 : Nat.Prime 417941 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,20897])
    ⟨p2,p2,p5,p20897,True.intro⟩ (by decide +kernel)

theorem p418699 : Nat.Prime 418699 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,3,7,3323])
    ⟨p2,p3,p3,p7,p3323,True.intro⟩ (by decide +kernel)

theorem p418751 : Nat.Prime 418751 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,5,5,5,5,67])
    ⟨p2,p5,p5,p5,p5,p5,p67,True.intro⟩ (by decide +kernel)

theorem p418921 : Nat.Prime 418921 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,3,5,3491])
    ⟨p2,p2,p2,p3,p5,p3491,True.intro⟩ (by decide +kernel)

theorem p419351 : Nat.Prime 419351 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,5,8387])
    ⟨p2,p5,p5,p8387,True.intro⟩ (by decide +kernel)

theorem p419429 : Nat.Prime 419429 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,23,47,97])
    ⟨p2,p2,p23,p47,p97,True.intro⟩ (by decide +kernel)

theorem p419591 : Nat.Prime 419591 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,41959])
    ⟨p2,p5,p41959,True.intro⟩ (by decide +kernel)

theorem p419603 : Nat.Prime 419603 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,209801])
    ⟨p2,p209801,True.intro⟩ (by decide +kernel)

theorem p419933 : Nat.Prime 419933 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,277,379])
    ⟨p2,p2,p277,p379,True.intro⟩ (by decide +kernel)

theorem p420149 : Nat.Prime 420149 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,105037])
    ⟨p2,p2,p105037,True.intro⟩ (by decide +kernel)

theorem p420191 : Nat.Prime 420191 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,5,42019])
    ⟨p2,p5,p42019,True.intro⟩ (by decide +kernel)

theorem p420479 : Nat.Prime 420479 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,17,83,149])
    ⟨p2,p17,p83,p149,True.intro⟩ (by decide +kernel)

theorem p421019 : Nat.Prime 421019 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,13,16193])
    ⟨p2,p13,p16193,True.intro⟩ (by decide +kernel)

theorem p421159 : Nat.Prime 421159 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,3,17,4129])
    ⟨p2,p3,p17,p4129,True.intro⟩ (by decide +kernel)

theorem p421381 : Nat.Prime 421381 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,3,5,2341])
    ⟨p2,p2,p3,p3,p5,p2341,True.intro⟩ (by decide +kernel)

theorem p421717 : Nat.Prime 421717 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,113,311])
    ⟨p2,p2,p3,p113,p311,True.intro⟩ (by decide +kernel)

theorem p422083 : Nat.Prime 422083 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,131,179])
    ⟨p2,p3,p3,p131,p179,True.intro⟩ (by decide +kernel)

theorem p422927 : Nat.Prime 422927 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,17,1777])
    ⟨p2,p7,p17,p1777,True.intro⟩ (by decide +kernel)

theorem p423961 : Nat.Prime 423961 :=
  prime_packet (g:=14) (width:=20) (qs:=[2,2,2,3,5,3533])
    ⟨p2,p2,p2,p3,p5,p3533,True.intro⟩ (by decide +kernel)

theorem p424091 : Nat.Prime 424091 :=
  prime_packet (g:=10) (width:=20) (qs:=[2,5,42409])
    ⟨p2,p5,p42409,True.intro⟩ (by decide +kernel)

theorem p424397 : Nat.Prime 424397 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,7,23,659])
    ⟨p2,p2,p7,p23,p659,True.intro⟩ (by decide +kernel)

theorem p424661 : Nat.Prime 424661 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,17,1249])
    ⟨p2,p2,p5,p17,p1249,True.intro⟩ (by decide +kernel)

theorem p424903 : Nat.Prime 424903 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,23,3079])
    ⟨p2,p3,p23,p3079,True.intro⟩ (by decide +kernel)

theorem p425317 : Nat.Prime 425317 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,23,23,67])
    ⟨p2,p2,p3,p23,p23,p67,True.intro⟩ (by decide +kernel)

theorem p425783 : Nat.Prime 425783 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,7,17,1789])
    ⟨p2,p7,p17,p1789,True.intro⟩ (by decide +kernel)

theorem p425819 : Nat.Prime 425819 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,212909])
    ⟨p2,p212909,True.intro⟩ (by decide +kernel)

theorem p426389 : Nat.Prime 426389 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,37,43,67])
    ⟨p2,p2,p37,p43,p67,True.intro⟩ (by decide +kernel)

theorem p426527 : Nat.Prime 426527 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,213263])
    ⟨p2,p213263,True.intro⟩ (by decide +kernel)

theorem p426859 : Nat.Prime 426859 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,71143])
    ⟨p2,p3,p71143,True.intro⟩ (by decide +kernel)

theorem p427597 : Nat.Prime 427597 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,3,13,2741])
    ⟨p2,p2,p3,p13,p2741,True.intro⟩ (by decide +kernel)

theorem p428167 : Nat.Prime 428167 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,3,3,3,3,3,881])
    ⟨p2,p3,p3,p3,p3,p3,p881,True.intro⟩ (by decide +kernel)

theorem p428489 : Nat.Prime 428489 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,19,2819])
    ⟨p2,p2,p2,p19,p2819,True.intro⟩ (by decide +kernel)

theorem p428531 : Nat.Prime 428531 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,42853])
    ⟨p2,p5,p42853,True.intro⟩ (by decide +kernel)

theorem p429797 : Nat.Prime 429797 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,107449])
    ⟨p2,p2,p107449,True.intro⟩ (by decide +kernel)

theorem p430357 : Nat.Prime 430357 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,35863])
    ⟨p2,p2,p3,p35863,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
