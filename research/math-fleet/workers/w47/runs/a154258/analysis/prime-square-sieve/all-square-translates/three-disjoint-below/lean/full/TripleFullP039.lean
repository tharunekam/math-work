import AllSquareTriples
import TripleFullP000
import TripleFullP029
import TripleFullP001
import TripleFullP015
import TripleFullP003
import TripleFullP020
import TripleFullP002
import TripleFullP005
import TripleFullP006
import TripleFullP009
import TripleFullP030
import TripleFullP016
import TripleFullP004
import TripleFullP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p82657 : Nat.Prime 82657 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,2,2,3,3,7,41])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p41,True.intro⟩ (by decide +kernel)

theorem p82729 : Nat.Prime 82729 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,3,3,383])
    ⟨p2,p2,p2,p3,p3,p3,p383,True.intro⟩ (by decide +kernel)

theorem p83063 : Nat.Prime 83063 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,17,349])
    ⟨p2,p7,p17,p349,True.intro⟩ (by decide +kernel)

theorem p83177 : Nat.Prime 83177 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,37,281])
    ⟨p2,p2,p2,p37,p281,True.intro⟩ (by decide +kernel)

theorem p83203 : Nat.Prime 83203 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,7,7,283])
    ⟨p2,p3,p7,p7,p283,True.intro⟩ (by decide +kernel)

theorem p83221 : Nat.Prime 83221 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,3,5,19,73])
    ⟨p2,p2,p3,p5,p19,p73,True.intro⟩ (by decide +kernel)

theorem p83227 : Nat.Prime 83227 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,11,13,97])
    ⟨p2,p3,p11,p13,p97,True.intro⟩ (by decide +kernel)

theorem p83231 : Nat.Prime 83231 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,29,41])
    ⟨p2,p5,p7,p29,p41,True.intro⟩ (by decide +kernel)

theorem p83233 : Nat.Prime 83233 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,2,3,3,17,17])
    ⟨p2,p2,p2,p2,p2,p3,p3,p17,p17,True.intro⟩ (by decide +kernel)

theorem p83243 : Nat.Prime 83243 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,41621])
    ⟨p2,p41621,True.intro⟩ (by decide +kernel)

theorem p83383 : Nat.Prime 83383 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13,1069])
    ⟨p2,p3,p13,p1069,True.intro⟩ (by decide +kernel)

theorem p83437 : Nat.Prime 83437 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,17,409])
    ⟨p2,p2,p3,p17,p409,True.intro⟩ (by decide +kernel)

theorem p83443 : Nat.Prime 83443 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,13907])
    ⟨p2,p3,p13907,True.intro⟩ (by decide +kernel)

theorem p83459 : Nat.Prime 83459 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,41729])
    ⟨p2,p41729,True.intro⟩ (by decide +kernel)

theorem p83561 : Nat.Prime 83561 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,2089])
    ⟨p2,p2,p2,p5,p2089,True.intro⟩ (by decide +kernel)

theorem p83579 : Nat.Prime 83579 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,29,131])
    ⟨p2,p11,p29,p131,True.intro⟩ (by decide +kernel)

theorem p83663 : Nat.Prime 83663 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,59,709])
    ⟨p2,p59,p709,True.intro⟩ (by decide +kernel)

theorem p83717 : Nat.Prime 83717 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,20929])
    ⟨p2,p2,p20929,True.intro⟩ (by decide +kernel)

theorem p83761 : Nat.Prime 83761 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,3,5,349])
    ⟨p2,p2,p2,p2,p3,p5,p349,True.intro⟩ (by decide +kernel)

theorem p83833 : Nat.Prime 83833 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,7,499])
    ⟨p2,p2,p2,p3,p7,p499,True.intro⟩ (by decide +kernel)

theorem p83843 : Nat.Prime 83843 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,37,103])
    ⟨p2,p11,p37,p103,True.intro⟩ (by decide +kernel)

theorem p83969 : Nat.Prime 83969 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,2,2,2,2,41])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p41,True.intro⟩ (by decide +kernel)

theorem p84089 : Nat.Prime 84089 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,23,457])
    ⟨p2,p2,p2,p23,p457,True.intro⟩ (by decide +kernel)

theorem p84127 : Nat.Prime 84127 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,2003])
    ⟨p2,p3,p7,p2003,True.intro⟩ (by decide +kernel)

theorem p84179 : Nat.Prime 84179 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,42089])
    ⟨p2,p42089,True.intro⟩ (by decide +kernel)

theorem p84263 : Nat.Prime 84263 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,42131])
    ⟨p2,p42131,True.intro⟩ (by decide +kernel)

theorem p84313 : Nat.Prime 84313 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,1171])
    ⟨p2,p2,p2,p3,p3,p1171,True.intro⟩ (by decide +kernel)

theorem p84389 : Nat.Prime 84389 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17,17,73])
    ⟨p2,p2,p17,p17,p73,True.intro⟩ (by decide +kernel)

theorem p84391 : Nat.Prime 84391 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,29,97])
    ⟨p2,p3,p5,p29,p97,True.intro⟩ (by decide +kernel)

theorem p84421 : Nat.Prime 84421 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,5,7,67])
    ⟨p2,p2,p3,p3,p5,p7,p67,True.intro⟩ (by decide +kernel)

theorem p84521 : Nat.Prime 84521 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,2113])
    ⟨p2,p2,p2,p5,p2113,True.intro⟩ (by decide +kernel)

theorem p84559 : Nat.Prime 84559 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,17,829])
    ⟨p2,p3,p17,p829,True.intro⟩ (by decide +kernel)

theorem p84631 : Nat.Prime 84631 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,5,7,13,31])
    ⟨p2,p3,p5,p7,p13,p31,True.intro⟩ (by decide +kernel)

theorem p84697 : Nat.Prime 84697 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,3529])
    ⟨p2,p2,p2,p3,p3529,True.intro⟩ (by decide +kernel)

theorem p84811 : Nat.Prime 84811 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,11,257])
    ⟨p2,p3,p5,p11,p257,True.intro⟩ (by decide +kernel)

theorem p84913 : Nat.Prime 84913 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,29,61])
    ⟨p2,p2,p2,p2,p3,p29,p61,True.intro⟩ (by decide +kernel)

theorem p85061 : Nat.Prime 85061 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,4253])
    ⟨p2,p2,p5,p4253,True.intro⟩ (by decide +kernel)

theorem p85081 : Nat.Prime 85081 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,709])
    ⟨p2,p2,p2,p3,p5,p709,True.intro⟩ (by decide +kernel)

theorem p85147 : Nat.Prime 85147 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,23,617])
    ⟨p2,p3,p23,p617,True.intro⟩ (by decide +kernel)

theorem p85199 : Nat.Prime 85199 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,41,1039])
    ⟨p2,p41,p1039,True.intro⟩ (by decide +kernel)

theorem p85229 : Nat.Prime 85229 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,11,13,149])
    ⟨p2,p2,p11,p13,p149,True.intro⟩ (by decide +kernel)

theorem p85469 : Nat.Prime 85469 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,23,929])
    ⟨p2,p2,p23,p929,True.intro⟩ (by decide +kernel)

theorem p85549 : Nat.Prime 85549 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7129])
    ⟨p2,p2,p3,p7129,True.intro⟩ (by decide +kernel)

theorem p85571 : Nat.Prime 85571 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,43,199])
    ⟨p2,p5,p43,p199,True.intro⟩ (by decide +kernel)

theorem p85643 : Nat.Prime 85643 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,42821])
    ⟨p2,p42821,True.intro⟩ (by decide +kernel)

theorem p85733 : Nat.Prime 85733 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,21433])
    ⟨p2,p2,p21433,True.intro⟩ (by decide +kernel)

theorem p86011 : Nat.Prime 86011 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,5,47,61])
    ⟨p2,p3,p5,p47,p61,True.intro⟩ (by decide +kernel)

theorem p86027 : Nat.Prime 86027 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,43013])
    ⟨p2,p43013,True.intro⟩ (by decide +kernel)

theorem p86083 : Nat.Prime 86083 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,14347])
    ⟨p2,p3,p14347,True.intro⟩ (by decide +kernel)

theorem p86179 : Nat.Prime 86179 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,53,271])
    ⟨p2,p3,p53,p271,True.intro⟩ (by decide +kernel)

theorem p86197 : Nat.Prime 86197 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,653])
    ⟨p2,p2,p3,p11,p653,True.intro⟩ (by decide +kernel)

theorem p86201 : Nat.Prime 86201 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,5,431])
    ⟨p2,p2,p2,p5,p5,p431,True.intro⟩ (by decide +kernel)

theorem p86287 : Nat.Prime 86287 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,73,197])
    ⟨p2,p3,p73,p197,True.intro⟩ (by decide +kernel)

theorem p86357 : Nat.Prime 86357 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,21589])
    ⟨p2,p2,p21589,True.intro⟩ (by decide +kernel)

theorem p86371 : Nat.Prime 86371 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,2879])
    ⟨p2,p3,p5,p2879,True.intro⟩ (by decide +kernel)

theorem p86399 : Nat.Prime 86399 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,13,3323])
    ⟨p2,p13,p3323,True.intro⟩ (by decide +kernel)

theorem p86579 : Nat.Prime 86579 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,73,593])
    ⟨p2,p73,p593,True.intro⟩ (by decide +kernel)

theorem p86689 : Nat.Prime 86689 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,3,3,7,43])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p43,True.intro⟩ (by decide +kernel)

theorem p86693 : Nat.Prime 86693 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,21673])
    ⟨p2,p2,p21673,True.intro⟩ (by decide +kernel)

theorem p86767 : Nat.Prime 86767 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,14461])
    ⟨p2,p3,p14461,True.intro⟩ (by decide +kernel)

theorem p86783 : Nat.Prime 86783 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,43391])
    ⟨p2,p43391,True.intro⟩ (by decide +kernel)

theorem p86851 : Nat.Prime 86851 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,5,193])
    ⟨p2,p3,p3,p5,p5,p193,True.intro⟩ (by decide +kernel)

theorem p86969 : Nat.Prime 86969 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1553])
    ⟨p2,p2,p2,p7,p1553,True.intro⟩ (by decide +kernel)

theorem p86981 : Nat.Prime 86981 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,4349])
    ⟨p2,p2,p5,p4349,True.intro⟩ (by decide +kernel)

theorem p87049 : Nat.Prime 87049 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,3,3,3,13,31])
    ⟨p2,p2,p2,p3,p3,p3,p13,p31,True.intro⟩ (by decide +kernel)

theorem p87119 : Nat.Prime 87119 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,43,1013])
    ⟨p2,p43,p1013,True.intro⟩ (by decide +kernel)

theorem p87133 : Nat.Prime 87133 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,53,137])
    ⟨p2,p2,p3,p53,p137,True.intro⟩ (by decide +kernel)

theorem p87179 : Nat.Prime 87179 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,13,479])
    ⟨p2,p7,p13,p479,True.intro⟩ (by decide +kernel)

theorem p87187 : Nat.Prime 87187 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,11,1321])
    ⟨p2,p3,p11,p1321,True.intro⟩ (by decide +kernel)

theorem p87251 : Nat.Prime 87251 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,5,349])
    ⟨p2,p5,p5,p5,p349,True.intro⟩ (by decide +kernel)

theorem p87473 : Nat.Prime 87473 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,7,11,71])
    ⟨p2,p2,p2,p2,p7,p11,p71,True.intro⟩ (by decide +kernel)

theorem p87539 : Nat.Prime 87539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,11,23,173])
    ⟨p2,p11,p23,p173,True.intro⟩ (by decide +kernel)

theorem p87541 : Nat.Prime 87541 :=
  prime_packet (g:=18) (width:=18) (qs:=[2,2,3,5,1459])
    ⟨p2,p2,p3,p5,p1459,True.intro⟩ (by decide +kernel)

theorem p87613 : Nat.Prime 87613 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7,7,149])
    ⟨p2,p2,p3,p7,p7,p149,True.intro⟩ (by decide +kernel)

theorem p87643 : Nat.Prime 87643 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,541])
    ⟨p2,p3,p3,p3,p3,p541,True.intro⟩ (by decide +kernel)

theorem p87743 : Nat.Prime 87743 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,19,2309])
    ⟨p2,p19,p2309,True.intro⟩ (by decide +kernel)

theorem p87853 : Nat.Prime 87853 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7321])
    ⟨p2,p2,p3,p7321,True.intro⟩ (by decide +kernel)

theorem p88007 : Nat.Prime 88007 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,79,557])
    ⟨p2,p79,p557,True.intro⟩ (by decide +kernel)

theorem p88019 : Nat.Prime 88019 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,6287])
    ⟨p2,p7,p6287,True.intro⟩ (by decide +kernel)

theorem p88237 : Nat.Prime 88237 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,19,43])
    ⟨p2,p2,p3,p3,p3,p19,p43,True.intro⟩ (by decide +kernel)

theorem p88379 : Nat.Prime 88379 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,44189])
    ⟨p2,p44189,True.intro⟩ (by decide +kernel)

theorem p88411 : Nat.Prime 88411 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,7,421])
    ⟨p2,p3,p5,p7,p421,True.intro⟩ (by decide +kernel)

theorem p88423 : Nat.Prime 88423 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,14737])
    ⟨p2,p3,p14737,True.intro⟩ (by decide +kernel)

theorem p88427 : Nat.Prime 88427 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,19,179])
    ⟨p2,p13,p19,p179,True.intro⟩ (by decide +kernel)

theorem p88547 : Nat.Prime 88547 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,44273])
    ⟨p2,p44273,True.intro⟩ (by decide +kernel)

theorem p88651 : Nat.Prime 88651 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5,5,197])
    ⟨p2,p3,p3,p5,p5,p197,True.intro⟩ (by decide +kernel)

theorem p88661 : Nat.Prime 88661 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,11,13,31])
    ⟨p2,p2,p5,p11,p13,p31,True.intro⟩ (by decide +kernel)

theorem p88681 : Nat.Prime 88681 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,739])
    ⟨p2,p2,p2,p3,p5,p739,True.intro⟩ (by decide +kernel)

theorem p88747 : Nat.Prime 88747 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,7,2113])
    ⟨p2,p3,p7,p2113,True.intro⟩ (by decide +kernel)

theorem p88853 : Nat.Prime 88853 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,97,229])
    ⟨p2,p2,p97,p229,True.intro⟩ (by decide +kernel)

theorem p88951 : Nat.Prime 88951 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,593])
    ⟨p2,p3,p5,p5,p593,True.intro⟩ (by decide +kernel)

theorem p89101 : Nat.Prime 89101 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,3,5,5,11])
    ⟨p2,p2,p3,p3,p3,p3,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p89113 : Nat.Prime 89113 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,47,79])
    ⟨p2,p2,p2,p3,p47,p79,True.intro⟩ (by decide +kernel)

theorem p89371 : Nat.Prime 89371 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,5,331])
    ⟨p2,p3,p3,p3,p5,p331,True.intro⟩ (by decide +kernel)

theorem p89399 : Nat.Prime 89399 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,44699])
    ⟨p2,p44699,True.intro⟩ (by decide +kernel)

theorem p89413 : Nat.Prime 89413 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,7451])
    ⟨p2,p2,p3,p7451,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
