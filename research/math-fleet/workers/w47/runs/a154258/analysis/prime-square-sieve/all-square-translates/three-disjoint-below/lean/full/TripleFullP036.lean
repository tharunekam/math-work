import AllSquareTriples
import TripleFullP000
import TripleFullP005
import TripleFullP026
import TripleFullP003
import TripleFullP001
import TripleFullP013
import TripleFullP018
import TripleFullP007
import TripleFullP002
import TripleFullP006
import TripleFullP011
import TripleFullP027
import TripleFullP008
import TripleFullP014

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p67807 : Nat.Prime 67807 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3767])
    ⟨p2,p3,p3,p3767,True.intro⟩ (by decide +kernel)

theorem p67883 : Nat.Prime 67883 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,33941])
    ⟨p2,p33941,True.intro⟩ (by decide +kernel)

theorem p67933 : Nat.Prime 67933 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,17,37])
    ⟨p2,p2,p3,p3,p3,p17,p37,True.intro⟩ (by decide +kernel)

theorem p67939 : Nat.Prime 67939 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,13,13,67])
    ⟨p2,p3,p13,p13,p67,True.intro⟩ (by decide +kernel)

theorem p68111 : Nat.Prime 68111 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,7,139])
    ⟨p2,p5,p7,p7,p139,True.intro⟩ (by decide +kernel)

theorem p68113 : Nat.Prime 68113 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,3,11,43])
    ⟨p2,p2,p2,p2,p3,p3,p11,p43,True.intro⟩ (by decide +kernel)

theorem p68147 : Nat.Prime 68147 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,2621])
    ⟨p2,p13,p2621,True.intro⟩ (by decide +kernel)

theorem p68281 : Nat.Prime 68281 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,5,569])
    ⟨p2,p2,p2,p3,p5,p569,True.intro⟩ (by decide +kernel)

theorem p68311 : Nat.Prime 68311 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,3,5,11,23])
    ⟨p2,p3,p3,p3,p5,p11,p23,True.intro⟩ (by decide +kernel)

theorem p68329 : Nat.Prime 68329 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,3,13,73])
    ⟨p2,p2,p2,p3,p3,p13,p73,True.intro⟩ (by decide +kernel)

theorem p68477 : Nat.Prime 68477 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17,19,53])
    ⟨p2,p2,p17,p19,p53,True.intro⟩ (by decide +kernel)

theorem p68539 : Nat.Prime 68539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11423])
    ⟨p2,p3,p11423,True.intro⟩ (by decide +kernel)

theorem p68669 : Nat.Prime 68669 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17167])
    ⟨p2,p2,p17167,True.intro⟩ (by decide +kernel)

theorem p68687 : Nat.Prime 68687 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,61,563])
    ⟨p2,p61,p563,True.intro⟩ (by decide +kernel)

theorem p68743 : Nat.Prime 68743 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,19,67])
    ⟨p2,p3,p3,p3,p19,p67,True.intro⟩ (by decide +kernel)

theorem p68767 : Nat.Prime 68767 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,73,157])
    ⟨p2,p3,p73,p157,True.intro⟩ (by decide +kernel)

theorem p68863 : Nat.Prime 68863 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,23,499])
    ⟨p2,p3,p23,p499,True.intro⟩ (by decide +kernel)

theorem p68917 : Nat.Prime 68917 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,5743])
    ⟨p2,p2,p3,p5743,True.intro⟩ (by decide +kernel)

theorem p69001 : Nat.Prime 69001 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,3,5,5,5,23])
    ⟨p2,p2,p2,p3,p5,p5,p5,p23,True.intro⟩ (by decide +kernel)

theorem p69029 : Nat.Prime 69029 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17257])
    ⟨p2,p2,p17257,True.intro⟩ (by decide +kernel)

theorem p69073 : Nat.Prime 69073 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,2,3,1439])
    ⟨p2,p2,p2,p2,p3,p1439,True.intro⟩ (by decide +kernel)

theorem p69127 : Nat.Prime 69127 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,41,281])
    ⟨p2,p3,p41,p281,True.intro⟩ (by decide +kernel)

theorem p69221 : Nat.Prime 69221 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,3461])
    ⟨p2,p2,p5,p3461,True.intro⟩ (by decide +kernel)

theorem p69371 : Nat.Prime 69371 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7,991])
    ⟨p2,p5,p7,p991,True.intro⟩ (by decide +kernel)

theorem p69401 : Nat.Prime 69401 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,5,5,347])
    ⟨p2,p2,p2,p5,p5,p347,True.intro⟩ (by decide +kernel)

theorem p69403 : Nat.Prime 69403 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,3,43,269])
    ⟨p2,p3,p43,p269,True.intro⟩ (by decide +kernel)

theorem p69439 : Nat.Prime 69439 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,71,163])
    ⟨p2,p3,p71,p163,True.intro⟩ (by decide +kernel)

theorem p69457 : Nat.Prime 69457 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,1447])
    ⟨p2,p2,p2,p2,p3,p1447,True.intro⟩ (by decide +kernel)

theorem p69493 : Nat.Prime 69493 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5791])
    ⟨p2,p2,p3,p5791,True.intro⟩ (by decide +kernel)

theorem p69539 : Nat.Prime 69539 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,4967])
    ⟨p2,p7,p4967,True.intro⟩ (by decide +kernel)

theorem p69557 : Nat.Prime 69557 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17389])
    ⟨p2,p2,p17389,True.intro⟩ (by decide +kernel)

theorem p69661 : Nat.Prime 69661 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,3,3,5,43])
    ⟨p2,p2,p3,p3,p3,p3,p5,p43,True.intro⟩ (by decide +kernel)

theorem p69737 : Nat.Prime 69737 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,23,379])
    ⟨p2,p2,p2,p23,p379,True.intro⟩ (by decide +kernel)

theorem p69739 : Nat.Prime 69739 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,59,197])
    ⟨p2,p3,p59,p197,True.intro⟩ (by decide +kernel)

theorem p69929 : Nat.Prime 69929 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,8741])
    ⟨p2,p2,p2,p8741,True.intro⟩ (by decide +kernel)

theorem p69931 : Nat.Prime 69931 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,5,7,37])
    ⟨p2,p3,p3,p3,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p69941 : Nat.Prime 69941 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,13,269])
    ⟨p2,p2,p5,p13,p269,True.intro⟩ (by decide +kernel)

theorem p69991 : Nat.Prime 69991 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,2333])
    ⟨p2,p3,p5,p2333,True.intro⟩ (by decide +kernel)

theorem p70003 : Nat.Prime 70003 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3889])
    ⟨p2,p3,p3,p3889,True.intro⟩ (by decide +kernel)

theorem p70139 : Nat.Prime 70139 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,35069])
    ⟨p2,p35069,True.intro⟩ (by decide +kernel)

theorem p70201 : Nat.Prime 70201 :=
  prime_packet (g:=14) (width:=18) (qs:=[2,2,2,3,3,3,5,5,13])
    ⟨p2,p2,p2,p3,p3,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p70223 : Nat.Prime 70223 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,35111])
    ⟨p2,p35111,True.intro⟩ (by decide +kernel)

theorem p70241 : Nat.Prime 70241 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,2,2,2,5,439])
    ⟨p2,p2,p2,p2,p2,p5,p439,True.intro⟩ (by decide +kernel)

theorem p70289 : Nat.Prime 70289 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,23,191])
    ⟨p2,p2,p2,p2,p23,p191,True.intro⟩ (by decide +kernel)

theorem p70309 : Nat.Prime 70309 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,3,3,3,7,31])
    ⟨p2,p2,p3,p3,p3,p3,p7,p31,True.intro⟩ (by decide +kernel)

theorem p70327 : Nat.Prime 70327 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,3,3907])
    ⟨p2,p3,p3,p3907,True.intro⟩ (by decide +kernel)

theorem p70381 : Nat.Prime 70381 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,3,5,17,23])
    ⟨p2,p2,p3,p3,p5,p17,p23,True.intro⟩ (by decide +kernel)

theorem p70423 : Nat.Prime 70423 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,11,11,97])
    ⟨p2,p3,p11,p11,p97,True.intro⟩ (by decide +kernel)

theorem p70457 : Nat.Prime 70457 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,8807])
    ⟨p2,p2,p2,p8807,True.intro⟩ (by decide +kernel)

theorem p70481 : Nat.Prime 70481 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,881])
    ⟨p2,p2,p2,p2,p5,p881,True.intro⟩ (by decide +kernel)

theorem p70573 : Nat.Prime 70573 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5881])
    ⟨p2,p2,p3,p5881,True.intro⟩ (by decide +kernel)

theorem p70717 : Nat.Prime 70717 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,71,83])
    ⟨p2,p2,p3,p71,p83,True.intro⟩ (by decide +kernel)

theorem p70769 : Nat.Prime 70769 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,4423])
    ⟨p2,p2,p2,p2,p4423,True.intro⟩ (by decide +kernel)

theorem p70793 : Nat.Prime 70793 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,8849])
    ⟨p2,p2,p2,p8849,True.intro⟩ (by decide +kernel)

theorem p70843 : Nat.Prime 70843 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11807])
    ⟨p2,p3,p11807,True.intro⟩ (by decide +kernel)

theorem p70901 : Nat.Prime 70901 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,709])
    ⟨p2,p2,p5,p5,p709,True.intro⟩ (by decide +kernel)

theorem p70957 : Nat.Prime 70957 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3,3,3,73])
    ⟨p2,p2,p3,p3,p3,p3,p3,p73,True.intro⟩ (by decide +kernel)

theorem p70979 : Nat.Prime 70979 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,23,1543])
    ⟨p2,p23,p1543,True.intro⟩ (by decide +kernel)

theorem p70999 : Nat.Prime 70999 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,11833])
    ⟨p2,p3,p11833,True.intro⟩ (by decide +kernel)

theorem p71011 : Nat.Prime 71011 :=
  prime_packet (g:=15) (width:=18) (qs:=[2,3,3,3,5,263])
    ⟨p2,p3,p3,p3,p5,p263,True.intro⟩ (by decide +kernel)

theorem p71023 : Nat.Prime 71023 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,7,19,89])
    ⟨p2,p3,p7,p19,p89,True.intro⟩ (by decide +kernel)

theorem p71059 : Nat.Prime 71059 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,13,911])
    ⟨p2,p3,p13,p911,True.intro⟩ (by decide +kernel)

theorem p71069 : Nat.Prime 71069 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,109,163])
    ⟨p2,p2,p109,p163,True.intro⟩ (by decide +kernel)

theorem p71081 : Nat.Prime 71081 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,1777])
    ⟨p2,p2,p2,p5,p1777,True.intro⟩ (by decide +kernel)

theorem p71129 : Nat.Prime 71129 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,17,523])
    ⟨p2,p2,p2,p17,p523,True.intro⟩ (by decide +kernel)

theorem p71143 : Nat.Prime 71143 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,71,167])
    ⟨p2,p3,p71,p167,True.intro⟩ (by decide +kernel)

theorem p71161 : Nat.Prime 71161 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,5,593])
    ⟨p2,p2,p2,p3,p5,p593,True.intro⟩ (by decide +kernel)

theorem p71171 : Nat.Prime 71171 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,11,647])
    ⟨p2,p5,p11,p647,True.intro⟩ (by decide +kernel)

theorem p71233 : Nat.Prime 71233 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,2,2,3,7,53])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p53,True.intro⟩ (by decide +kernel)

theorem p71341 : Nat.Prime 71341 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,5,29,41])
    ⟨p2,p2,p3,p5,p29,p41,True.intro⟩ (by decide +kernel)

theorem p71347 : Nat.Prime 71347 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11,23,47])
    ⟨p2,p3,p11,p23,p47,True.intro⟩ (by decide +kernel)

theorem p71353 : Nat.Prime 71353 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,991])
    ⟨p2,p2,p2,p3,p3,p991,True.intro⟩ (by decide +kernel)

theorem p71429 : Nat.Prime 71429 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,2551])
    ⟨p2,p2,p7,p2551,True.intro⟩ (by decide +kernel)

theorem p71443 : Nat.Prime 71443 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,3,3,3,3,3,3,7,7])
    ⟨p2,p3,p3,p3,p3,p3,p3,p7,p7,True.intro⟩ (by decide +kernel)

theorem p71453 : Nat.Prime 71453 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17863])
    ⟨p2,p2,p17863,True.intro⟩ (by decide +kernel)

theorem p71483 : Nat.Prime 71483 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,103,347])
    ⟨p2,p103,p347,True.intro⟩ (by decide +kernel)

theorem p71597 : Nat.Prime 71597 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,2557])
    ⟨p2,p2,p7,p2557,True.intro⟩ (by decide +kernel)

theorem p71693 : Nat.Prime 71693 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,17923])
    ⟨p2,p2,p17923,True.intro⟩ (by decide +kernel)

theorem p71849 : Nat.Prime 71849 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1283])
    ⟨p2,p2,p2,p7,p1283,True.intro⟩ (by decide +kernel)

theorem p71933 : Nat.Prime 71933 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,7,367])
    ⟨p2,p2,p7,p7,p367,True.intro⟩ (by decide +kernel)

theorem p71947 : Nat.Prime 71947 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,7,571])
    ⟨p2,p3,p3,p7,p571,True.intro⟩ (by decide +kernel)

theorem p72073 : Nat.Prime 72073 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,7,11,13])
    ⟨p2,p2,p2,p3,p3,p7,p11,p13,True.intro⟩ (by decide +kernel)

theorem p72101 : Nat.Prime 72101 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,5,7,103])
    ⟨p2,p2,p5,p5,p7,p103,True.intro⟩ (by decide +kernel)

theorem p72103 : Nat.Prime 72103 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,61,197])
    ⟨p2,p3,p61,p197,True.intro⟩ (by decide +kernel)

theorem p72139 : Nat.Prime 72139 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11,1093])
    ⟨p2,p3,p11,p1093,True.intro⟩ (by decide +kernel)

theorem p72269 : Nat.Prime 72269 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,7,29,89])
    ⟨p2,p2,p7,p29,p89,True.intro⟩ (by decide +kernel)

theorem p72337 : Nat.Prime 72337 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,2,3,11,137])
    ⟨p2,p2,p2,p2,p3,p11,p137,True.intro⟩ (by decide +kernel)

theorem p72353 : Nat.Prime 72353 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,7,17,19])
    ⟨p2,p2,p2,p2,p2,p7,p17,p19,True.intro⟩ (by decide +kernel)

theorem p72421 : Nat.Prime 72421 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,5,17,71])
    ⟨p2,p2,p3,p5,p17,p71,True.intro⟩ (by decide +kernel)

theorem p72533 : Nat.Prime 72533 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,18133])
    ⟨p2,p2,p18133,True.intro⟩ (by decide +kernel)

theorem p72689 : Nat.Prime 72689 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,7,11,59])
    ⟨p2,p2,p2,p2,p7,p11,p59,True.intro⟩ (by decide +kernel)

theorem p72733 : Nat.Prime 72733 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,11,19,29])
    ⟨p2,p2,p3,p11,p19,p29,True.intro⟩ (by decide +kernel)

theorem p72823 : Nat.Prime 72823 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,53,229])
    ⟨p2,p3,p53,p229,True.intro⟩ (by decide +kernel)

theorem p72911 : Nat.Prime 72911 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,5,23,317])
    ⟨p2,p5,p23,p317,True.intro⟩ (by decide +kernel)

theorem p72923 : Nat.Prime 72923 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,19,19,101])
    ⟨p2,p19,p19,p101,True.intro⟩ (by decide +kernel)

theorem p72937 : Nat.Prime 72937 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,1013])
    ⟨p2,p2,p2,p3,p3,p1013,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
