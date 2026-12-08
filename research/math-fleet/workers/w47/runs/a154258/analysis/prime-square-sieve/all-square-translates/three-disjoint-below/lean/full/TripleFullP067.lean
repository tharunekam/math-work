import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP026
import TripleFullP003
import TripleFullP059
import TripleFullP004
import TripleFullP012
import TripleFullP045
import TripleFullP025
import TripleFullP036
import TripleFullP019
import TripleFullP006
import TripleFullP002
import TripleFullP005
import TripleFullP050
import TripleFullP021
import TripleFullP007
import TripleFullP039
import TripleFullP042
import TripleFullP014
import TripleFullP032
import TripleFullP027
import TripleFullP023
import TripleFullP016
import TripleFullP018
import TripleFullP022
import TripleFullP009
import TripleFullP013
import TripleFullP031
import TripleFullP028

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p802073 : Nat.Prime 802073 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,107,937])
    ⟨p2,p2,p2,p107,p937,True.intro⟩ (by decide +kernel)

theorem p802969 : Nat.Prime 802969 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,33457])
    ⟨p2,p2,p2,p3,p33457,True.intro⟩ (by decide +kernel)

theorem p803227 : Nat.Prime 803227 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,59,2269])
    ⟨p2,p3,p59,p2269,True.intro⟩ (by decide +kernel)

theorem p803441 : Nat.Prime 803441 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,5,11,11,83])
    ⟨p2,p2,p2,p2,p5,p11,p11,p83,True.intro⟩ (by decide +kernel)

theorem p804107 : Nat.Prime 804107 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,402053])
    ⟨p2,p402053,True.intro⟩ (by decide +kernel)

theorem p804497 : Nat.Prime 804497 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,7,11,653])
    ⟨p2,p2,p2,p2,p7,p11,p653,True.intro⟩ (by decide +kernel)

theorem p805331 : Nat.Prime 805331 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,29,2777])
    ⟨p2,p5,p29,p2777,True.intro⟩ (by decide +kernel)

theorem p805499 : Nat.Prime 805499 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,487,827])
    ⟨p2,p487,p827,True.intro⟩ (by decide +kernel)

theorem p807241 : Nat.Prime 807241 :=
  prime_packet (g:=26) (width:=21) (qs:=[2,2,2,3,5,7,31,31])
    ⟨p2,p2,p2,p3,p5,p7,p31,p31,True.intro⟩ (by decide +kernel)

theorem p807817 : Nat.Prime 807817 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,97,347])
    ⟨p2,p2,p2,p3,p97,p347,True.intro⟩ (by decide +kernel)

theorem p810389 : Nat.Prime 810389 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,19,10663])
    ⟨p2,p2,p19,p10663,True.intro⟩ (by decide +kernel)

theorem p810419 : Nat.Prime 810419 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,107,541])
    ⟨p2,p7,p107,p541,True.intro⟩ (by decide +kernel)

theorem p811039 : Nat.Prime 811039 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,135173])
    ⟨p2,p3,p135173,True.intro⟩ (by decide +kernel)

theorem p814477 : Nat.Prime 814477 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,13,23,227])
    ⟨p2,p2,p3,p13,p23,p227,True.intro⟩ (by decide +kernel)

theorem p814763 : Nat.Prime 814763 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,13,31337])
    ⟨p2,p13,p31337,True.intro⟩ (by decide +kernel)

theorem p815197 : Nat.Prime 815197 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,67933])
    ⟨p2,p2,p3,p67933,True.intro⟩ (by decide +kernel)

theorem p815341 : Nat.Prime 815341 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,5,107,127])
    ⟨p2,p2,p3,p5,p107,p127,True.intro⟩ (by decide +kernel)

theorem p816019 : Nat.Prime 816019 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,7,19429])
    ⟨p2,p3,p7,p19429,True.intro⟩ (by decide +kernel)

theorem p816113 : Nat.Prime 816113 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,11,4637])
    ⟨p2,p2,p2,p2,p11,p4637,True.intro⟩ (by decide +kernel)

theorem p816587 : Nat.Prime 816587 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,281,1453])
    ⟨p2,p281,p1453,True.intro⟩ (by decide +kernel)

theorem p816841 : Nat.Prime 816841 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,2,2,3,3,5,2269])
    ⟨p2,p2,p2,p3,p3,p5,p2269,True.intro⟩ (by decide +kernel)

theorem p817679 : Nat.Prime 817679 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,389,1051])
    ⟨p2,p389,p1051,True.intro⟩ (by decide +kernel)

theorem p819617 : Nat.Prime 819617 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,7,3659])
    ⟨p2,p2,p2,p2,p2,p7,p3659,True.intro⟩ (by decide +kernel)

theorem p820133 : Nat.Prime 820133 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,205033])
    ⟨p2,p2,p205033,True.intro⟩ (by decide +kernel)

theorem p821153 : Nat.Prime 821153 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,67,383])
    ⟨p2,p2,p2,p2,p2,p67,p383,True.intro⟩ (by decide +kernel)

theorem p821263 : Nat.Prime 821263 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,13,10529])
    ⟨p2,p3,p13,p10529,True.intro⟩ (by decide +kernel)

theorem p822407 : Nat.Prime 822407 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,13,47,673])
    ⟨p2,p13,p47,p673,True.intro⟩ (by decide +kernel)

theorem p822571 : Nat.Prime 822571 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,5,7,3917])
    ⟨p2,p3,p5,p7,p3917,True.intro⟩ (by decide +kernel)

theorem p822881 : Nat.Prime 822881 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,5,37,139])
    ⟨p2,p2,p2,p2,p2,p5,p37,p139,True.intro⟩ (by decide +kernel)

theorem p823483 : Nat.Prime 823483 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,11,4159])
    ⟨p2,p3,p3,p11,p4159,True.intro⟩ (by decide +kernel)

theorem p823829 : Nat.Prime 823829 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,205957])
    ⟨p2,p2,p205957,True.intro⟩ (by decide +kernel)

theorem p823913 : Nat.Prime 823913 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,181,569])
    ⟨p2,p2,p2,p181,p569,True.intro⟩ (by decide +kernel)

theorem p826201 : Nat.Prime 826201 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,3,3,3,3,5,5,17])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p5,p5,p17,True.intro⟩ (by decide +kernel)

theorem p826339 : Nat.Prime 826339 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,137723])
    ⟨p2,p3,p137723,True.intro⟩ (by decide +kernel)

theorem p826963 : Nat.Prime 826963 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,137827])
    ⟨p2,p3,p137827,True.intro⟩ (by decide +kernel)

theorem p827147 : Nat.Prime 827147 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,19,21767])
    ⟨p2,p19,p21767,True.intro⟩ (by decide +kernel)

theorem p828833 : Nat.Prime 828833 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,59,439])
    ⟨p2,p2,p2,p2,p2,p59,p439,True.intro⟩ (by decide +kernel)

theorem p830383 : Nat.Prime 830383 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,7,17,1163])
    ⟨p2,p3,p7,p17,p1163,True.intro⟩ (by decide +kernel)

theorem p831751 : Nat.Prime 831751 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,5,5,1109])
    ⟨p2,p3,p5,p5,p5,p1109,True.intro⟩ (by decide +kernel)

theorem p832883 : Nat.Prime 832883 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,416441])
    ⟨p2,p416441,True.intro⟩ (by decide +kernel)

theorem p833117 : Nat.Prime 833117 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,208279])
    ⟨p2,p2,p208279,True.intro⟩ (by decide +kernel)

theorem p834913 : Nat.Prime 834913 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,2,2,3,3,13,223])
    ⟨p2,p2,p2,p2,p2,p3,p3,p13,p223,True.intro⟩ (by decide +kernel)

theorem p835453 : Nat.Prime 835453 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,3,23,1009])
    ⟨p2,p2,p3,p3,p23,p1009,True.intro⟩ (by decide +kernel)

theorem p836153 : Nat.Prime 836153 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,19,5501])
    ⟨p2,p2,p2,p19,p5501,True.intro⟩ (by decide +kernel)

theorem p836497 : Nat.Prime 836497 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,2,3,3,37,157])
    ⟨p2,p2,p2,p2,p3,p3,p37,p157,True.intro⟩ (by decide +kernel)

theorem p837377 : Nat.Prime 837377 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,2,3271])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3271,True.intro⟩ (by decide +kernel)

theorem p837509 : Nat.Prime 837509 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,7,4273])
    ⟨p2,p2,p7,p7,p4273,True.intro⟩ (by decide +kernel)

theorem p837611 : Nat.Prime 837611 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,83761])
    ⟨p2,p5,p83761,True.intro⟩ (by decide +kernel)

theorem p838909 : Nat.Prime 838909 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,3,3,7,3329])
    ⟨p2,p2,p3,p3,p7,p3329,True.intro⟩ (by decide +kernel)

theorem p840299 : Nat.Prime 840299 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,420149])
    ⟨p2,p420149,True.intro⟩ (by decide +kernel)

theorem p841549 : Nat.Prime 841549 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,19,3691])
    ⟨p2,p2,p3,p19,p3691,True.intro⟩ (by decide +kernel)

theorem p842351 : Nat.Prime 842351 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,5,17,991])
    ⟨p2,p5,p5,p17,p991,True.intro⟩ (by decide +kernel)

theorem p842729 : Nat.Prime 842729 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,105341])
    ⟨p2,p2,p2,p105341,True.intro⟩ (by decide +kernel)

theorem p843113 : Nat.Prime 843113 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,105389])
    ⟨p2,p2,p2,p105389,True.intro⟩ (by decide +kernel)

theorem p843613 : Nat.Prime 843613 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,3,7,11,11,83])
    ⟨p2,p2,p3,p7,p11,p11,p83,True.intro⟩ (by decide +kernel)

theorem p844771 : Nat.Prime 844771 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,5,29,971])
    ⟨p2,p3,p5,p29,p971,True.intro⟩ (by decide +kernel)

theorem p845111 : Nat.Prime 845111 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,7,12073])
    ⟨p2,p5,p7,p12073,True.intro⟩ (by decide +kernel)

theorem p845777 : Nat.Prime 845777 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,52861])
    ⟨p2,p2,p2,p2,p52861,True.intro⟩ (by decide +kernel)

theorem p848017 : Nat.Prime 848017 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,3,3,3,13,151])
    ⟨p2,p2,p2,p2,p3,p3,p3,p13,p151,True.intro⟩ (by decide +kernel)

theorem p848051 : Nat.Prime 848051 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,5,5,7,2423])
    ⟨p2,p5,p5,p7,p2423,True.intro⟩ (by decide +kernel)

theorem p848473 : Nat.Prime 848473 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,35353])
    ⟨p2,p2,p2,p3,p35353,True.intro⟩ (by decide +kernel)

theorem p849061 : Nat.Prime 849061 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,3,3,5,53,89])
    ⟨p2,p2,p3,p3,p5,p53,p89,True.intro⟩ (by decide +kernel)

theorem p849833 : Nat.Prime 849833 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,19,5591])
    ⟨p2,p2,p2,p19,p5591,True.intro⟩ (by decide +kernel)

theorem p850261 : Nat.Prime 850261 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,3,5,37,383])
    ⟨p2,p2,p3,p5,p37,p383,True.intro⟩ (by decide +kernel)

theorem p850337 : Nat.Prime 850337 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,26573])
    ⟨p2,p2,p2,p2,p2,p26573,True.intro⟩ (by decide +kernel)

theorem p852143 : Nat.Prime 852143 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,17,71,353])
    ⟨p2,p17,p71,p353,True.intro⟩ (by decide +kernel)

theorem p853733 : Nat.Prime 853733 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,11,19403])
    ⟨p2,p2,p11,p19403,True.intro⟩ (by decide +kernel)

theorem p853739 : Nat.Prime 853739 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,37,83,139])
    ⟨p2,p37,p83,p139,True.intro⟩ (by decide +kernel)

theorem p854353 : Nat.Prime 854353 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,3,3,17,349])
    ⟨p2,p2,p2,p2,p3,p3,p17,p349,True.intro⟩ (by decide +kernel)

theorem p854729 : Nat.Prime 854729 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,7,15263])
    ⟨p2,p2,p2,p7,p15263,True.intro⟩ (by decide +kernel)

theorem p855307 : Nat.Prime 855307 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,3,47,337])
    ⟨p2,p3,p3,p3,p47,p337,True.intro⟩ (by decide +kernel)

theorem p856147 : Nat.Prime 856147 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,293,487])
    ⟨p2,p3,p293,p487,True.intro⟩ (by decide +kernel)

theorem p858217 : Nat.Prime 858217 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,35759])
    ⟨p2,p2,p2,p3,p35759,True.intro⟩ (by decide +kernel)

theorem p858769 : Nat.Prime 858769 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,2,3,17891])
    ⟨p2,p2,p2,p2,p3,p17891,True.intro⟩ (by decide +kernel)

theorem p859933 : Nat.Prime 859933 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,3,3,23887])
    ⟨p2,p2,p3,p3,p23887,True.intro⟩ (by decide +kernel)

theorem p861881 : Nat.Prime 861881 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,29,743])
    ⟨p2,p2,p2,p5,p29,p743,True.intro⟩ (by decide +kernel)

theorem p862493 : Nat.Prime 862493 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,257,839])
    ⟨p2,p2,p257,p839,True.intro⟩ (by decide +kernel)

theorem p862997 : Nat.Prime 862997 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,79,2731])
    ⟨p2,p2,p79,p2731,True.intro⟩ (by decide +kernel)

theorem p863497 : Nat.Prime 863497 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,3,3,67,179])
    ⟨p2,p2,p2,p3,p3,p67,p179,True.intro⟩ (by decide +kernel)

theorem p863711 : Nat.Prime 863711 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,86371])
    ⟨p2,p5,p86371,True.intro⟩ (by decide +kernel)

theorem p863897 : Nat.Prime 863897 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,11,9817])
    ⟨p2,p2,p2,p11,p9817,True.intro⟩ (by decide +kernel)

theorem p864551 : Nat.Prime 864551 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,5,17291])
    ⟨p2,p5,p5,p17291,True.intro⟩ (by decide +kernel)

theorem p865217 : Nat.Prime 865217 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,11,1229])
    ⟨p2,p2,p2,p2,p2,p2,p11,p1229,True.intro⟩ (by decide +kernel)

theorem p865751 : Nat.Prime 865751 :=
  prime_packet (g:=19) (width:=21) (qs:=[2,5,5,5,3463])
    ⟨p2,p5,p5,p5,p3463,True.intro⟩ (by decide +kernel)

theorem p866743 : Nat.Prime 866743 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,19,7603])
    ⟨p2,p3,p19,p7603,True.intro⟩ (by decide +kernel)

theorem p866969 : Nat.Prime 866969 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,307,353])
    ⟨p2,p2,p2,p307,p353,True.intro⟩ (by decide +kernel)

theorem p868121 : Nat.Prime 868121 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,2,2,5,11,1973])
    ⟨p2,p2,p2,p5,p11,p1973,True.intro⟩ (by decide +kernel)

theorem p868123 : Nat.Prime 868123 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,17,2837])
    ⟨p2,p3,p3,p17,p2837,True.intro⟩ (by decide +kernel)

theorem p868867 : Nat.Prime 868867 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,179,809])
    ⟨p2,p3,p179,p809,True.intro⟩ (by decide +kernel)

theorem p869983 : Nat.Prime 869983 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,61,2377])
    ⟨p2,p3,p61,p2377,True.intro⟩ (by decide +kernel)

theorem p870173 : Nat.Prime 870173 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,83,2621])
    ⟨p2,p2,p83,p2621,True.intro⟩ (by decide +kernel)

theorem p870403 : Nat.Prime 870403 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,13,11159])
    ⟨p2,p3,p13,p11159,True.intro⟩ (by decide +kernel)

theorem p871147 : Nat.Prime 871147 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,48397])
    ⟨p2,p3,p3,p48397,True.intro⟩ (by decide +kernel)

theorem p871883 : Nat.Prime 871883 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,39631])
    ⟨p2,p11,p39631,True.intro⟩ (by decide +kernel)

theorem p871963 : Nat.Prime 871963 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,7,13,1597])
    ⟨p2,p3,p7,p13,p1597,True.intro⟩ (by decide +kernel)

theorem p873121 : Nat.Prime 873121 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,2,2,3,5,17,107])
    ⟨p2,p2,p2,p2,p2,p3,p5,p17,p107,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
