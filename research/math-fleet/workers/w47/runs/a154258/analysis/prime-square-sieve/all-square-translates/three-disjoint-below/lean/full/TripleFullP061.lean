import AllSquareTriples
import TripleFullP000
import TripleFullP038
import TripleFullP017
import TripleFullP002
import TripleFullP028
import TripleFullP005
import TripleFullP001
import TripleFullP004
import TripleFullP006
import TripleFullP007
import TripleFullP003
import TripleFullP043
import TripleFullP052
import TripleFullP009
import TripleFullP044
import TripleFullP031
import TripleFullP053
import TripleFullP021
import TripleFullP008
import TripleFullP035
import TripleFullP020
import TripleFullP029
import TripleFullP025
import TripleFullP018
import TripleFullP011
import TripleFullP015

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p476023 : Nat.Prime 476023 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,79337])
    ⟨p2,p3,p79337,True.intro⟩ (by decide +kernel)

theorem p476519 : Nat.Prime 476519 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,101,337])
    ⟨p2,p7,p101,p337,True.intro⟩ (by decide +kernel)

theorem p476611 : Nat.Prime 476611 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,15887])
    ⟨p2,p3,p5,p15887,True.intro⟩ (by decide +kernel)

theorem p476683 : Nat.Prime 476683 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,53,1499])
    ⟨p2,p3,p53,p1499,True.intro⟩ (by decide +kernel)

theorem p476989 : Nat.Prime 476989 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,39749])
    ⟨p2,p2,p3,p39749,True.intro⟩ (by decide +kernel)

theorem p477229 : Nat.Prime 477229 :=
  prime_packet (g:=14) (width:=20) (qs:=[2,2,3,39769])
    ⟨p2,p2,p3,p39769,True.intro⟩ (by decide +kernel)

theorem p477497 : Nat.Prime 477497 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,17,3511])
    ⟨p2,p2,p2,p17,p3511,True.intro⟩ (by decide +kernel)

theorem p478207 : Nat.Prime 478207 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,3,31,857])
    ⟨p2,p3,p3,p31,p857,True.intro⟩ (by decide +kernel)

theorem p479023 : Nat.Prime 479023 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,29,2753])
    ⟨p2,p3,p29,p2753,True.intro⟩ (by decide +kernel)

theorem p479131 : Nat.Prime 479131 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,15971])
    ⟨p2,p3,p5,p15971,True.intro⟩ (by decide +kernel)

theorem p480101 : Nat.Prime 480101 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,5,4801])
    ⟨p2,p2,p5,p5,p4801,True.intro⟩ (by decide +kernel)

theorem p480287 : Nat.Prime 480287 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,23,53,197])
    ⟨p2,p23,p53,p197,True.intro⟩ (by decide +kernel)

theorem p480499 : Nat.Prime 480499 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,53,1511])
    ⟨p2,p3,p53,p1511,True.intro⟩ (by decide +kernel)

theorem p480521 : Nat.Prime 480521 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,5,41,293])
    ⟨p2,p2,p2,p5,p41,p293,True.intro⟩ (by decide +kernel)

theorem p480827 : Nat.Prime 480827 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,43,5591])
    ⟨p2,p43,p5591,True.intro⟩ (by decide +kernel)

theorem p480941 : Nat.Prime 480941 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,5,139,173])
    ⟨p2,p2,p5,p139,p173,True.intro⟩ (by decide +kernel)

theorem p481009 : Nat.Prime 481009 :=
  prime_packet (g:=29) (width:=20) (qs:=[2,2,2,2,3,11,911])
    ⟨p2,p2,p2,p2,p3,p11,p911,True.intro⟩ (by decide +kernel)

theorem p482359 : Nat.Prime 482359 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,17,4729])
    ⟨p2,p3,p17,p4729,True.intro⟩ (by decide +kernel)

theorem p482371 : Nat.Prime 482371 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,7,2297])
    ⟨p2,p3,p5,p7,p2297,True.intro⟩ (by decide +kernel)

theorem p483629 : Nat.Prime 483629 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,120907])
    ⟨p2,p2,p120907,True.intro⟩ (by decide +kernel)

theorem p484411 : Nat.Prime 484411 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,67,241])
    ⟨p2,p3,p5,p67,p241,True.intro⟩ (by decide +kernel)

theorem p485207 : Nat.Prime 485207 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,242603])
    ⟨p2,p242603,True.intro⟩ (by decide +kernel)

theorem p487073 : Nat.Prime 487073 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,31,491])
    ⟨p2,p2,p2,p2,p2,p31,p491,True.intro⟩ (by decide +kernel)

theorem p487691 : Nat.Prime 487691 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,5,7,6967])
    ⟨p2,p5,p7,p6967,True.intro⟩ (by decide +kernel)

theorem p487973 : Nat.Prime 487973 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,121993])
    ⟨p2,p2,p121993,True.intro⟩ (by decide +kernel)

theorem p488759 : Nat.Prime 488759 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,244379])
    ⟨p2,p244379,True.intro⟩ (by decide +kernel)

theorem p489101 : Nat.Prime 489101 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,5,67,73])
    ⟨p2,p2,p5,p5,p67,p73,True.intro⟩ (by decide +kernel)

theorem p489679 : Nat.Prime 489679 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,3,7,89,131])
    ⟨p2,p3,p7,p89,p131,True.intro⟩ (by decide +kernel)

theorem p489941 : Nat.Prime 489941 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,11,17,131])
    ⟨p2,p2,p5,p11,p17,p131,True.intro⟩ (by decide +kernel)

theorem p490267 : Nat.Prime 490267 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,3,7,1297])
    ⟨p2,p3,p3,p3,p7,p1297,True.intro⟩ (by decide +kernel)

theorem p491201 : Nat.Prime 491201 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,5,5,307])
    ⟨p2,p2,p2,p2,p2,p2,p5,p5,p307,True.intro⟩ (by decide +kernel)

theorem p491251 : Nat.Prime 491251 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,5,5,5,131])
    ⟨p2,p3,p5,p5,p5,p5,p131,True.intro⟩ (by decide +kernel)

theorem p491719 : Nat.Prime 491719 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,81953])
    ⟨p2,p3,p81953,True.intro⟩ (by decide +kernel)

theorem p491731 : Nat.Prime 491731 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,37,443])
    ⟨p2,p3,p5,p37,p443,True.intro⟩ (by decide +kernel)

theorem p492103 : Nat.Prime 492103 :=
  prime_packet (g:=23) (width:=20) (qs:=[2,3,3,3,13,701])
    ⟨p2,p3,p3,p3,p13,p701,True.intro⟩ (by decide +kernel)

theorem p492403 : Nat.Prime 492403 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,82067])
    ⟨p2,p3,p82067,True.intro⟩ (by decide +kernel)

theorem p492523 : Nat.Prime 492523 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,23,43,83])
    ⟨p2,p3,p23,p43,p83,True.intro⟩ (by decide +kernel)

theorem p492719 : Nat.Prime 492719 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,67,3677])
    ⟨p2,p67,p3677,True.intro⟩ (by decide +kernel)

theorem p493067 : Nat.Prime 493067 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,41,859])
    ⟨p2,p7,p41,p859,True.intro⟩ (by decide +kernel)

theorem p493123 : Nat.Prime 493123 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,7,59,199])
    ⟨p2,p3,p7,p59,p199,True.intro⟩ (by decide +kernel)

theorem p493279 : Nat.Prime 493279 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,3,19,4327])
    ⟨p2,p3,p19,p4327,True.intro⟩ (by decide +kernel)

theorem p493291 : Nat.Prime 493291 :=
  prime_packet (g:=34) (width:=20) (qs:=[2,3,3,3,3,3,5,7,29])
    ⟨p2,p3,p3,p3,p3,p3,p5,p7,p29,True.intro⟩ (by decide +kernel)

theorem p494591 : Nat.Prime 494591 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,5,49459])
    ⟨p2,p5,p49459,True.intro⟩ (by decide +kernel)

theorem p494737 : Nat.Prime 494737 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,2,3,11,937])
    ⟨p2,p2,p2,p2,p3,p11,p937,True.intro⟩ (by decide +kernel)

theorem p494899 : Nat.Prime 494899 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,82483])
    ⟨p2,p3,p82483,True.intro⟩ (by decide +kernel)

theorem p495043 : Nat.Prime 495043 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,82507])
    ⟨p2,p3,p82507,True.intro⟩ (by decide +kernel)

theorem p495211 : Nat.Prime 495211 :=
  prime_packet (g:=13) (width:=20) (qs:=[2,3,5,17,971])
    ⟨p2,p3,p5,p17,p971,True.intro⟩ (by decide +kernel)

theorem p495563 : Nat.Prime 495563 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,247781])
    ⟨p2,p247781,True.intro⟩ (by decide +kernel)

theorem p495701 : Nat.Prime 495701 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,5,4957])
    ⟨p2,p2,p5,p5,p4957,True.intro⟩ (by decide +kernel)

theorem p496453 : Nat.Prime 496453 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,11,3761])
    ⟨p2,p2,p3,p11,p3761,True.intro⟩ (by decide +kernel)

theorem p496763 : Nat.Prime 496763 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,7,7,37,137])
    ⟨p2,p7,p7,p37,p137,True.intro⟩ (by decide +kernel)

theorem p497141 : Nat.Prime 497141 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,5,7,53,67])
    ⟨p2,p2,p5,p7,p53,p67,True.intro⟩ (by decide +kernel)

theorem p497339 : Nat.Prime 497339 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,43,5783])
    ⟨p2,p43,p5783,True.intro⟩ (by decide +kernel)

theorem p497663 : Nat.Prime 497663 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,22621])
    ⟨p2,p11,p22621,True.intro⟩ (by decide +kernel)

theorem p497689 : Nat.Prime 497689 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,3,89,233])
    ⟨p2,p2,p2,p3,p89,p233,True.intro⟩ (by decide +kernel)

theorem p498181 : Nat.Prime 498181 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,5,19,19,23])
    ⟨p2,p2,p3,p5,p19,p19,p23,True.intro⟩ (by decide +kernel)

theorem p498679 : Nat.Prime 498679 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,3,17,4889])
    ⟨p2,p3,p17,p4889,True.intro⟩ (by decide +kernel)

theorem p499661 : Nat.Prime 499661 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,5,7,43,83])
    ⟨p2,p2,p5,p7,p43,p83,True.intro⟩ (by decide +kernel)

theorem p499717 : Nat.Prime 499717 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,3,3,7,661])
    ⟨p2,p2,p3,p3,p3,p7,p661,True.intro⟩ (by decide +kernel)

theorem p499853 : Nat.Prime 499853 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,19,6577])
    ⟨p2,p2,p19,p6577,True.intro⟩ (by decide +kernel)

theorem p500083 : Nat.Prime 500083 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,11,7577])
    ⟨p2,p3,p11,p7577,True.intro⟩ (by decide +kernel)

theorem p500317 : Nat.Prime 500317 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,173,241])
    ⟨p2,p2,p3,p173,p241,True.intro⟩ (by decide +kernel)

theorem p500881 : Nat.Prime 500881 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,2,2,2,3,5,2087])
    ⟨p2,p2,p2,p2,p3,p5,p2087,True.intro⟩ (by decide +kernel)

theorem p502409 : Nat.Prime 502409 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,62801])
    ⟨p2,p2,p2,p62801,True.intro⟩ (by decide +kernel)

theorem p503017 : Nat.Prime 503017 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,20959])
    ⟨p2,p2,p2,p3,p20959,True.intro⟩ (by decide +kernel)

theorem p504073 : Nat.Prime 504073 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,3,7001])
    ⟨p2,p2,p2,p3,p3,p7001,True.intro⟩ (by decide +kernel)

theorem p504877 : Nat.Prime 504877 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,42073])
    ⟨p2,p2,p3,p42073,True.intro⟩ (by decide +kernel)

theorem p505181 : Nat.Prime 505181 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,5,13,29,67])
    ⟨p2,p2,p5,p13,p29,p67,True.intro⟩ (by decide +kernel)

theorem p505369 : Nat.Prime 505369 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,3,3,7019])
    ⟨p2,p2,p2,p3,p3,p7019,True.intro⟩ (by decide +kernel)

theorem p505501 : Nat.Prime 505501 :=
  prime_packet (g:=6) (width:=20) (qs:=[2,2,3,5,5,5,337])
    ⟨p2,p2,p3,p5,p5,p5,p337,True.intro⟩ (by decide +kernel)

theorem p505669 : Nat.Prime 505669 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,42139])
    ⟨p2,p2,p3,p42139,True.intro⟩ (by decide +kernel)

theorem p505781 : Nat.Prime 505781 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,5,11,11,11,19])
    ⟨p2,p2,p5,p11,p11,p11,p19,True.intro⟩ (by decide +kernel)

theorem p506609 : Nat.Prime 506609 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,31663])
    ⟨p2,p2,p2,p2,p31663,True.intro⟩ (by decide +kernel)

theorem p507317 : Nat.Prime 507317 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,53,2393])
    ⟨p2,p2,p53,p2393,True.intro⟩ (by decide +kernel)

theorem p507599 : Nat.Prime 507599 :=
  prime_packet (g:=7) (width:=20) (qs:=[2,7,13,2789])
    ⟨p2,p7,p13,p2789,True.intro⟩ (by decide +kernel)

theorem p507907 : Nat.Prime 507907 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,7,29,139])
    ⟨p2,p3,p3,p7,p29,p139,True.intro⟩ (by decide +kernel)

theorem p509063 : Nat.Prime 509063 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,359,709])
    ⟨p2,p359,p709,True.intro⟩ (by decide +kernel)

theorem p510217 : Nat.Prime 510217 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,7,3037])
    ⟨p2,p2,p2,p3,p7,p3037,True.intro⟩ (by decide +kernel)

theorem p510931 : Nat.Prime 510931 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,5,7,811])
    ⟨p2,p3,p3,p5,p7,p811,True.intro⟩ (by decide +kernel)

theorem p512251 : Nat.Prime 512251 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,5,5,5,683])
    ⟨p2,p3,p5,p5,p5,p683,True.intro⟩ (by decide +kernel)

theorem p512311 : Nat.Prime 512311 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,5,17077])
    ⟨p2,p3,p5,p17077,True.intro⟩ (by decide +kernel)

theorem p512663 : Nat.Prime 512663 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,29,8839])
    ⟨p2,p29,p8839,True.intro⟩ (by decide +kernel)

theorem p513829 : Nat.Prime 513829 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,3,7,2039])
    ⟨p2,p2,p3,p3,p7,p2039,True.intro⟩ (by decide +kernel)

theorem p514049 : Nat.Prime 514049 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,2,2,2,2,2,2,2,2,2,2,251])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p251,True.intro⟩ (by decide +kernel)

theorem p514343 : Nat.Prime 514343 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,257171])
    ⟨p2,p257171,True.intro⟩ (by decide +kernel)

theorem p514453 : Nat.Prime 514453 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,3,43,997])
    ⟨p2,p2,p3,p43,p997,True.intro⟩ (by decide +kernel)

theorem p516247 : Nat.Prime 516247 :=
  prime_packet (g:=3) (width:=20) (qs:=[2,3,139,619])
    ⟨p2,p3,p139,p619,True.intro⟩ (by decide +kernel)

theorem p516407 : Nat.Prime 516407 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,11,23473])
    ⟨p2,p11,p23473,True.intro⟩ (by decide +kernel)

theorem p517609 : Nat.Prime 517609 :=
  prime_packet (g:=17) (width:=20) (qs:=[2,2,2,3,3,7,13,79])
    ⟨p2,p2,p2,p3,p3,p7,p13,p79,True.intro⟩ (by decide +kernel)

theorem p517613 : Nat.Prime 517613 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,129403])
    ⟨p2,p2,p129403,True.intro⟩ (by decide +kernel)

theorem p518113 : Nat.Prime 518113 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,3,3,7,257])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p257,True.intro⟩ (by decide +kernel)

theorem p518209 : Nat.Prime 518209 :=
  prime_packet (g:=11) (width:=20) (qs:=[2,2,2,2,2,2,3,2699])
    ⟨p2,p2,p2,p2,p2,p2,p3,p2699,True.intro⟩ (by decide +kernel)

theorem p518233 : Nat.Prime 518233 :=
  prime_packet (g:=5) (width:=20) (qs:=[2,2,2,3,11,13,151])
    ⟨p2,p2,p2,p3,p11,p13,p151,True.intro⟩ (by decide +kernel)

theorem p518933 : Nat.Prime 518933 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,2,129733])
    ⟨p2,p2,p129733,True.intro⟩ (by decide +kernel)

theorem p519787 : Nat.Prime 519787 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,3,3,67,431])
    ⟨p2,p3,p3,p67,p431,True.intro⟩ (by decide +kernel)

theorem p519803 : Nat.Prime 519803 :=
  prime_packet (g:=2) (width:=20) (qs:=[2,19,13679])
    ⟨p2,p19,p13679,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
