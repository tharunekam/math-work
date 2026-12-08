import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P007
import Adj3200001X3220000P029
import Adj3200001X3220000P002
import Adj3200001X3220000P003
import Adj3200001X3220000P010
import Adj3200001X3220000P001
import Adj3200001X3220000P013
import Adj3200001X3220000P030
import Adj3200001X3220000P005
import Adj3200001X3220000P004
import Adj3200001X3220000P006
import Adj3200001X3220000P018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p62753 : Nat.Prime 62753 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,37,53])
    ⟨p2,p2,p2,p2,p2,p37,p53,True.intro⟩ (by decide +kernel)

theorem p62773 : Nat.Prime 62773 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,5231])
    ⟨p2,p2,p3,p5231,True.intro⟩ (by decide +kernel)

theorem p62791 : Nat.Prime 62791 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,5,7,13,23])
    ⟨p2,p3,p5,p7,p13,p23,True.intro⟩ (by decide +kernel)

theorem p62861 : Nat.Prime 62861 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,7,449])
    ⟨p2,p2,p5,p7,p449,True.intro⟩ (by decide +kernel)

theorem p62869 : Nat.Prime 62869 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,13,13,31])
    ⟨p2,p2,p3,p13,p13,p31,True.intro⟩ (by decide +kernel)

theorem p62939 : Nat.Prime 62939 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,31469])
    ⟨p2,p31469,True.intro⟩ (by decide +kernel)

theorem p62981 : Nat.Prime 62981 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,47,67])
    ⟨p2,p2,p5,p47,p67,True.intro⟩ (by decide +kernel)

theorem p63073 : Nat.Prime 63073 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,2,2,3,3,3,73])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p73,True.intro⟩ (by decide +kernel)

theorem p63241 : Nat.Prime 63241 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,5,17,31])
    ⟨p2,p2,p2,p3,p5,p17,p31,True.intro⟩ (by decide +kernel)

theorem p63277 : Nat.Prime 63277 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5273])
    ⟨p2,p2,p3,p5273,True.intro⟩ (by decide +kernel)

theorem p63317 : Nat.Prime 63317 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,1439])
    ⟨p2,p2,p11,p1439,True.intro⟩ (by decide +kernel)

theorem p63331 : Nat.Prime 63331 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,2111])
    ⟨p2,p3,p5,p2111,True.intro⟩ (by decide +kernel)

theorem p63353 : Nat.Prime 63353 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,7919])
    ⟨p2,p2,p2,p7919,True.intro⟩ (by decide +kernel)

theorem p63419 : Nat.Prime 63419 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,37,857])
    ⟨p2,p37,p857,True.intro⟩ (by decide +kernel)

theorem p63493 : Nat.Prime 63493 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,11,13,37])
    ⟨p2,p2,p3,p11,p13,p37,True.intro⟩ (by decide +kernel)

theorem p63607 : Nat.Prime 63607 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10601])
    ⟨p2,p3,p10601,True.intro⟩ (by decide +kernel)

theorem p63689 : Nat.Prime 63689 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,19,419])
    ⟨p2,p2,p2,p19,p419,True.intro⟩ (by decide +kernel)

theorem p63719 : Nat.Prime 63719 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,31859])
    ⟨p2,p31859,True.intro⟩ (by decide +kernel)

theorem p63761 : Nat.Prime 63761 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,5,797])
    ⟨p2,p2,p2,p2,p5,p797,True.intro⟩ (by decide +kernel)

theorem p63773 : Nat.Prime 63773 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,107,149])
    ⟨p2,p2,p107,p149,True.intro⟩ (by decide +kernel)

theorem p63809 : Nat.Prime 63809 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,2,2,997])
    ⟨p2,p2,p2,p2,p2,p2,p997,True.intro⟩ (by decide +kernel)

theorem p63853 : Nat.Prime 63853 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,17,313])
    ⟨p2,p2,p3,p17,p313,True.intro⟩ (by decide +kernel)

theorem p63863 : Nat.Prime 63863 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,37,863])
    ⟨p2,p37,p863,True.intro⟩ (by decide +kernel)

theorem p64007 : Nat.Prime 64007 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,32003])
    ⟨p2,p32003,True.intro⟩ (by decide +kernel)

theorem p64013 : Nat.Prime 64013 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,1231])
    ⟨p2,p2,p13,p1231,True.intro⟩ (by decide +kernel)

theorem p64019 : Nat.Prime 64019 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,32009])
    ⟨p2,p32009,True.intro⟩ (by decide +kernel)

theorem p64067 : Nat.Prime 64067 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,103,311])
    ⟨p2,p103,p311,True.intro⟩ (by decide +kernel)

theorem p64081 : Nat.Prime 64081 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,2,3,3,5,89])
    ⟨p2,p2,p2,p2,p3,p3,p5,p89,True.intro⟩ (by decide +kernel)

theorem p64109 : Nat.Prime 64109 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,11,31,47])
    ⟨p2,p2,p11,p31,p47,True.intro⟩ (by decide +kernel)

theorem p64123 : Nat.Prime 64123 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,10687])
    ⟨p2,p3,p10687,True.intro⟩ (by decide +kernel)

theorem p64153 : Nat.Prime 64153 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,3,3,3,3,3,11])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p3,p11,True.intro⟩ (by decide +kernel)

theorem p64187 : Nat.Prime 64187 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,67,479])
    ⟨p2,p67,p479,True.intro⟩ (by decide +kernel)

theorem p64189 : Nat.Prime 64189 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1783])
    ⟨p2,p2,p3,p3,p1783,True.intro⟩ (by decide +kernel)

theorem p64217 : Nat.Prime 64217 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,23,349])
    ⟨p2,p2,p2,p23,p349,True.intro⟩ (by decide +kernel)

theorem p64231 : Nat.Prime 64231 :=
  prime_packet (g:=12) (width:=17) (qs:=[2,3,5,2141])
    ⟨p2,p3,p5,p2141,True.intro⟩ (by decide +kernel)

theorem p64279 : Nat.Prime 64279 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,3,3,3571])
    ⟨p2,p3,p3,p3571,True.intro⟩ (by decide +kernel)

theorem p64283 : Nat.Prime 64283 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,32141])
    ⟨p2,p32141,True.intro⟩ (by decide +kernel)

theorem p64303 : Nat.Prime 64303 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,3,7,1531])
    ⟨p2,p3,p7,p1531,True.intro⟩ (by decide +kernel)

theorem p64319 : Nat.Prime 64319 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,32159])
    ⟨p2,p32159,True.intro⟩ (by decide +kernel)

theorem p64333 : Nat.Prime 64333 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,1787])
    ⟨p2,p2,p3,p3,p1787,True.intro⟩ (by decide +kernel)

theorem p64373 : Nat.Prime 64373 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,11,11,19])
    ⟨p2,p2,p7,p11,p11,p19,True.intro⟩ (by decide +kernel)

theorem p64381 : Nat.Prime 64381 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,29,37])
    ⟨p2,p2,p3,p5,p29,p37,True.intro⟩ (by decide +kernel)

theorem p64399 : Nat.Prime 64399 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10733])
    ⟨p2,p3,p10733,True.intro⟩ (by decide +kernel)

theorem p64403 : Nat.Prime 64403 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,2477])
    ⟨p2,p13,p2477,True.intro⟩ (by decide +kernel)

theorem p64453 : Nat.Prime 64453 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,41,131])
    ⟨p2,p2,p3,p41,p131,True.intro⟩ (by decide +kernel)

theorem p64483 : Nat.Prime 64483 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,11,977])
    ⟨p2,p3,p11,p977,True.intro⟩ (by decide +kernel)

theorem p64489 : Nat.Prime 64489 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,2687])
    ⟨p2,p2,p2,p3,p2687,True.intro⟩ (by decide +kernel)

theorem p64567 : Nat.Prime 64567 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,3,17,211])
    ⟨p2,p3,p3,p17,p211,True.intro⟩ (by decide +kernel)

theorem p64609 : Nat.Prime 64609 :=
  prime_packet (g:=35) (width:=17) (qs:=[2,2,2,2,2,3,673])
    ⟨p2,p2,p2,p2,p2,p3,p673,True.intro⟩ (by decide +kernel)

theorem p64621 : Nat.Prime 64621 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,3,5,359])
    ⟨p2,p2,p3,p3,p5,p359,True.intro⟩ (by decide +kernel)

theorem p64661 : Nat.Prime 64661 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,53,61])
    ⟨p2,p2,p5,p53,p61,True.intro⟩ (by decide +kernel)

theorem p64781 : Nat.Prime 64781 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,5,41,79])
    ⟨p2,p2,p5,p41,p79,True.intro⟩ (by decide +kernel)

theorem p64849 : Nat.Prime 64849 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,2,3,7,193])
    ⟨p2,p2,p2,p2,p3,p7,p193,True.intro⟩ (by decide +kernel)

theorem p64891 : Nat.Prime 64891 :=
  prime_packet (g:=10) (width:=17) (qs:=[2,3,3,5,7,103])
    ⟨p2,p3,p3,p5,p7,p103,True.intro⟩ (by decide +kernel)

theorem p64919 : Nat.Prime 64919 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,7,4637])
    ⟨p2,p7,p4637,True.intro⟩ (by decide +kernel)

theorem p64921 : Nat.Prime 64921 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,5,541])
    ⟨p2,p2,p2,p3,p5,p541,True.intro⟩ (by decide +kernel)

theorem p64937 : Nat.Prime 64937 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,8117])
    ⟨p2,p2,p2,p8117,True.intro⟩ (by decide +kernel)

theorem p65003 : Nat.Prime 65003 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,7,4643])
    ⟨p2,p7,p4643,True.intro⟩ (by decide +kernel)

theorem p65011 : Nat.Prime 65011 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,11,197])
    ⟨p2,p3,p5,p11,p197,True.intro⟩ (by decide +kernel)

theorem p65053 : Nat.Prime 65053 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,3,3,13,139])
    ⟨p2,p2,p3,p3,p13,p139,True.intro⟩ (by decide +kernel)

theorem p65111 : Nat.Prime 65111 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,17,383])
    ⟨p2,p5,p17,p383,True.intro⟩ (by decide +kernel)

theorem p65119 : Nat.Prime 65119 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10853])
    ⟨p2,p3,p10853,True.intro⟩ (by decide +kernel)

theorem p65183 : Nat.Prime 65183 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,13,23,109])
    ⟨p2,p13,p23,p109,True.intro⟩ (by decide +kernel)

theorem p65239 : Nat.Prime 65239 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,83,131])
    ⟨p2,p3,p83,p131,True.intro⟩ (by decide +kernel)

theorem p65269 : Nat.Prime 65269 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,7,7,37])
    ⟨p2,p2,p3,p3,p7,p7,p37,True.intro⟩ (by decide +kernel)

theorem p65327 : Nat.Prime 65327 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,89,367])
    ⟨p2,p89,p367,True.intro⟩ (by decide +kernel)

theorem p65353 : Nat.Prime 65353 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,7,389])
    ⟨p2,p2,p2,p3,p7,p389,True.intro⟩ (by decide +kernel)

theorem p65357 : Nat.Prime 65357 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,16339])
    ⟨p2,p2,p16339,True.intro⟩ (by decide +kernel)

theorem p65371 : Nat.Prime 65371 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,5,2179])
    ⟨p2,p3,p5,p2179,True.intro⟩ (by decide +kernel)

theorem p65381 : Nat.Prime 65381 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,5,7,467])
    ⟨p2,p2,p5,p7,p467,True.intro⟩ (by decide +kernel)

theorem p65393 : Nat.Prime 65393 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,61,67])
    ⟨p2,p2,p2,p2,p61,p67,True.intro⟩ (by decide +kernel)

theorem p65419 : Nat.Prime 65419 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10903])
    ⟨p2,p3,p10903,True.intro⟩ (by decide +kernel)

theorem p65437 : Nat.Prime 65437 :=
  prime_packet (g:=6) (width:=17) (qs:=[2,2,3,7,19,41])
    ⟨p2,p2,p3,p7,p19,p41,True.intro⟩ (by decide +kernel)

theorem p65537 : Nat.Prime 65537 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,True.intro⟩ (by decide +kernel)

theorem p65557 : Nat.Prime 65557 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,3,3,3,607])
    ⟨p2,p2,p3,p3,p3,p607,True.intro⟩ (by decide +kernel)

theorem p65563 : Nat.Prime 65563 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,7,223])
    ⟨p2,p3,p7,p7,p223,True.intro⟩ (by decide +kernel)

theorem p65587 : Nat.Prime 65587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,17,643])
    ⟨p2,p3,p17,p643,True.intro⟩ (by decide +kernel)

theorem p65617 : Nat.Prime 65617 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,3,1367])
    ⟨p2,p2,p2,p2,p3,p1367,True.intro⟩ (by decide +kernel)

theorem p65633 : Nat.Prime 65633 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,7,293])
    ⟨p2,p2,p2,p2,p2,p7,p293,True.intro⟩ (by decide +kernel)

theorem p65647 : Nat.Prime 65647 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,7,521])
    ⟨p2,p3,p3,p7,p521,True.intro⟩ (by decide +kernel)

theorem p65651 : Nat.Prime 65651 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,13,101])
    ⟨p2,p5,p5,p13,p101,True.intro⟩ (by decide +kernel)

theorem p65699 : Nat.Prime 65699 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,107,307])
    ⟨p2,p107,p307,True.intro⟩ (by decide +kernel)

theorem p65729 : Nat.Prime 65729 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,13,79])
    ⟨p2,p2,p2,p2,p2,p2,p13,p79,True.intro⟩ (by decide +kernel)

theorem p65809 : Nat.Prime 65809 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,2,3,3,457])
    ⟨p2,p2,p2,p2,p3,p3,p457,True.intro⟩ (by decide +kernel)

theorem p65831 : Nat.Prime 65831 :=
  prime_packet (g:=31) (width:=18) (qs:=[2,5,29,227])
    ⟨p2,p5,p29,p227,True.intro⟩ (by decide +kernel)

theorem p65881 : Nat.Prime 65881 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,3,3,5,61])
    ⟨p2,p2,p2,p3,p3,p3,p5,p61,True.intro⟩ (by decide +kernel)

theorem p66041 : Nat.Prime 66041 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,13,127])
    ⟨p2,p2,p2,p5,p13,p127,True.intro⟩ (by decide +kernel)

theorem p66067 : Nat.Prime 66067 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,11,11,13])
    ⟨p2,p3,p7,p11,p11,p13,True.intro⟩ (by decide +kernel)

theorem p66083 : Nat.Prime 66083 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,19,37,47])
    ⟨p2,p19,p37,p47,True.intro⟩ (by decide +kernel)

theorem p66137 : Nat.Prime 66137 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,1181])
    ⟨p2,p2,p2,p7,p1181,True.intro⟩ (by decide +kernel)

theorem p66337 : Nat.Prime 66337 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,2,3,691])
    ⟨p2,p2,p2,p2,p2,p3,p691,True.intro⟩ (by decide +kernel)

theorem p66373 : Nat.Prime 66373 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5531])
    ⟨p2,p2,p3,p5531,True.intro⟩ (by decide +kernel)

theorem p66377 : Nat.Prime 66377 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,8297])
    ⟨p2,p2,p2,p8297,True.intro⟩ (by decide +kernel)

theorem p66587 : Nat.Prime 66587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,13,197])
    ⟨p2,p13,p13,p197,True.intro⟩ (by decide +kernel)

theorem p66593 : Nat.Prime 66593 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2081])
    ⟨p2,p2,p2,p2,p2,p2081,True.intro⟩ (by decide +kernel)

theorem p66643 : Nat.Prime 66643 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,29,383])
    ⟨p2,p3,p29,p383,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000
