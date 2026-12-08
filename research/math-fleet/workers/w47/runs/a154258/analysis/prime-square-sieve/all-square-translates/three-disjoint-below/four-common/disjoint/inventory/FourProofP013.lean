import FourSetWitness
import FourProofP000
import FourProofP007
import FourProofP004
import FourProofP005
import FourProofP002
import FourProofP011
import FourProofP010
import FourProofP006
import FourProofP009
import FourProofP003
import FourProofP001
import FourProofP012
import FourProofP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p560503 : Nat.Prime 560503 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,3,31139])
    ⟨p2,p3,p3,p31139,True.intro⟩ (by decide +kernel)

theorem p563999 : Nat.Prime 563999 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,73,3863])
    ⟨p2,p73,p3863,True.intro⟩ (by decide +kernel)

theorem p564463 : Nat.Prime 564463 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,3,3,10453])
    ⟨p2,p3,p3,p3,p10453,True.intro⟩ (by decide +kernel)

theorem p573047 : Nat.Prime 573047 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,181,1583])
    ⟨p2,p181,p1583,True.intro⟩ (by decide +kernel)

theorem p574949 : Nat.Prime 574949 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,11,73,179])
    ⟨p2,p2,p11,p73,p179,True.intro⟩ (by decide +kernel)

theorem p579119 : Nat.Prime 579119 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,289559])
    ⟨p2,p289559,True.intro⟩ (by decide +kernel)

theorem p587669 : Nat.Prime 587669 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,146917])
    ⟨p2,p2,p146917,True.intro⟩ (by decide +kernel)

theorem p589297 : Nat.Prime 589297 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,2,2,3,12277])
    ⟨p2,p2,p2,p2,p3,p12277,True.intro⟩ (by decide +kernel)

theorem p591233 : Nat.Prime 591233 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,2,2,31,149])
    ⟨p2,p2,p2,p2,p2,p2,p2,p31,p149,True.intro⟩ (by decide +kernel)

theorem p591287 : Nat.Prime 591287 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,239,1237])
    ⟨p2,p239,p1237,True.intro⟩ (by decide +kernel)

theorem p593573 : Nat.Prime 593573 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,17,29,43])
    ⟨p2,p2,p7,p17,p29,p43,True.intro⟩ (by decide +kernel)

theorem p595139 : Nat.Prime 595139 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,29,31,331])
    ⟨p2,p29,p31,p331,True.intro⟩ (by decide +kernel)

theorem p597523 : Nat.Prime 597523 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,3,53,1879])
    ⟨p2,p3,p53,p1879,True.intro⟩ (by decide +kernel)

theorem p604313 : Nat.Prime 604313 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,75539])
    ⟨p2,p2,p2,p75539,True.intro⟩ (by decide +kernel)

theorem p613421 : Nat.Prime 613421 :=
  prime_packet (g:=10) (width:=21) (qs:=[2,2,5,30671])
    ⟨p2,p2,p5,p30671,True.intro⟩ (by decide +kernel)

theorem p619363 : Nat.Prime 619363 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,19,1811])
    ⟨p2,p3,p3,p19,p1811,True.intro⟩ (by decide +kernel)

theorem p621241 : Nat.Prime 621241 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,2,2,3,5,31,167])
    ⟨p2,p2,p2,p3,p5,p31,p167,True.intro⟩ (by decide +kernel)

theorem p627353 : Nat.Prime 627353 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,11,7129])
    ⟨p2,p2,p2,p11,p7129,True.intro⟩ (by decide +kernel)

theorem p635207 : Nat.Prime 635207 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,11,13,2221])
    ⟨p2,p11,p13,p2221,True.intro⟩ (by decide +kernel)

theorem p636631 : Nat.Prime 636631 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,5,21221])
    ⟨p2,p3,p5,p21221,True.intro⟩ (by decide +kernel)

theorem p637601 : Nat.Prime 637601 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,2,5,5,797])
    ⟨p2,p2,p2,p2,p2,p5,p5,p797,True.intro⟩ (by decide +kernel)

theorem p642407 : Nat.Prime 642407 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,321203])
    ⟨p2,p321203,True.intro⟩ (by decide +kernel)

theorem p644353 : Nat.Prime 644353 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,2,2,3,839])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p839,True.intro⟩ (by decide +kernel)

theorem p644837 : Nat.Prime 644837 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,37,4357])
    ⟨p2,p2,p37,p4357,True.intro⟩ (by decide +kernel)

theorem p645763 : Nat.Prime 645763 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,13,17,487])
    ⟨p2,p3,p13,p17,p487,True.intro⟩ (by decide +kernel)

theorem p649529 : Nat.Prime 649529 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,11,11,11,61])
    ⟨p2,p2,p2,p11,p11,p11,p61,True.intro⟩ (by decide +kernel)

theorem p650107 : Nat.Prime 650107 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,3,4013])
    ⟨p2,p3,p3,p3,p3,p4013,True.intro⟩ (by decide +kernel)

theorem p654427 : Nat.Prime 654427 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,12119])
    ⟨p2,p3,p3,p3,p12119,True.intro⟩ (by decide +kernel)

theorem p655289 : Nat.Prime 655289 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,101,811])
    ⟨p2,p2,p2,p101,p811,True.intro⟩ (by decide +kernel)

theorem p657719 : Nat.Prime 657719 :=
  prime_packet (g:=17) (width:=21) (qs:=[2,47,6997])
    ⟨p2,p47,p6997,True.intro⟩ (by decide +kernel)

theorem p663161 : Nat.Prime 663161 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,59,281])
    ⟨p2,p2,p2,p5,p59,p281,True.intro⟩ (by decide +kernel)

theorem p665131 : Nat.Prime 665131 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,3,5,22171])
    ⟨p2,p3,p5,p22171,True.intro⟩ (by decide +kernel)

theorem p674017 : Nat.Prime 674017 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,3,7,17,59])
    ⟨p2,p2,p2,p2,p2,p3,p7,p17,p59,True.intro⟩ (by decide +kernel)

theorem p677323 : Nat.Prime 677323 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,3,3,37,113])
    ⟨p2,p3,p3,p3,p3,p37,p113,True.intro⟩ (by decide +kernel)

theorem p678047 : Nat.Prime 678047 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,339023])
    ⟨p2,p339023,True.intro⟩ (by decide +kernel)

theorem p680299 : Nat.Prime 680299 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,113383])
    ⟨p2,p3,p113383,True.intro⟩ (by decide +kernel)

theorem p683923 : Nat.Prime 683923 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,31,3677])
    ⟨p2,p3,p31,p3677,True.intro⟩ (by decide +kernel)

theorem p685031 : Nat.Prime 685031 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,5,61,1123])
    ⟨p2,p5,p61,p1123,True.intro⟩ (by decide +kernel)

theorem p685271 : Nat.Prime 685271 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,17,29,139])
    ⟨p2,p5,p17,p29,p139,True.intro⟩ (by decide +kernel)

theorem p685637 : Nat.Prime 685637 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,7,47,521])
    ⟨p2,p2,p7,p47,p521,True.intro⟩ (by decide +kernel)

theorem p687233 : Nat.Prime 687233 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,2,2,2,2,2,2,7,13,59])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p13,p59,True.intro⟩ (by decide +kernel)

theorem p688969 : Nat.Prime 688969 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,2,2,3,3,7,1367])
    ⟨p2,p2,p2,p3,p3,p7,p1367,True.intro⟩ (by decide +kernel)

theorem p700319 : Nat.Prime 700319 :=
  prime_packet (g:=7) (width:=21) (qs:=[2,350159])
    ⟨p2,p350159,True.intro⟩ (by decide +kernel)

theorem p703907 : Nat.Prime 703907 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,137,367])
    ⟨p2,p7,p137,p367,True.intro⟩ (by decide +kernel)

theorem p712601 : Nat.Prime 712601 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,5,5,7,509])
    ⟨p2,p2,p2,p5,p5,p7,p509,True.intro⟩ (by decide +kernel)

theorem p727577 : Nat.Prime 727577 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,90947])
    ⟨p2,p2,p2,p90947,True.intro⟩ (by decide +kernel)

theorem p734291 : Nat.Prime 734291 :=
  prime_packet (g:=6) (width:=21) (qs:=[2,5,97,757])
    ⟨p2,p5,p97,p757,True.intro⟩ (by decide +kernel)

theorem p734443 : Nat.Prime 734443 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,3,109,1123])
    ⟨p2,p3,p109,p1123,True.intro⟩ (by decide +kernel)

theorem p737873 : Nat.Prime 737873 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,2,107,431])
    ⟨p2,p2,p2,p2,p107,p431,True.intro⟩ (by decide +kernel)

theorem p744767 : Nat.Prime 744767 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,11,97,349])
    ⟨p2,p11,p97,p349,True.intro⟩ (by decide +kernel)

theorem p745067 : Nat.Prime 745067 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,7,19,2801])
    ⟨p2,p7,p19,p2801,True.intro⟩ (by decide +kernel)

theorem p747863 : Nat.Prime 747863 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,179,2089])
    ⟨p2,p179,p2089,True.intro⟩ (by decide +kernel)

theorem p755213 : Nat.Prime 755213 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,19,19,523])
    ⟨p2,p2,p19,p19,p523,True.intro⟩ (by decide +kernel)

theorem p756773 : Nat.Prime 756773 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,17,31,359])
    ⟨p2,p2,p17,p31,p359,True.intro⟩ (by decide +kernel)

theorem p758363 : Nat.Prime 758363 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,11,34471])
    ⟨p2,p11,p34471,True.intro⟩ (by decide +kernel)

theorem p767111 : Nat.Prime 767111 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,5,41,1871])
    ⟨p2,p5,p41,p1871,True.intro⟩ (by decide +kernel)

theorem p769123 : Nat.Prime 769123 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,3,3,3,14243])
    ⟨p2,p3,p3,p3,p14243,True.intro⟩ (by decide +kernel)

theorem p772567 : Nat.Prime 772567 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,128761])
    ⟨p2,p3,p128761,True.intro⟩ (by decide +kernel)

theorem p773987 : Nat.Prime 773987 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,386993])
    ⟨p2,p386993,True.intro⟩ (by decide +kernel)

theorem p776159 : Nat.Prime 776159 :=
  prime_packet (g:=13) (width:=21) (qs:=[2,23,47,359])
    ⟨p2,p23,p47,p359,True.intro⟩ (by decide +kernel)

theorem p779657 : Nat.Prime 779657 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,41,2377])
    ⟨p2,p2,p2,p41,p2377,True.intro⟩ (by decide +kernel)

theorem p784723 : Nat.Prime 784723 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,130787])
    ⟨p2,p3,p130787,True.intro⟩ (by decide +kernel)

theorem p786763 : Nat.Prime 786763 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,3,109,401])
    ⟨p2,p3,p3,p109,p401,True.intro⟩ (by decide +kernel)

theorem p797021 : Nat.Prime 797021 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,7,5693])
    ⟨p2,p2,p5,p7,p5693,True.intro⟩ (by decide +kernel)

theorem p800707 : Nat.Prime 800707 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,3,133451])
    ⟨p2,p3,p133451,True.intro⟩ (by decide +kernel)

theorem p800741 : Nat.Prime 800741 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,5,40037])
    ⟨p2,p2,p5,p40037,True.intro⟩ (by decide +kernel)

theorem p805271 : Nat.Prime 805271 :=
  prime_packet (g:=11) (width:=21) (qs:=[2,5,80527])
    ⟨p2,p5,p80527,True.intro⟩ (by decide +kernel)

theorem p806297 : Nat.Prime 806297 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,100787])
    ⟨p2,p2,p2,p100787,True.intro⟩ (by decide +kernel)

theorem p808867 : Nat.Prime 808867 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,3,3,3,4993])
    ⟨p2,p3,p3,p3,p3,p4993,True.intro⟩ (by decide +kernel)

theorem p812381 : Nat.Prime 812381 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,2,5,151,269])
    ⟨p2,p2,p5,p151,p269,True.intro⟩ (by decide +kernel)

theorem p813647 : Nat.Prime 813647 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,43,9461])
    ⟨p2,p43,p9461,True.intro⟩ (by decide +kernel)

theorem p816227 : Nat.Prime 816227 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,43,9491])
    ⟨p2,p43,p9491,True.intro⟩ (by decide +kernel)

theorem p817913 : Nat.Prime 817913 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,19,5381])
    ⟨p2,p2,p2,p19,p5381,True.intro⟩ (by decide +kernel)

theorem p822587 : Nat.Prime 822587 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,19,21647])
    ⟨p2,p19,p21647,True.intro⟩ (by decide +kernel)

theorem p829867 : Nat.Prime 829867 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,3,138311])
    ⟨p2,p3,p138311,True.intro⟩ (by decide +kernel)

theorem p831539 : Nat.Prime 831539 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,17,37,661])
    ⟨p2,p17,p37,p661,True.intro⟩ (by decide +kernel)

theorem p841103 : Nat.Prime 841103 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,420551])
    ⟨p2,p420551,True.intro⟩ (by decide +kernel)

theorem p844553 : Nat.Prime 844553 :=
  prime_packet (g:=3) (width:=21) (qs:=[2,2,2,229,461])
    ⟨p2,p2,p2,p229,p461,True.intro⟩ (by decide +kernel)

theorem p854123 : Nat.Prime 854123 :=
  prime_packet (g:=2) (width:=21) (qs:=[2,61,7001])
    ⟨p2,p61,p7001,True.intro⟩ (by decide +kernel)

theorem p854423 : Nat.Prime 854423 :=
  prime_packet (g:=5) (width:=21) (qs:=[2,31,13781])
    ⟨p2,p31,p13781,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
