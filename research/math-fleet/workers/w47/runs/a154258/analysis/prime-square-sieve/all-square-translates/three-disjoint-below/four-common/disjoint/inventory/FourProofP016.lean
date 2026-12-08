import FourSetWitness
import FourProofP000
import FourProofP004
import FourProofP007
import FourProofP014
import FourProofP001
import FourProofP008
import FourProofP013
import FourProofP010
import FourProofP012
import FourProofP011
import FourProofP006
import FourProofP015
import FourProofP002
import FourProofP009
import FourProofP003
import FourProofP005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p2468027 : Nat.Prime 2468027 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,11,17,6599])
    ⟨p2,p11,p17,p6599,True.intro⟩ (by decide +kernel)

theorem p2493233 : Nat.Prime 2493233 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,7,113,197])
    ⟨p2,p2,p2,p2,p7,p113,p197,True.intro⟩ (by decide +kernel)

theorem p2505857 : Nat.Prime 2505857 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,2,19577])
    ⟨p2,p2,p2,p2,p2,p2,p2,p19577,True.intro⟩ (by decide +kernel)

theorem p2550407 : Nat.Prime 2550407 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1275203])
    ⟨p2,p1275203,True.intro⟩ (by decide +kernel)

theorem p2563199 : Nat.Prime 2563199 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,11,263,443])
    ⟨p2,p11,p263,p443,True.intro⟩ (by decide +kernel)

theorem p2574179 : Nat.Prime 2574179 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,31,41519])
    ⟨p2,p31,p41519,True.intro⟩ (by decide +kernel)

theorem p2577413 : Nat.Prime 2577413 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,644353])
    ⟨p2,p2,p644353,True.intro⟩ (by decide +kernel)

theorem p2582443 : Nat.Prime 2582443 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,3,3,19,839])
    ⟨p2,p3,p3,p3,p3,p19,p839,True.intro⟩ (by decide +kernel)

theorem p2584433 : Nat.Prime 2584433 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,161527])
    ⟨p2,p2,p2,p2,p161527,True.intro⟩ (by decide +kernel)

theorem p2588827 : Nat.Prime 2588827 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,3,19,22709])
    ⟨p2,p3,p19,p22709,True.intro⟩ (by decide +kernel)

theorem p2599661 : Nat.Prime 2599661 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,5,7,31,599])
    ⟨p2,p2,p5,p7,p31,p599,True.intro⟩ (by decide +kernel)

theorem p2601763 : Nat.Prime 2601763 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,433627])
    ⟨p2,p3,p433627,True.intro⟩ (by decide +kernel)

theorem p2615183 : Nat.Prime 2615183 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1307591])
    ⟨p2,p1307591,True.intro⟩ (by decide +kernel)

theorem p2621159 : Nat.Prime 2621159 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,1310579])
    ⟨p2,p1310579,True.intro⟩ (by decide +kernel)

theorem p2627627 : Nat.Prime 2627627 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1313813])
    ⟨p2,p1313813,True.intro⟩ (by decide +kernel)

theorem p2644513 : Nat.Prime 2644513 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,2,2,2,2,3,13,13,163])
    ⟨p2,p2,p2,p2,p2,p3,p13,p13,p163,True.intro⟩ (by decide +kernel)

theorem p2647097 : Nat.Prime 2647097 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,330887])
    ⟨p2,p2,p2,p330887,True.intro⟩ (by decide +kernel)

theorem p2650579 : Nat.Prime 2650579 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,7,223,283])
    ⟨p2,p3,p7,p223,p283,True.intro⟩ (by decide +kernel)

theorem p2652007 : Nat.Prime 2652007 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,7,233,271])
    ⟨p2,p3,p7,p233,p271,True.intro⟩ (by decide +kernel)

theorem p2679763 : Nat.Prime 2679763 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,37,12071])
    ⟨p2,p3,p37,p12071,True.intro⟩ (by decide +kernel)

theorem p2690689 : Nat.Prime 2690689 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,2,2,2,2,2,2,3,7,7,11,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p7,p7,p11,p13,True.intro⟩ (by decide +kernel)

theorem p2709793 : Nat.Prime 2709793 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,2,2,3,3,97,97])
    ⟨p2,p2,p2,p2,p2,p3,p3,p97,p97,True.intro⟩ (by decide +kernel)

theorem p2721197 : Nat.Prime 2721197 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,680299])
    ⟨p2,p2,p680299,True.intro⟩ (by decide +kernel)

theorem p2745643 : Nat.Prime 2745643 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,457607])
    ⟨p2,p3,p457607,True.intro⟩ (by decide +kernel)

theorem p2765513 : Nat.Prime 2765513 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,345689])
    ⟨p2,p2,p2,p345689,True.intro⟩ (by decide +kernel)

theorem p2778833 : Nat.Prime 2778833 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,7,43,577])
    ⟨p2,p2,p2,p2,p7,p43,p577,True.intro⟩ (by decide +kernel)

theorem p2785487 : Nat.Prime 2785487 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,126613])
    ⟨p2,p11,p126613,True.intro⟩ (by decide +kernel)

theorem p2839313 : Nat.Prime 2839313 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,2,7,101,251])
    ⟨p2,p2,p2,p2,p7,p101,p251,True.intro⟩ (by decide +kernel)

theorem p2853659 : Nat.Prime 2853659 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,29,49201])
    ⟨p2,p29,p49201,True.intro⟩ (by decide +kernel)

theorem p2866247 : Nat.Prime 2866247 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1433123])
    ⟨p2,p1433123,True.intro⟩ (by decide +kernel)

theorem p2877593 : Nat.Prime 2877593 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,223,1613])
    ⟨p2,p2,p2,p223,p1613,True.intro⟩ (by decide +kernel)

theorem p2879803 : Nat.Prime 2879803 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,139,1151])
    ⟨p2,p3,p3,p139,p1151,True.intro⟩ (by decide +kernel)

theorem p2886593 : Nat.Prime 2886593 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,23,37,53])
    ⟨p2,p2,p2,p2,p2,p2,p23,p37,p53,True.intro⟩ (by decide +kernel)

theorem p2920649 : Nat.Prime 2920649 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,29,12589])
    ⟨p2,p2,p2,p29,p12589,True.intro⟩ (by decide +kernel)

theorem p2935463 : Nat.Prime 2935463 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,19,77249])
    ⟨p2,p19,p77249,True.intro⟩ (by decide +kernel)

theorem p2943503 : Nat.Prime 2943503 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1471751])
    ⟨p2,p1471751,True.intro⟩ (by decide +kernel)

theorem p2961839 : Nat.Prime 2961839 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,11,11,12239])
    ⟨p2,p11,p11,p12239,True.intro⟩ (by decide +kernel)

theorem p2968697 : Nat.Prime 2968697 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,371087])
    ⟨p2,p2,p2,p371087,True.intro⟩ (by decide +kernel)

theorem p3003281 : Nat.Prime 3003281 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,5,7,31,173])
    ⟨p2,p2,p2,p2,p5,p7,p31,p173,True.intro⟩ (by decide +kernel)

theorem p3028913 : Nat.Prime 3028913 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,189307])
    ⟨p2,p2,p2,p2,p189307,True.intro⟩ (by decide +kernel)

theorem p3031079 : Nat.Prime 3031079 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,23,131,503])
    ⟨p2,p23,p131,p503,True.intro⟩ (by decide +kernel)

theorem p3052003 : Nat.Prime 3052003 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,271,1877])
    ⟨p2,p3,p271,p1877,True.intro⟩ (by decide +kernel)

theorem p3057833 : Nat.Prime 3057833 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,382229])
    ⟨p2,p2,p2,p382229,True.intro⟩ (by decide +kernel)

theorem p3072977 : Nat.Prime 3072977 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,149,1289])
    ⟨p2,p2,p2,p2,p149,p1289,True.intro⟩ (by decide +kernel)

theorem p3094073 : Nat.Prime 3094073 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,439,881])
    ⟨p2,p2,p2,p439,p881,True.intro⟩ (by decide +kernel)

theorem p3157579 : Nat.Prime 3157579 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,23,29,263])
    ⟨p2,p3,p3,p23,p29,p263,True.intro⟩ (by decide +kernel)

theorem p3168863 : Nat.Prime 3168863 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1584431])
    ⟨p2,p1584431,True.intro⟩ (by decide +kernel)

theorem p3179087 : Nat.Prime 3179087 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,433,3671])
    ⟨p2,p433,p3671,True.intro⟩ (by decide +kernel)

theorem p3192157 : Nat.Prime 3192157 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,3,3,3,11,2687])
    ⟨p2,p2,p3,p3,p3,p11,p2687,True.intro⟩ (by decide +kernel)

theorem p3193363 : Nat.Prime 3193363 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,177409])
    ⟨p2,p3,p3,p177409,True.intro⟩ (by decide +kernel)

theorem p3200507 : Nat.Prime 3200507 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1600253])
    ⟨p2,p1600253,True.intro⟩ (by decide +kernel)

theorem p3243587 : Nat.Prime 3243587 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1621793])
    ⟨p2,p1621793,True.intro⟩ (by decide +kernel)

theorem p3248699 : Nat.Prime 3248699 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1624349])
    ⟨p2,p1624349,True.intro⟩ (by decide +kernel)

theorem p3279281 : Nat.Prime 3279281 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,5,179,229])
    ⟨p2,p2,p2,p2,p5,p179,p229,True.intro⟩ (by decide +kernel)

theorem p3322889 : Nat.Prime 3322889 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,17,53,461])
    ⟨p2,p2,p2,p17,p53,p461,True.intro⟩ (by decide +kernel)

theorem p3352537 : Nat.Prime 3352537 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,2,2,3,3,3,11,17,83])
    ⟨p2,p2,p2,p3,p3,p3,p11,p17,p83,True.intro⟩ (by decide +kernel)

theorem p3366347 : Nat.Prime 3366347 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,41,61,673])
    ⟨p2,p41,p61,p673,True.intro⟩ (by decide +kernel)

theorem p3386297 : Nat.Prime 3386297 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,423287])
    ⟨p2,p2,p2,p423287,True.intro⟩ (by decide +kernel)

theorem p3401777 : Nat.Prime 3401777 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,2,7,7,4339])
    ⟨p2,p2,p2,p2,p7,p7,p4339,True.intro⟩ (by decide +kernel)

theorem p3411377 : Nat.Prime 3411377 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,101,2111])
    ⟨p2,p2,p2,p2,p101,p2111,True.intro⟩ (by decide +kernel)

theorem p3455009 : Nat.Prime 3455009 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,101,1069])
    ⟨p2,p2,p2,p2,p2,p101,p1069,True.intro⟩ (by decide +kernel)

theorem p3463319 : Nat.Prime 3463319 :=
  prime_packet (g:=13) (width:=23) (qs:=[2,1731659])
    ⟨p2,p1731659,True.intro⟩ (by decide +kernel)

theorem p3474259 : Nat.Prime 3474259 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,29,41,487])
    ⟨p2,p3,p29,p41,p487,True.intro⟩ (by decide +kernel)

theorem p3485687 : Nat.Prime 3485687 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1742843])
    ⟨p2,p1742843,True.intro⟩ (by decide +kernel)

theorem p3500473 : Nat.Prime 3500473 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,3,157,929])
    ⟨p2,p2,p2,p3,p157,p929,True.intro⟩ (by decide +kernel)

theorem p3503303 : Nat.Prime 3503303 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,59,2699])
    ⟨p2,p11,p59,p2699,True.intro⟩ (by decide +kernel)

theorem p3508073 : Nat.Prime 3508073 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,29,15121])
    ⟨p2,p2,p2,p29,p15121,True.intro⟩ (by decide +kernel)

theorem p3522521 : Nat.Prime 3522521 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,5,83,1061])
    ⟨p2,p2,p2,p5,p83,p1061,True.intro⟩ (by decide +kernel)

theorem p3530609 : Nat.Prime 3530609 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,220663])
    ⟨p2,p2,p2,p2,p220663,True.intro⟩ (by decide +kernel)

theorem p3568307 : Nat.Prime 3568307 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,7,254879])
    ⟨p2,p7,p254879,True.intro⟩ (by decide +kernel)

theorem p3613787 : Nat.Prime 3613787 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,11,11,109,137])
    ⟨p2,p11,p11,p109,p137,True.intro⟩ (by decide +kernel)

theorem p3636617 : Nat.Prime 3636617 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,454577])
    ⟨p2,p2,p2,p454577,True.intro⟩ (by decide +kernel)

theorem p3659567 : Nat.Prime 3659567 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,109,16787])
    ⟨p2,p109,p16787,True.intro⟩ (by decide +kernel)

theorem p3677957 : Nat.Prime 3677957 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,131,7019])
    ⟨p2,p2,p131,p7019,True.intro⟩ (by decide +kernel)

theorem p3687769 : Nat.Prime 3687769 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,2,2,3,3,3,3,3,7,271])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p7,p271,True.intro⟩ (by decide +kernel)

theorem p3723719 : Nat.Prime 3723719 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,1861859])
    ⟨p2,p1861859,True.intro⟩ (by decide +kernel)

theorem p3725893 : Nat.Prime 3725893 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,3,3,3,34499])
    ⟨p2,p2,p3,p3,p3,p34499,True.intro⟩ (by decide +kernel)

theorem p3728759 : Nat.Prime 3728759 :=
  prime_packet (g:=11) (width:=23) (qs:=[2,11,169489])
    ⟨p2,p11,p169489,True.intro⟩ (by decide +kernel)

theorem p3736423 : Nat.Prime 3736423 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,3,3,3,69193])
    ⟨p2,p3,p3,p3,p69193,True.intro⟩ (by decide +kernel)

theorem p3778499 : Nat.Prime 3778499 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1049,1801])
    ⟨p2,p1049,p1801,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
