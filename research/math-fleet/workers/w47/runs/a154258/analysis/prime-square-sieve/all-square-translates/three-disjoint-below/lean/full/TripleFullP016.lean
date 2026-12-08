import AllSquareTriples
import TripleFullP000
import TripleFullP009
import TripleFullP001
import TripleFullP002
import TripleFullP003
import TripleFullP005

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p14207 : Nat.Prime 14207 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7103])
    ⟨p2,p7103,True.intro⟩ (by decide +kernel)

theorem p14249 : Nat.Prime 14249 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,13,137])
    ⟨p2,p2,p2,p13,p137,True.intro⟩ (by decide +kernel)

theorem p14281 : Nat.Prime 14281 :=
  prime_packet (g:=19) (width:=15) (qs:=[2,2,2,3,5,7,17])
    ⟨p2,p2,p2,p3,p5,p7,p17,True.intro⟩ (by decide +kernel)

theorem p14293 : Nat.Prime 14293 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,3,397])
    ⟨p2,p2,p3,p3,p397,True.intro⟩ (by decide +kernel)

theorem p14303 : Nat.Prime 14303 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7151])
    ⟨p2,p7151,True.intro⟩ (by decide +kernel)

theorem p14321 : Nat.Prime 14321 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,5,179])
    ⟨p2,p2,p2,p2,p5,p179,True.intro⟩ (by decide +kernel)

theorem p14323 : Nat.Prime 14323 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,11,31])
    ⟨p2,p3,p7,p11,p31,True.intro⟩ (by decide +kernel)

theorem p14341 : Nat.Prime 14341 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,239])
    ⟨p2,p2,p3,p5,p239,True.intro⟩ (by decide +kernel)

theorem p14347 : Nat.Prime 14347 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,797])
    ⟨p2,p3,p3,p797,True.intro⟩ (by decide +kernel)

theorem p14369 : Nat.Prime 14369 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,449])
    ⟨p2,p2,p2,p2,p2,p449,True.intro⟩ (by decide +kernel)

theorem p14387 : Nat.Prime 14387 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7193])
    ⟨p2,p7193,True.intro⟩ (by decide +kernel)

theorem p14401 : Nat.Prime 14401 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,3,3,5,5])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p5,p5,True.intro⟩ (by decide +kernel)

theorem p14419 : Nat.Prime 14419 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,3,89])
    ⟨p2,p3,p3,p3,p3,p89,True.intro⟩ (by decide +kernel)

theorem p14437 : Nat.Prime 14437 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,3,401])
    ⟨p2,p2,p3,p3,p401,True.intro⟩ (by decide +kernel)

theorem p14447 : Nat.Prime 14447 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,31,233])
    ⟨p2,p31,p233,True.intro⟩ (by decide +kernel)

theorem p14449 : Nat.Prime 14449 :=
  prime_packet (g:=22) (width:=15) (qs:=[2,2,2,2,3,7,43])
    ⟨p2,p2,p2,p2,p3,p7,p43,True.intro⟩ (by decide +kernel)

theorem p14461 : Nat.Prime 14461 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,241])
    ⟨p2,p2,p3,p5,p241,True.intro⟩ (by decide +kernel)

theorem p14489 : Nat.Prime 14489 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1811])
    ⟨p2,p2,p2,p1811,True.intro⟩ (by decide +kernel)

theorem p14503 : Nat.Prime 14503 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2417])
    ⟨p2,p3,p2417,True.intro⟩ (by decide +kernel)

theorem p14537 : Nat.Prime 14537 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,23,79])
    ⟨p2,p2,p2,p23,p79,True.intro⟩ (by decide +kernel)

theorem p14543 : Nat.Prime 14543 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,661])
    ⟨p2,p11,p661,True.intro⟩ (by decide +kernel)

theorem p14549 : Nat.Prime 14549 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3637])
    ⟨p2,p2,p3637,True.intro⟩ (by decide +kernel)

theorem p14551 : Nat.Prime 14551 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,97])
    ⟨p2,p3,p5,p5,p97,True.intro⟩ (by decide +kernel)

theorem p14557 : Nat.Prime 14557 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1213])
    ⟨p2,p2,p3,p1213,True.intro⟩ (by decide +kernel)

theorem p14561 : Nat.Prime 14561 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,2,2,5,7,13])
    ⟨p2,p2,p2,p2,p2,p5,p7,p13,True.intro⟩ (by decide +kernel)

theorem p14593 : Nat.Prime 14593 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,2,2,3,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p19,True.intro⟩ (by decide +kernel)

theorem p14621 : Nat.Prime 14621 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,17,43])
    ⟨p2,p2,p5,p17,p43,True.intro⟩ (by decide +kernel)

theorem p14627 : Nat.Prime 14627 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,71,103])
    ⟨p2,p71,p103,True.intro⟩ (by decide +kernel)

theorem p14629 : Nat.Prime 14629 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,23,53])
    ⟨p2,p2,p3,p23,p53,True.intro⟩ (by decide +kernel)

theorem p14633 : Nat.Prime 14633 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,31,59])
    ⟨p2,p2,p2,p31,p59,True.intro⟩ (by decide +kernel)

theorem p14639 : Nat.Prime 14639 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,13,563])
    ⟨p2,p13,p563,True.intro⟩ (by decide +kernel)

theorem p14669 : Nat.Prime 14669 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,193])
    ⟨p2,p2,p19,p193,True.intro⟩ (by decide +kernel)

theorem p14683 : Nat.Prime 14683 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2447])
    ⟨p2,p3,p2447,True.intro⟩ (by decide +kernel)

theorem p14699 : Nat.Prime 14699 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7349])
    ⟨p2,p7349,True.intro⟩ (by decide +kernel)

theorem p14713 : Nat.Prime 14713 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,613])
    ⟨p2,p2,p2,p3,p613,True.intro⟩ (by decide +kernel)

theorem p14723 : Nat.Prime 14723 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,17,433])
    ⟨p2,p17,p433,True.intro⟩ (by decide +kernel)

theorem p14731 : Nat.Prime 14731 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,3,5,491])
    ⟨p2,p3,p5,p491,True.intro⟩ (by decide +kernel)

theorem p14737 : Nat.Prime 14737 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,3,307])
    ⟨p2,p2,p2,p2,p3,p307,True.intro⟩ (by decide +kernel)

theorem p14741 : Nat.Prime 14741 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,11,67])
    ⟨p2,p2,p5,p11,p67,True.intro⟩ (by decide +kernel)

theorem p14747 : Nat.Prime 14747 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,73,101])
    ⟨p2,p73,p101,True.intro⟩ (by decide +kernel)

theorem p14753 : Nat.Prime 14753 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,461])
    ⟨p2,p2,p2,p2,p2,p461,True.intro⟩ (by decide +kernel)

theorem p14767 : Nat.Prime 14767 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,23,107])
    ⟨p2,p3,p23,p107,True.intro⟩ (by decide +kernel)

theorem p14779 : Nat.Prime 14779 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,821])
    ⟨p2,p3,p3,p821,True.intro⟩ (by decide +kernel)

theorem p14797 : Nat.Prime 14797 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,137])
    ⟨p2,p2,p3,p3,p3,p137,True.intro⟩ (by decide +kernel)

theorem p14821 : Nat.Prime 14821 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,13,19])
    ⟨p2,p2,p3,p5,p13,p19,True.intro⟩ (by decide +kernel)

theorem p14831 : Nat.Prime 14831 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,1483])
    ⟨p2,p5,p1483,True.intro⟩ (by decide +kernel)

theorem p14851 : Nat.Prime 14851 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,5,5,11])
    ⟨p2,p3,p3,p3,p5,p5,p11,True.intro⟩ (by decide +kernel)

theorem p14869 : Nat.Prime 14869 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,7,59])
    ⟨p2,p2,p3,p3,p7,p59,True.intro⟩ (by decide +kernel)

theorem p14879 : Nat.Prime 14879 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,43,173])
    ⟨p2,p43,p173,True.intro⟩ (by decide +kernel)

theorem p14887 : Nat.Prime 14887 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,827])
    ⟨p2,p3,p3,p827,True.intro⟩ (by decide +kernel)

theorem p14891 : Nat.Prime 14891 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1489])
    ⟨p2,p5,p1489,True.intro⟩ (by decide +kernel)

theorem p14897 : Nat.Prime 14897 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,7,19])
    ⟨p2,p2,p2,p2,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p14923 : Nat.Prime 14923 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,829])
    ⟨p2,p3,p3,p829,True.intro⟩ (by decide +kernel)

theorem p14939 : Nat.Prime 14939 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,11,97])
    ⟨p2,p7,p11,p97,True.intro⟩ (by decide +kernel)

theorem p14947 : Nat.Prime 14947 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,47,53])
    ⟨p2,p3,p47,p53,True.intro⟩ (by decide +kernel)

theorem p14951 : Nat.Prime 14951 :=
  prime_packet (g:=19) (width:=15) (qs:=[2,5,5,13,23])
    ⟨p2,p5,p5,p13,p23,True.intro⟩ (by decide +kernel)

theorem p15013 : Nat.Prime 15013 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,3,139])
    ⟨p2,p2,p3,p3,p3,p139,True.intro⟩ (by decide +kernel)

theorem p15017 : Nat.Prime 15017 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1877])
    ⟨p2,p2,p2,p1877,True.intro⟩ (by decide +kernel)

theorem p15031 : Nat.Prime 15031 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,5,167])
    ⟨p2,p3,p3,p5,p167,True.intro⟩ (by decide +kernel)

theorem p15073 : Nat.Prime 15073 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,3,157])
    ⟨p2,p2,p2,p2,p2,p3,p157,True.intro⟩ (by decide +kernel)

theorem p15083 : Nat.Prime 15083 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7541])
    ⟨p2,p7541,True.intro⟩ (by decide +kernel)

theorem p15091 : Nat.Prime 15091 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,503])
    ⟨p2,p3,p5,p503,True.intro⟩ (by decide +kernel)

theorem p15101 : Nat.Prime 15101 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,5,151])
    ⟨p2,p2,p5,p5,p151,True.intro⟩ (by decide +kernel)

theorem p15107 : Nat.Prime 15107 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,13,83])
    ⟨p2,p7,p13,p83,True.intro⟩ (by decide +kernel)

theorem p15121 : Nat.Prime 15121 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,3,3,3,5,7])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p7,True.intro⟩ (by decide +kernel)

theorem p15131 : Nat.Prime 15131 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,17,89])
    ⟨p2,p5,p17,p89,True.intro⟩ (by decide +kernel)

theorem p15139 : Nat.Prime 15139 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,29,29])
    ⟨p2,p3,p3,p29,p29,True.intro⟩ (by decide +kernel)

theorem p15161 : Nat.Prime 15161 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,379])
    ⟨p2,p2,p2,p5,p379,True.intro⟩ (by decide +kernel)

theorem p15173 : Nat.Prime 15173 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3793])
    ⟨p2,p2,p3793,True.intro⟩ (by decide +kernel)

theorem p15193 : Nat.Prime 15193 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,211])
    ⟨p2,p2,p2,p3,p3,p211,True.intro⟩ (by decide +kernel)

theorem p15199 : Nat.Prime 15199 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,17,149])
    ⟨p2,p3,p17,p149,True.intro⟩ (by decide +kernel)

theorem p15233 : Nat.Prime 15233 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,7,17])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p17,True.intro⟩ (by decide +kernel)

theorem p15241 : Nat.Prime 15241 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,5,127])
    ⟨p2,p2,p2,p3,p5,p127,True.intro⟩ (by decide +kernel)

theorem p15263 : Nat.Prime 15263 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,13,587])
    ⟨p2,p13,p587,True.intro⟩ (by decide +kernel)

theorem p15269 : Nat.Prime 15269 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,11,347])
    ⟨p2,p2,p11,p347,True.intro⟩ (by decide +kernel)

theorem p15271 : Nat.Prime 15271 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,3,5,509])
    ⟨p2,p3,p5,p509,True.intro⟩ (by decide +kernel)

theorem p15277 : Nat.Prime 15277 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,19,67])
    ⟨p2,p2,p3,p19,p67,True.intro⟩ (by decide +kernel)

theorem p15289 : Nat.Prime 15289 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,3,7,7,13])
    ⟨p2,p2,p2,p3,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p15299 : Nat.Prime 15299 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7649])
    ⟨p2,p7649,True.intro⟩ (by decide +kernel)

theorem p15307 : Nat.Prime 15307 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,2551])
    ⟨p2,p3,p2551,True.intro⟩ (by decide +kernel)

theorem p15313 : Nat.Prime 15313 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,11,29])
    ⟨p2,p2,p2,p2,p3,p11,p29,True.intro⟩ (by decide +kernel)

theorem p15329 : Nat.Prime 15329 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,479])
    ⟨p2,p2,p2,p2,p2,p479,True.intro⟩ (by decide +kernel)

theorem p15331 : Nat.Prime 15331 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,7,73])
    ⟨p2,p3,p5,p7,p73,True.intro⟩ (by decide +kernel)

theorem p15373 : Nat.Prime 15373 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,7,61])
    ⟨p2,p2,p3,p3,p7,p61,True.intro⟩ (by decide +kernel)

theorem p15377 : Nat.Prime 15377 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,31,31])
    ⟨p2,p2,p2,p2,p31,p31,True.intro⟩ (by decide +kernel)

theorem p15383 : Nat.Prime 15383 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7691])
    ⟨p2,p7691,True.intro⟩ (by decide +kernel)

theorem p15401 : Nat.Prime 15401 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,2,5,5,7,11])
    ⟨p2,p2,p2,p5,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p15413 : Nat.Prime 15413 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3853])
    ⟨p2,p2,p3853,True.intro⟩ (by decide +kernel)

theorem p15427 : Nat.Prime 15427 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,857])
    ⟨p2,p3,p3,p857,True.intro⟩ (by decide +kernel)

theorem p15451 : Nat.Prime 15451 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,5,103])
    ⟨p2,p3,p5,p5,p103,True.intro⟩ (by decide +kernel)

theorem p15461 : Nat.Prime 15461 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,773])
    ⟨p2,p2,p5,p773,True.intro⟩ (by decide +kernel)

theorem p15497 : Nat.Prime 15497 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,13,149])
    ⟨p2,p2,p2,p13,p149,True.intro⟩ (by decide +kernel)

theorem p15541 : Nat.Prime 15541 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,5,7,37])
    ⟨p2,p2,p3,p5,p7,p37,True.intro⟩ (by decide +kernel)

theorem p15551 : Nat.Prime 15551 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,5,311])
    ⟨p2,p5,p5,p311,True.intro⟩ (by decide +kernel)

theorem p15569 : Nat.Prime 15569 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,7,139])
    ⟨p2,p2,p2,p2,p7,p139,True.intro⟩ (by decide +kernel)

theorem p15601 : Nat.Prime 15601 :=
  prime_packet (g:=23) (width:=15) (qs:=[2,2,2,2,3,5,5,13])
    ⟨p2,p2,p2,p2,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
