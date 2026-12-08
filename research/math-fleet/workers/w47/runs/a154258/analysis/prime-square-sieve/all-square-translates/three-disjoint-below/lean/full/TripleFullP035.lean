import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP005
import TripleFullP012
import TripleFullP025
import TripleFullP008
import TripleFullP002
import TripleFullP003
import TripleFullP026
import TripleFullP010
import TripleFullP013
import TripleFullP017
import TripleFullP007
import TripleFullP004

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p62761 : Nat.Prime 62761 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,2,2,3,5,523])
    ⟨p2,p2,p2,p3,p5,p523,True.intro⟩ (by decide +kernel)

theorem p62801 : Nat.Prime 62801 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,5,5,157])
    ⟨p2,p2,p2,p2,p5,p5,p157,True.intro⟩ (by decide +kernel)

theorem p62827 : Nat.Prime 62827 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,37,283])
    ⟨p2,p3,p37,p283,True.intro⟩ (by decide +kernel)

theorem p62869 : Nat.Prime 62869 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,13,13,31])
    ⟨p2,p2,p3,p13,p13,p31,True.intro⟩ (by decide +kernel)

theorem p62921 : Nat.Prime 62921 :=
  prime_packet (g:=14) (width:=17) (qs:=[2,2,2,5,11,11,13])
    ⟨p2,p2,p2,p5,p11,p11,p13,True.intro⟩ (by decide +kernel)

theorem p62927 : Nat.Prime 62927 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,73,431])
    ⟨p2,p73,p431,True.intro⟩ (by decide +kernel)

theorem p62969 : Nat.Prime 62969 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,17,463])
    ⟨p2,p2,p2,p17,p463,True.intro⟩ (by decide +kernel)

theorem p62983 : Nat.Prime 62983 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,3,3,3499])
    ⟨p2,p3,p3,p3499,True.intro⟩ (by decide +kernel)

theorem p63079 : Nat.Prime 63079 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,3,10513])
    ⟨p2,p3,p10513,True.intro⟩ (by decide +kernel)

theorem p63299 : Nat.Prime 63299 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,31649])
    ⟨p2,p31649,True.intro⟩ (by decide +kernel)

theorem p63397 : Nat.Prime 63397 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,3,3,587])
    ⟨p2,p2,p3,p3,p3,p587,True.intro⟩ (by decide +kernel)

theorem p63419 : Nat.Prime 63419 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,37,857])
    ⟨p2,p37,p857,True.intro⟩ (by decide +kernel)

theorem p63421 : Nat.Prime 63421 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,5,7,151])
    ⟨p2,p2,p3,p5,p7,p151,True.intro⟩ (by decide +kernel)

theorem p63493 : Nat.Prime 63493 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,11,13,37])
    ⟨p2,p2,p3,p11,p13,p37,True.intro⟩ (by decide +kernel)

theorem p63671 : Nat.Prime 63671 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,5,6367])
    ⟨p2,p5,p6367,True.intro⟩ (by decide +kernel)

theorem p63839 : Nat.Prime 63839 :=
  prime_packet (g:=29) (width:=17) (qs:=[2,59,541])
    ⟨p2,p59,p541,True.intro⟩ (by decide +kernel)

theorem p63853 : Nat.Prime 63853 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,17,313])
    ⟨p2,p2,p3,p17,p313,True.intro⟩ (by decide +kernel)

theorem p63949 : Nat.Prime 63949 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,3,73,73])
    ⟨p2,p2,p3,p73,p73,True.intro⟩ (by decide +kernel)

theorem p63977 : Nat.Prime 63977 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,11,727])
    ⟨p2,p2,p2,p11,p727,True.intro⟩ (by decide +kernel)

theorem p64013 : Nat.Prime 64013 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,13,1231])
    ⟨p2,p2,p13,p1231,True.intro⟩ (by decide +kernel)

theorem p64019 : Nat.Prime 64019 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,32009])
    ⟨p2,p32009,True.intro⟩ (by decide +kernel)

theorem p64037 : Nat.Prime 64037 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,2287])
    ⟨p2,p2,p7,p2287,True.intro⟩ (by decide +kernel)

theorem p64223 : Nat.Prime 64223 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,163,197])
    ⟨p2,p163,p197,True.intro⟩ (by decide +kernel)

theorem p64319 : Nat.Prime 64319 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,32159])
    ⟨p2,p32159,True.intro⟩ (by decide +kernel)

theorem p64373 : Nat.Prime 64373 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,2,7,11,11,19])
    ⟨p2,p2,p7,p11,p11,p19,True.intro⟩ (by decide +kernel)

theorem p64433 : Nat.Prime 64433 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,4027])
    ⟨p2,p2,p2,p2,p4027,True.intro⟩ (by decide +kernel)

theorem p64553 : Nat.Prime 64553 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,8069])
    ⟨p2,p2,p2,p8069,True.intro⟩ (by decide +kernel)

theorem p64579 : Nat.Prime 64579 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,47,229])
    ⟨p2,p3,p47,p229,True.intro⟩ (by decide +kernel)

theorem p64817 : Nat.Prime 64817 :=
  prime_packet (g:=3) (width:=17) (qs:=[2,2,2,2,4051])
    ⟨p2,p2,p2,p2,p4051,True.intro⟩ (by decide +kernel)

theorem p64849 : Nat.Prime 64849 :=
  prime_packet (g:=13) (width:=17) (qs:=[2,2,2,2,3,7,193])
    ⟨p2,p2,p2,p2,p3,p7,p193,True.intro⟩ (by decide +kernel)

theorem p64871 : Nat.Prime 64871 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,13,499])
    ⟨p2,p5,p13,p499,True.intro⟩ (by decide +kernel)

theorem p65111 : Nat.Prime 65111 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,5,17,383])
    ⟨p2,p5,p17,p383,True.intro⟩ (by decide +kernel)

theorem p65171 : Nat.Prime 65171 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,5,7,7,7,19])
    ⟨p2,p5,p7,p7,p7,p19,True.intro⟩ (by decide +kernel)

theorem p65203 : Nat.Prime 65203 :=
  prime_packet (g:=2) (width:=17) (qs:=[2,3,10867])
    ⟨p2,p3,p10867,True.intro⟩ (by decide +kernel)

theorem p65353 : Nat.Prime 65353 :=
  prime_packet (g:=5) (width:=17) (qs:=[2,2,2,3,7,389])
    ⟨p2,p2,p2,p3,p7,p389,True.intro⟩ (by decide +kernel)

theorem p65449 : Nat.Prime 65449 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,2,2,3,3,3,3,101])
    ⟨p2,p2,p2,p3,p3,p3,p3,p101,True.intro⟩ (by decide +kernel)

theorem p65479 : Nat.Prime 65479 :=
  prime_packet (g:=7) (width:=17) (qs:=[2,3,7,1559])
    ⟨p2,p3,p7,p1559,True.intro⟩ (by decide +kernel)

theorem p65519 : Nat.Prime 65519 :=
  prime_packet (g:=11) (width:=17) (qs:=[2,17,41,47])
    ⟨p2,p17,p41,p47,True.intro⟩ (by decide +kernel)

theorem p65587 : Nat.Prime 65587 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,17,643])
    ⟨p2,p3,p17,p643,True.intro⟩ (by decide +kernel)

theorem p65609 : Nat.Prime 65609 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,59,139])
    ⟨p2,p2,p2,p59,p139,True.intro⟩ (by decide +kernel)

theorem p65699 : Nat.Prime 65699 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,107,307])
    ⟨p2,p107,p307,True.intro⟩ (by decide +kernel)

theorem p65717 : Nat.Prime 65717 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,2347])
    ⟨p2,p2,p7,p2347,True.intro⟩ (by decide +kernel)

theorem p65719 : Nat.Prime 65719 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,1217])
    ⟨p2,p3,p3,p3,p1217,True.intro⟩ (by decide +kernel)

theorem p65729 : Nat.Prime 65729 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,13,79])
    ⟨p2,p2,p2,p2,p2,p2,p13,p79,True.intro⟩ (by decide +kernel)

theorem p65789 : Nat.Prime 65789 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,16447])
    ⟨p2,p2,p16447,True.intro⟩ (by decide +kernel)

theorem p65851 : Nat.Prime 65851 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,439])
    ⟨p2,p3,p5,p5,p439,True.intro⟩ (by decide +kernel)

theorem p65867 : Nat.Prime 65867 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,32933])
    ⟨p2,p32933,True.intro⟩ (by decide +kernel)

theorem p65921 : Nat.Prime 65921 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2,5,103])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p103,True.intro⟩ (by decide +kernel)

theorem p65927 : Nat.Prime 65927 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,17,277])
    ⟨p2,p7,p17,p277,True.intro⟩ (by decide +kernel)

theorem p65929 : Nat.Prime 65929 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,2,2,3,41,67])
    ⟨p2,p2,p2,p3,p41,p67,True.intro⟩ (by decide +kernel)

theorem p65951 : Nat.Prime 65951 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,5,5,1319])
    ⟨p2,p5,p5,p1319,True.intro⟩ (by decide +kernel)

theorem p66037 : Nat.Prime 66037 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5503])
    ⟨p2,p2,p3,p5503,True.intro⟩ (by decide +kernel)

theorem p66041 : Nat.Prime 66041 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,5,13,127])
    ⟨p2,p2,p2,p5,p13,p127,True.intro⟩ (by decide +kernel)

theorem p66047 : Nat.Prime 66047 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,33023])
    ⟨p2,p33023,True.intro⟩ (by decide +kernel)

theorem p66067 : Nat.Prime 66067 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,7,11,11,13])
    ⟨p2,p3,p7,p11,p11,p13,True.intro⟩ (by decide +kernel)

theorem p66071 : Nat.Prime 66071 :=
  prime_packet (g:=22) (width:=18) (qs:=[2,5,6607])
    ⟨p2,p5,p6607,True.intro⟩ (by decide +kernel)

theorem p66103 : Nat.Prime 66103 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,23,479])
    ⟨p2,p3,p23,p479,True.intro⟩ (by decide +kernel)

theorem p66107 : Nat.Prime 66107 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,33053])
    ⟨p2,p33053,True.intro⟩ (by decide +kernel)

theorem p66161 : Nat.Prime 66161 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,827])
    ⟨p2,p2,p2,p2,p5,p827,True.intro⟩ (by decide +kernel)

theorem p66191 : Nat.Prime 66191 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,5,6619])
    ⟨p2,p5,p6619,True.intro⟩ (by decide +kernel)

theorem p66301 : Nat.Prime 66301 :=
  prime_packet (g:=22) (width:=18) (qs:=[2,2,3,5,5,13,17])
    ⟨p2,p2,p3,p5,p5,p13,p17,True.intro⟩ (by decide +kernel)

theorem p66413 : Nat.Prime 66413 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,16603])
    ⟨p2,p2,p16603,True.intro⟩ (by decide +kernel)

theorem p66431 : Nat.Prime 66431 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,7,13,73])
    ⟨p2,p5,p7,p13,p73,True.intro⟩ (by decide +kernel)

theorem p66463 : Nat.Prime 66463 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,3,11,19,53])
    ⟨p2,p3,p11,p19,p53,True.intro⟩ (by decide +kernel)

theorem p66509 : Nat.Prime 66509 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,13,1279])
    ⟨p2,p2,p13,p1279,True.intro⟩ (by decide +kernel)

theorem p66529 : Nat.Prime 66529 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,2,2,3,3,3,7,11])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p7,p11,True.intro⟩ (by decide +kernel)

theorem p66541 : Nat.Prime 66541 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,5,1109])
    ⟨p2,p2,p3,p5,p1109,True.intro⟩ (by decide +kernel)

theorem p66569 : Nat.Prime 66569 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,53,157])
    ⟨p2,p2,p2,p53,p157,True.intro⟩ (by decide +kernel)

theorem p66593 : Nat.Prime 66593 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2081])
    ⟨p2,p2,p2,p2,p2,p2081,True.intro⟩ (by decide +kernel)

theorem p66701 : Nat.Prime 66701 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,5,5,23,29])
    ⟨p2,p2,p5,p5,p23,p29,True.intro⟩ (by decide +kernel)

theorem p66721 : Nat.Prime 66721 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,3,5,139])
    ⟨p2,p2,p2,p2,p2,p3,p5,p139,True.intro⟩ (by decide +kernel)

theorem p66751 : Nat.Prime 66751 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,5,89])
    ⟨p2,p3,p5,p5,p5,p89,True.intro⟩ (by decide +kernel)

theorem p66851 : Nat.Prime 66851 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,5,7,191])
    ⟨p2,p5,p5,p7,p191,True.intro⟩ (by decide +kernel)

theorem p66923 : Nat.Prime 66923 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,33461])
    ⟨p2,p33461,True.intro⟩ (by decide +kernel)

theorem p66943 : Nat.Prime 66943 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3719])
    ⟨p2,p3,p3,p3719,True.intro⟩ (by decide +kernel)

theorem p66949 : Nat.Prime 66949 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,3,7,797])
    ⟨p2,p2,p3,p7,p797,True.intro⟩ (by decide +kernel)

theorem p67057 : Nat.Prime 67057 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,11,127])
    ⟨p2,p2,p2,p2,p3,p11,p127,True.intro⟩ (by decide +kernel)

theorem p67079 : Nat.Prime 67079 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,11,3049])
    ⟨p2,p11,p3049,True.intro⟩ (by decide +kernel)

theorem p67169 : Nat.Prime 67169 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2099])
    ⟨p2,p2,p2,p2,p2,p2099,True.intro⟩ (by decide +kernel)

theorem p67181 : Nat.Prime 67181 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,3359])
    ⟨p2,p2,p5,p3359,True.intro⟩ (by decide +kernel)

theorem p67211 : Nat.Prime 67211 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,11,13,47])
    ⟨p2,p5,p11,p13,p47,True.intro⟩ (by decide +kernel)

theorem p67261 : Nat.Prime 67261 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5,19,59])
    ⟨p2,p2,p3,p5,p19,p59,True.intro⟩ (by decide +kernel)

theorem p67289 : Nat.Prime 67289 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,13,647])
    ⟨p2,p2,p2,p13,p647,True.intro⟩ (by decide +kernel)

theorem p67307 : Nat.Prime 67307 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,73,461])
    ⟨p2,p73,p461,True.intro⟩ (by decide +kernel)

theorem p67339 : Nat.Prime 67339 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,29,43])
    ⟨p2,p3,p3,p3,p29,p43,True.intro⟩ (by decide +kernel)

theorem p67343 : Nat.Prime 67343 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,3061])
    ⟨p2,p11,p3061,True.intro⟩ (by decide +kernel)

theorem p67369 : Nat.Prime 67369 :=
  prime_packet (g:=19) (width:=18) (qs:=[2,2,2,3,7,401])
    ⟨p2,p2,p2,p3,p7,p401,True.intro⟩ (by decide +kernel)

theorem p67411 : Nat.Prime 67411 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,7,107])
    ⟨p2,p3,p3,p5,p7,p107,True.intro⟩ (by decide +kernel)

theorem p67429 : Nat.Prime 67429 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,1873])
    ⟨p2,p2,p3,p3,p1873,True.intro⟩ (by decide +kernel)

theorem p67447 : Nat.Prime 67447 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,1249])
    ⟨p2,p3,p3,p3,p1249,True.intro⟩ (by decide +kernel)

theorem p67489 : Nat.Prime 67489 :=
  prime_packet (g:=23) (width:=18) (qs:=[2,2,2,2,2,3,19,37])
    ⟨p2,p2,p2,p2,p2,p3,p19,p37,True.intro⟩ (by decide +kernel)

theorem p67559 : Nat.Prime 67559 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,17,1987])
    ⟨p2,p17,p1987,True.intro⟩ (by decide +kernel)

theorem p67601 : Nat.Prime 67601 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,5,5,13,13])
    ⟨p2,p2,p2,p2,p5,p5,p13,p13,True.intro⟩ (by decide +kernel)

theorem p67733 : Nat.Prime 67733 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,41,59])
    ⟨p2,p2,p7,p41,p59,True.intro⟩ (by decide +kernel)

theorem p67763 : Nat.Prime 67763 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,17,1993])
    ⟨p2,p17,p1993,True.intro⟩ (by decide +kernel)

theorem p67783 : Nat.Prime 67783 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,11,13,79])
    ⟨p2,p3,p11,p13,p79,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
