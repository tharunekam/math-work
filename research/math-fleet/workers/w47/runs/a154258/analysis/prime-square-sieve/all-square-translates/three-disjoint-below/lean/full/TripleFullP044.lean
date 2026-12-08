import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP001
import TripleFullP012
import TripleFullP004
import TripleFullP003
import TripleFullP008
import TripleFullP009
import TripleFullP011
import TripleFullP016
import TripleFullP006
import TripleFullP014
import TripleFullP025
import TripleFullP034
import TripleFullP017
import TripleFullP035
import TripleFullP005
import TripleFullP020
import TripleFullP013
import TripleFullP026
import TripleFullP015
import TripleFullP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p121591 : Nat.Prime 121591 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,5,7,193])
    ⟨p2,p3,p3,p5,p7,p193,True.intro⟩ (by decide +kernel)

theorem p121687 : Nat.Prime 121687 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,17,1193])
    ⟨p2,p3,p17,p1193,True.intro⟩ (by decide +kernel)

theorem p121853 : Nat.Prime 121853 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,41,743])
    ⟨p2,p2,p41,p743,True.intro⟩ (by decide +kernel)

theorem p121909 : Nat.Prime 121909 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,10159])
    ⟨p2,p2,p3,p10159,True.intro⟩ (by decide +kernel)

theorem p121993 : Nat.Prime 121993 :=
  prime_packet (g:=10) (width:=18) (qs:=[2,2,2,3,13,17,23])
    ⟨p2,p2,p2,p3,p13,p17,p23,True.intro⟩ (by decide +kernel)

theorem p122203 : Nat.Prime 122203 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,3,31,73])
    ⟨p2,p3,p3,p3,p31,p73,True.intro⟩ (by decide +kernel)

theorem p122219 : Nat.Prime 122219 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,53,1153])
    ⟨p2,p53,p1153,True.intro⟩ (by decide +kernel)

theorem p122399 : Nat.Prime 122399 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,19,3221])
    ⟨p2,p19,p3221,True.intro⟩ (by decide +kernel)

theorem p122477 : Nat.Prime 122477 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,67,457])
    ⟨p2,p2,p67,p457,True.intro⟩ (by decide +kernel)

theorem p122527 : Nat.Prime 122527 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,2269])
    ⟨p2,p3,p3,p3,p2269,True.intro⟩ (by decide +kernel)

theorem p122861 : Nat.Prime 122861 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,6143])
    ⟨p2,p2,p5,p6143,True.intro⟩ (by decide +kernel)

theorem p122887 : Nat.Prime 122887 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,6827])
    ⟨p2,p3,p3,p6827,True.intro⟩ (by decide +kernel)

theorem p122963 : Nat.Prime 122963 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,8783])
    ⟨p2,p7,p8783,True.intro⟩ (by decide +kernel)

theorem p123017 : Nat.Prime 123017 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,15377])
    ⟨p2,p2,p2,p15377,True.intro⟩ (by decide +kernel)

theorem p123059 : Nat.Prime 123059 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,13,4733])
    ⟨p2,p13,p4733,True.intro⟩ (by decide +kernel)

theorem p123077 : Nat.Prime 123077 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,29,1061])
    ⟨p2,p2,p29,p1061,True.intro⟩ (by decide +kernel)

theorem p123083 : Nat.Prime 123083 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,19,41,79])
    ⟨p2,p19,p41,p79,True.intro⟩ (by decide +kernel)

theorem p123121 : Nat.Prime 123121 :=
  prime_packet (g:=17) (width:=18) (qs:=[2,2,2,2,3,3,3,3,5,19])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p5,p19,True.intro⟩ (by decide +kernel)

theorem p123209 : Nat.Prime 123209 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,15401])
    ⟨p2,p2,p2,p15401,True.intro⟩ (by decide +kernel)

theorem p123457 : Nat.Prime 123457 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,2,2,3,643])
    ⟨p2,p2,p2,p2,p2,p2,p3,p643,True.intro⟩ (by decide +kernel)

theorem p123491 : Nat.Prime 123491 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,53,233])
    ⟨p2,p5,p53,p233,True.intro⟩ (by decide +kernel)

theorem p123553 : Nat.Prime 123553 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,2,3,3,3,11,13])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p11,p13,True.intro⟩ (by decide +kernel)

theorem p123593 : Nat.Prime 123593 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,7,2207])
    ⟨p2,p2,p2,p7,p2207,True.intro⟩ (by decide +kernel)

theorem p123719 : Nat.Prime 123719 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,7,8837])
    ⟨p2,p7,p8837,True.intro⟩ (by decide +kernel)

theorem p123803 : Nat.Prime 123803 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,7,37,239])
    ⟨p2,p7,p37,p239,True.intro⟩ (by decide +kernel)

theorem p123817 : Nat.Prime 123817 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,3,7,11,67])
    ⟨p2,p2,p2,p3,p7,p11,p67,True.intro⟩ (by decide +kernel)

theorem p123911 : Nat.Prime 123911 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,12391])
    ⟨p2,p5,p12391,True.intro⟩ (by decide +kernel)

theorem p123953 : Nat.Prime 123953 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,61,127])
    ⟨p2,p2,p2,p2,p61,p127,True.intro⟩ (by decide +kernel)

theorem p124133 : Nat.Prime 124133 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,31033])
    ⟨p2,p2,p31033,True.intro⟩ (by decide +kernel)

theorem p124471 : Nat.Prime 124471 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,3,5,461])
    ⟨p2,p3,p3,p3,p5,p461,True.intro⟩ (by decide +kernel)

theorem p124633 : Nat.Prime 124633 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,3,577])
    ⟨p2,p2,p2,p3,p3,p3,p577,True.intro⟩ (by decide +kernel)

theorem p124759 : Nat.Prime 124759 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,3,3,29,239])
    ⟨p2,p3,p3,p29,p239,True.intro⟩ (by decide +kernel)

theorem p124847 : Nat.Prime 124847 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,62423])
    ⟨p2,p62423,True.intro⟩ (by decide +kernel)

theorem p124853 : Nat.Prime 124853 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,7,7,7,13])
    ⟨p2,p2,p7,p7,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p125197 : Nat.Prime 125197 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,10433])
    ⟨p2,p2,p3,p10433,True.intro⟩ (by decide +kernel)

theorem p125509 : Nat.Prime 125509 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,10459])
    ⟨p2,p2,p3,p10459,True.intro⟩ (by decide +kernel)

theorem p125551 : Nat.Prime 125551 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,3,3,5,5,31])
    ⟨p2,p3,p3,p3,p3,p5,p5,p31,True.intro⟩ (by decide +kernel)

theorem p125687 : Nat.Prime 125687 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,29,197])
    ⟨p2,p11,p29,p197,True.intro⟩ (by decide +kernel)

theorem p125791 : Nat.Prime 125791 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,5,7,599])
    ⟨p2,p3,p5,p7,p599,True.intro⟩ (by decide +kernel)

theorem p125897 : Nat.Prime 125897 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,15737])
    ⟨p2,p2,p2,p15737,True.intro⟩ (by decide +kernel)

theorem p125929 : Nat.Prime 125929 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,3,3,3,11,53])
    ⟨p2,p2,p2,p3,p3,p3,p11,p53,True.intro⟩ (by decide +kernel)

theorem p126127 : Nat.Prime 126127 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,3,7,7,11,13])
    ⟨p2,p3,p3,p7,p7,p11,p13,True.intro⟩ (by decide +kernel)

theorem p126421 : Nat.Prime 126421 :=
  prime_packet (g:=6) (width:=18) (qs:=[2,2,3,5,7,7,43])
    ⟨p2,p2,p3,p5,p7,p7,p43,True.intro⟩ (by decide +kernel)

theorem p126473 : Nat.Prime 126473 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,15809])
    ⟨p2,p2,p2,p15809,True.intro⟩ (by decide +kernel)

theorem p126583 : Nat.Prime 126583 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,17,17,73])
    ⟨p2,p3,p17,p17,p73,True.intro⟩ (by decide +kernel)

theorem p126683 : Nat.Prime 126683 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,97,653])
    ⟨p2,p97,p653,True.intro⟩ (by decide +kernel)

theorem p126703 : Nat.Prime 126703 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,7039])
    ⟨p2,p3,p3,p7039,True.intro⟩ (by decide +kernel)

theorem p126839 : Nat.Prime 126839 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,63419])
    ⟨p2,p63419,True.intro⟩ (by decide +kernel)

theorem p127033 : Nat.Prime 127033 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,67,79])
    ⟨p2,p2,p2,p3,p67,p79,True.intro⟩ (by decide +kernel)

theorem p127051 : Nat.Prime 127051 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,5,5,7,11,11])
    ⟨p2,p3,p5,p5,p7,p11,p11,True.intro⟩ (by decide +kernel)

theorem p127189 : Nat.Prime 127189 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,3,3533])
    ⟨p2,p2,p3,p3,p3533,True.intro⟩ (by decide +kernel)

theorem p127207 : Nat.Prime 127207 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,3,37,191])
    ⟨p2,p3,p3,p37,p191,True.intro⟩ (by decide +kernel)

theorem p127289 : Nat.Prime 127289 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,7,2273])
    ⟨p2,p2,p2,p7,p2273,True.intro⟩ (by decide +kernel)

theorem p127579 : Nat.Prime 127579 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,11,1933])
    ⟨p2,p3,p11,p1933,True.intro⟩ (by decide +kernel)

theorem p127657 : Nat.Prime 127657 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,3,3,3,197])
    ⟨p2,p2,p2,p3,p3,p3,p3,p197,True.intro⟩ (by decide +kernel)

theorem p127681 : Nat.Prime 127681 :=
  prime_packet (g:=13) (width:=18) (qs:=[2,2,2,2,2,2,3,5,7,19])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p127709 : Nat.Prime 127709 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,4561])
    ⟨p2,p2,p7,p4561,True.intro⟩ (by decide +kernel)

theorem p127781 : Nat.Prime 127781 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,5,6389])
    ⟨p2,p2,p5,p6389,True.intro⟩ (by decide +kernel)

theorem p127951 : Nat.Prime 127951 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,5,5,853])
    ⟨p2,p3,p5,p5,p853,True.intro⟩ (by decide +kernel)

theorem p128047 : Nat.Prime 128047 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,21341])
    ⟨p2,p3,p21341,True.intro⟩ (by decide +kernel)

theorem p128311 : Nat.Prime 128311 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,3,5,7,13,47])
    ⟨p2,p3,p5,p7,p13,p47,True.intro⟩ (by decide +kernel)

theorem p128339 : Nat.Prime 128339 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,7,89,103])
    ⟨p2,p7,p89,p103,True.intro⟩ (by decide +kernel)

theorem p128549 : Nat.Prime 128549 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,4591])
    ⟨p2,p2,p7,p4591,True.intro⟩ (by decide +kernel)

theorem p128563 : Nat.Prime 128563 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,3,7,3061])
    ⟨p2,p3,p7,p3061,True.intro⟩ (by decide +kernel)

theorem p128837 : Nat.Prime 128837 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,31,1039])
    ⟨p2,p2,p31,p1039,True.intro⟩ (by decide +kernel)

theorem p128941 : Nat.Prime 128941 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,5,7,307])
    ⟨p2,p2,p3,p5,p7,p307,True.intro⟩ (by decide +kernel)

theorem p128951 : Nat.Prime 128951 :=
  prime_packet (g:=7) (width:=18) (qs:=[2,5,5,2579])
    ⟨p2,p5,p5,p2579,True.intro⟩ (by decide +kernel)

theorem p128971 : Nat.Prime 128971 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,5,1433])
    ⟨p2,p3,p3,p5,p1433,True.intro⟩ (by decide +kernel)

theorem p128987 : Nat.Prime 128987 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,11,11,13,41])
    ⟨p2,p11,p11,p13,p41,True.intro⟩ (by decide +kernel)

theorem p129011 : Nat.Prime 129011 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,5,7,19,97])
    ⟨p2,p5,p7,p19,p97,True.intro⟩ (by decide +kernel)

theorem p129037 : Nat.Prime 129037 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,10753])
    ⟨p2,p2,p3,p10753,True.intro⟩ (by decide +kernel)

theorem p129049 : Nat.Prime 129049 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,2,2,3,19,283])
    ⟨p2,p2,p2,p3,p19,p283,True.intro⟩ (by decide +kernel)

theorem p129089 : Nat.Prime 129089 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,2,2017])
    ⟨p2,p2,p2,p2,p2,p2,p2017,True.intro⟩ (by decide +kernel)

theorem p129113 : Nat.Prime 129113 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,16139])
    ⟨p2,p2,p2,p16139,True.intro⟩ (by decide +kernel)

theorem p129197 : Nat.Prime 129197 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,32299])
    ⟨p2,p2,p32299,True.intro⟩ (by decide +kernel)

theorem p129379 : Nat.Prime 129379 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,21563])
    ⟨p2,p3,p21563,True.intro⟩ (by decide +kernel)

theorem p129403 : Nat.Prime 129403 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,3,3,7,13,79])
    ⟨p2,p3,p3,p7,p13,p79,True.intro⟩ (by decide +kernel)

theorem p129553 : Nat.Prime 129553 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,3,2699])
    ⟨p2,p2,p2,p2,p3,p2699,True.intro⟩ (by decide +kernel)

theorem p129671 : Nat.Prime 129671 :=
  prime_packet (g:=11) (width:=18) (qs:=[2,5,12967])
    ⟨p2,p5,p12967,True.intro⟩ (by decide +kernel)

theorem p129733 : Nat.Prime 129733 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,3,19,569])
    ⟨p2,p2,p3,p19,p569,True.intro⟩ (by decide +kernel)

theorem p129893 : Nat.Prime 129893 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,7,4639])
    ⟨p2,p2,p7,p4639,True.intro⟩ (by decide +kernel)

theorem p129917 : Nat.Prime 129917 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,32479])
    ⟨p2,p2,p32479,True.intro⟩ (by decide +kernel)

theorem p129953 : Nat.Prime 129953 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,2,2,2,2,31,131])
    ⟨p2,p2,p2,p2,p2,p31,p131,True.intro⟩ (by decide +kernel)

theorem p130003 : Nat.Prime 130003 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,47,461])
    ⟨p2,p3,p47,p461,True.intro⟩ (by decide +kernel)

theorem p130639 : Nat.Prime 130639 :=
  prime_packet (g:=3) (width:=18) (qs:=[2,3,21773])
    ⟨p2,p3,p21773,True.intro⟩ (by decide +kernel)

theorem p130657 : Nat.Prime 130657 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,2,2,3,1361])
    ⟨p2,p2,p2,p2,p2,p3,p1361,True.intro⟩ (by decide +kernel)

theorem p130873 : Nat.Prime 130873 :=
  prime_packet (g:=5) (width:=18) (qs:=[2,2,2,3,7,19,41])
    ⟨p2,p2,p2,p3,p7,p19,p41,True.intro⟩ (by decide +kernel)

theorem p130973 : Nat.Prime 130973 :=
  prime_packet (g:=2) (width:=18) (qs:=[2,2,137,239])
    ⟨p2,p2,p137,p239,True.intro⟩ (by decide +kernel)

theorem p131101 : Nat.Prime 131101 :=
  prime_packet (g:=17) (width:=19) (qs:=[2,2,3,5,5,19,23])
    ⟨p2,p2,p3,p5,p5,p19,p23,True.intro⟩ (by decide +kernel)

theorem p131149 : Nat.Prime 131149 :=
  prime_packet (g:=10) (width:=19) (qs:=[2,2,3,3,3643])
    ⟨p2,p2,p3,p3,p3643,True.intro⟩ (by decide +kernel)

theorem p131213 : Nat.Prime 131213 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,32803])
    ⟨p2,p2,p32803,True.intro⟩ (by decide +kernel)

theorem p131381 : Nat.Prime 131381 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,5,6569])
    ⟨p2,p2,p5,p6569,True.intro⟩ (by decide +kernel)

theorem p131701 : Nat.Prime 131701 :=
  prime_packet (g:=6) (width:=19) (qs:=[2,2,3,5,5,439])
    ⟨p2,p2,p3,p5,p5,p439,True.intro⟩ (by decide +kernel)

theorem p131969 : Nat.Prime 131969 :=
  prime_packet (g:=3) (width:=19) (qs:=[2,2,2,2,2,2,2,1031])
    ⟨p2,p2,p2,p2,p2,p2,p2,p1031,True.intro⟩ (by decide +kernel)

theorem p132157 : Nat.Prime 132157 :=
  prime_packet (g:=2) (width:=19) (qs:=[2,2,3,3,3671])
    ⟨p2,p2,p3,p3,p3671,True.intro⟩ (by decide +kernel)

theorem p132313 : Nat.Prime 132313 :=
  prime_packet (g:=5) (width:=19) (qs:=[2,2,2,3,37,149])
    ⟨p2,p2,p2,p3,p37,p149,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
