import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP004
import TripleFullP007
import TripleFullP001
import TripleFullP003
import TripleFullP008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10723 : Nat.Prime 10723 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1787])
    ⟨p2,p3,p1787,True.intro⟩ (by decide +kernel)

theorem p10729 : Nat.Prime 10729 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,3,149])
    ⟨p2,p2,p2,p3,p3,p149,True.intro⟩ (by decide +kernel)

theorem p10733 : Nat.Prime 10733 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,2683])
    ⟨p2,p2,p2683,True.intro⟩ (by decide +kernel)

theorem p10739 : Nat.Prime 10739 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,7,13,59])
    ⟨p2,p7,p13,p59,True.intro⟩ (by decide +kernel)

theorem p10753 : Nat.Prime 10753 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,3,7])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p7,True.intro⟩ (by decide +kernel)

theorem p10771 : Nat.Prime 10771 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,359])
    ⟨p2,p3,p5,p359,True.intro⟩ (by decide +kernel)

theorem p10781 : Nat.Prime 10781 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,5,7,7,11])
    ⟨p2,p2,p5,p7,p7,p11,True.intro⟩ (by decide +kernel)

theorem p10789 : Nat.Prime 10789 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,29,31])
    ⟨p2,p2,p3,p29,p31,True.intro⟩ (by decide +kernel)

theorem p10799 : Nat.Prime 10799 :=
  prime_packet (g:=19) (width:=15) (qs:=[2,5399])
    ⟨p2,p5399,True.intro⟩ (by decide +kernel)

theorem p10831 : Nat.Prime 10831 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,5,19,19])
    ⟨p2,p3,p5,p19,p19,True.intro⟩ (by decide +kernel)

theorem p10837 : Nat.Prime 10837 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,7,43])
    ⟨p2,p2,p3,p3,p7,p43,True.intro⟩ (by decide +kernel)

theorem p10847 : Nat.Prime 10847 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,11,17,29])
    ⟨p2,p11,p17,p29,True.intro⟩ (by decide +kernel)

theorem p10859 : Nat.Prime 10859 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,61,89])
    ⟨p2,p61,p89,True.intro⟩ (by decide +kernel)

theorem p10861 : Nat.Prime 10861 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,181])
    ⟨p2,p2,p3,p5,p181,True.intro⟩ (by decide +kernel)

theorem p10867 : Nat.Prime 10867 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1811])
    ⟨p2,p3,p1811,True.intro⟩ (by decide +kernel)

theorem p10883 : Nat.Prime 10883 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5441])
    ⟨p2,p5441,True.intro⟩ (by decide +kernel)

theorem p10889 : Nat.Prime 10889 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1361])
    ⟨p2,p2,p2,p1361,True.intro⟩ (by decide +kernel)

theorem p10891 : Nat.Prime 10891 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,5,11,11])
    ⟨p2,p3,p3,p5,p11,p11,True.intro⟩ (by decide +kernel)

theorem p10903 : Nat.Prime 10903 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,23,79])
    ⟨p2,p3,p23,p79,True.intro⟩ (by decide +kernel)

theorem p10937 : Nat.Prime 10937 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1367])
    ⟨p2,p2,p2,p1367,True.intro⟩ (by decide +kernel)

theorem p10939 : Nat.Prime 10939 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1823])
    ⟨p2,p3,p1823,True.intro⟩ (by decide +kernel)

theorem p10949 : Nat.Prime 10949 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,7,17,23])
    ⟨p2,p2,p7,p17,p23,True.intro⟩ (by decide +kernel)

theorem p10973 : Nat.Prime 10973 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,13,211])
    ⟨p2,p2,p13,p211,True.intro⟩ (by decide +kernel)

theorem p10987 : Nat.Prime 10987 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1831])
    ⟨p2,p3,p1831,True.intro⟩ (by decide +kernel)

theorem p10993 : Nat.Prime 10993 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,229])
    ⟨p2,p2,p2,p2,p3,p229,True.intro⟩ (by decide +kernel)

theorem p11003 : Nat.Prime 11003 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5501])
    ⟨p2,p5501,True.intro⟩ (by decide +kernel)

theorem p11047 : Nat.Prime 11047 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,263])
    ⟨p2,p3,p7,p263,True.intro⟩ (by decide +kernel)

theorem p11057 : Nat.Prime 11057 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,691])
    ⟨p2,p2,p2,p2,p691,True.intro⟩ (by decide +kernel)

theorem p11059 : Nat.Prime 11059 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,3,19,97])
    ⟨p2,p3,p19,p97,True.intro⟩ (by decide +kernel)

theorem p11071 : Nat.Prime 11071 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,3,5,41])
    ⟨p2,p3,p3,p3,p5,p41,True.intro⟩ (by decide +kernel)

theorem p11083 : Nat.Prime 11083 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1847])
    ⟨p2,p3,p1847,True.intro⟩ (by decide +kernel)

theorem p11087 : Nat.Prime 11087 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,23,241])
    ⟨p2,p23,p241,True.intro⟩ (by decide +kernel)

theorem p11093 : Nat.Prime 11093 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,47,59])
    ⟨p2,p2,p47,p59,True.intro⟩ (by decide +kernel)

theorem p11113 : Nat.Prime 11113 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,3,463])
    ⟨p2,p2,p2,p3,p463,True.intro⟩ (by decide +kernel)

theorem p11149 : Nat.Prime 11149 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,929])
    ⟨p2,p2,p3,p929,True.intro⟩ (by decide +kernel)

theorem p11159 : Nat.Prime 11159 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,7,797])
    ⟨p2,p7,p797,True.intro⟩ (by decide +kernel)

theorem p11161 : Nat.Prime 11161 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,3,5,31])
    ⟨p2,p2,p2,p3,p3,p5,p31,True.intro⟩ (by decide +kernel)

theorem p11171 : Nat.Prime 11171 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1117])
    ⟨p2,p5,p1117,True.intro⟩ (by decide +kernel)

theorem p11177 : Nat.Prime 11177 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,11,127])
    ⟨p2,p2,p2,p11,p127,True.intro⟩ (by decide +kernel)

theorem p11197 : Nat.Prime 11197 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,311])
    ⟨p2,p2,p3,p3,p311,True.intro⟩ (by decide +kernel)

theorem p11213 : Nat.Prime 11213 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,2803])
    ⟨p2,p2,p2803,True.intro⟩ (by decide +kernel)

theorem p11239 : Nat.Prime 11239 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1873])
    ⟨p2,p3,p1873,True.intro⟩ (by decide +kernel)

theorem p11243 : Nat.Prime 11243 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,7,11,73])
    ⟨p2,p7,p11,p73,True.intro⟩ (by decide +kernel)

theorem p11251 : Nat.Prime 11251 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,3,3,5,5,5,5])
    ⟨p2,p3,p3,p5,p5,p5,p5,True.intro⟩ (by decide +kernel)

theorem p11261 : Nat.Prime 11261 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,563])
    ⟨p2,p2,p5,p563,True.intro⟩ (by decide +kernel)

theorem p11273 : Nat.Prime 11273 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1409])
    ⟨p2,p2,p2,p1409,True.intro⟩ (by decide +kernel)

theorem p11279 : Nat.Prime 11279 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5639])
    ⟨p2,p5639,True.intro⟩ (by decide +kernel)

theorem p11287 : Nat.Prime 11287 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,3,11,19])
    ⟨p2,p3,p3,p3,p11,p19,True.intro⟩ (by decide +kernel)

theorem p11299 : Nat.Prime 11299 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,269])
    ⟨p2,p3,p7,p269,True.intro⟩ (by decide +kernel)

theorem p11311 : Nat.Prime 11311 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,13,29])
    ⟨p2,p3,p5,p13,p29,True.intro⟩ (by decide +kernel)

theorem p11317 : Nat.Prime 11317 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,23,41])
    ⟨p2,p2,p3,p23,p41,True.intro⟩ (by decide +kernel)

theorem p11321 : Nat.Prime 11321 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,283])
    ⟨p2,p2,p2,p5,p283,True.intro⟩ (by decide +kernel)

theorem p11329 : Nat.Prime 11329 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,2,2,3,59])
    ⟨p2,p2,p2,p2,p2,p2,p3,p59,True.intro⟩ (by decide +kernel)

theorem p11351 : Nat.Prime 11351 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,5,227])
    ⟨p2,p5,p5,p227,True.intro⟩ (by decide +kernel)

theorem p11369 : Nat.Prime 11369 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,7,7,29])
    ⟨p2,p2,p2,p7,p7,p29,True.intro⟩ (by decide +kernel)

theorem p11383 : Nat.Prime 11383 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,7,271])
    ⟨p2,p3,p7,p271,True.intro⟩ (by decide +kernel)

theorem p11393 : Nat.Prime 11393 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,89])
    ⟨p2,p2,p2,p2,p2,p2,p2,p89,True.intro⟩ (by decide +kernel)

theorem p11399 : Nat.Prime 11399 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,41,139])
    ⟨p2,p41,p139,True.intro⟩ (by decide +kernel)

theorem p11411 : Nat.Prime 11411 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,7,163])
    ⟨p2,p5,p7,p163,True.intro⟩ (by decide +kernel)

theorem p11423 : Nat.Prime 11423 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,5711])
    ⟨p2,p5711,True.intro⟩ (by decide +kernel)

theorem p11437 : Nat.Prime 11437 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,953])
    ⟨p2,p2,p3,p953,True.intro⟩ (by decide +kernel)

theorem p11467 : Nat.Prime 11467 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,7,7,13])
    ⟨p2,p3,p3,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p11471 : Nat.Prime 11471 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,31,37])
    ⟨p2,p5,p31,p37,True.intro⟩ (by decide +kernel)

theorem p11483 : Nat.Prime 11483 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5741])
    ⟨p2,p5741,True.intro⟩ (by decide +kernel)

theorem p11489 : Nat.Prime 11489 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,359])
    ⟨p2,p2,p2,p2,p2,p359,True.intro⟩ (by decide +kernel)

theorem p11491 : Nat.Prime 11491 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,383])
    ⟨p2,p3,p5,p383,True.intro⟩ (by decide +kernel)

theorem p11497 : Nat.Prime 11497 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,479])
    ⟨p2,p2,p2,p3,p479,True.intro⟩ (by decide +kernel)

theorem p11503 : Nat.Prime 11503 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,3,3,3,71])
    ⟨p2,p3,p3,p3,p3,p71,True.intro⟩ (by decide +kernel)

theorem p11519 : Nat.Prime 11519 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,13,443])
    ⟨p2,p13,p443,True.intro⟩ (by decide +kernel)

theorem p11527 : Nat.Prime 11527 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,17,113])
    ⟨p2,p3,p17,p113,True.intro⟩ (by decide +kernel)

theorem p11549 : Nat.Prime 11549 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,2887])
    ⟨p2,p2,p2887,True.intro⟩ (by decide +kernel)

theorem p11551 : Nat.Prime 11551 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,3,5,5,7,11])
    ⟨p2,p3,p5,p5,p7,p11,True.intro⟩ (by decide +kernel)

theorem p11579 : Nat.Prime 11579 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,7,827])
    ⟨p2,p7,p827,True.intro⟩ (by decide +kernel)

theorem p11587 : Nat.Prime 11587 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1931])
    ⟨p2,p3,p1931,True.intro⟩ (by decide +kernel)

theorem p11593 : Nat.Prime 11593 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,3,7,23])
    ⟨p2,p2,p2,p3,p3,p7,p23,True.intro⟩ (by decide +kernel)

theorem p11597 : Nat.Prime 11597 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,13,223])
    ⟨p2,p2,p13,p223,True.intro⟩ (by decide +kernel)

theorem p11621 : Nat.Prime 11621 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,7,83])
    ⟨p2,p2,p5,p7,p83,True.intro⟩ (by decide +kernel)

theorem p11633 : Nat.Prime 11633 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,727])
    ⟨p2,p2,p2,p2,p727,True.intro⟩ (by decide +kernel)

theorem p11657 : Nat.Prime 11657 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,31,47])
    ⟨p2,p2,p2,p31,p47,True.intro⟩ (by decide +kernel)

theorem p11677 : Nat.Prime 11677 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,7,139])
    ⟨p2,p2,p3,p7,p139,True.intro⟩ (by decide +kernel)

theorem p11681 : Nat.Prime 11681 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,5,73])
    ⟨p2,p2,p2,p2,p2,p5,p73,True.intro⟩ (by decide +kernel)

theorem p11689 : Nat.Prime 11689 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,487])
    ⟨p2,p2,p2,p3,p487,True.intro⟩ (by decide +kernel)

theorem p11699 : Nat.Prime 11699 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5849])
    ⟨p2,p5849,True.intro⟩ (by decide +kernel)

theorem p11701 : Nat.Prime 11701 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,3,5,5,13])
    ⟨p2,p2,p3,p3,p5,p5,p13,True.intro⟩ (by decide +kernel)

theorem p11717 : Nat.Prime 11717 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,29,101])
    ⟨p2,p2,p29,p101,True.intro⟩ (by decide +kernel)

theorem p11719 : Nat.Prime 11719 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,3,3,7,31])
    ⟨p2,p3,p3,p3,p7,p31,True.intro⟩ (by decide +kernel)

theorem p11743 : Nat.Prime 11743 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,19,103])
    ⟨p2,p3,p19,p103,True.intro⟩ (by decide +kernel)

theorem p11777 : Nat.Prime 11777 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p23,True.intro⟩ (by decide +kernel)

theorem p11783 : Nat.Prime 11783 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,43,137])
    ⟨p2,p43,p137,True.intro⟩ (by decide +kernel)

theorem p11789 : Nat.Prime 11789 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,7,421])
    ⟨p2,p2,p7,p421,True.intro⟩ (by decide +kernel)

theorem p11801 : Nat.Prime 11801 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,5,59])
    ⟨p2,p2,p2,p5,p5,p59,True.intro⟩ (by decide +kernel)

theorem p11807 : Nat.Prime 11807 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,5903])
    ⟨p2,p5903,True.intro⟩ (by decide +kernel)

theorem p11813 : Nat.Prime 11813 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,2953])
    ⟨p2,p2,p2953,True.intro⟩ (by decide +kernel)

theorem p11821 : Nat.Prime 11821 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,5,197])
    ⟨p2,p2,p3,p5,p197,True.intro⟩ (by decide +kernel)

theorem p11827 : Nat.Prime 11827 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,3,3,3,73])
    ⟨p2,p3,p3,p3,p3,p73,True.intro⟩ (by decide +kernel)

theorem p11831 : Nat.Prime 11831 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,5,7,13,13])
    ⟨p2,p5,p7,p13,p13,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
