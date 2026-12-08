import AdjacentEightKernel
import Adj3200001X3220000P000
import Adj3200001X3220000P004
import Adj3200001X3220000P002
import Adj3200001X3220000P001
import Adj3200001X3220000P007
import Adj3200001X3220000P003
import Adj3200001X3220000P008

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

theorem p11197 : Nat.Prime 11197 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,311])
    ⟨p2,p2,p3,p3,p311,True.intro⟩ (by decide +kernel)

theorem p11213 : Nat.Prime 11213 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,2803])
    ⟨p2,p2,p2803,True.intro⟩ (by decide +kernel)

theorem p11239 : Nat.Prime 11239 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1873])
    ⟨p2,p3,p1873,True.intro⟩ (by decide +kernel)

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

theorem p11353 : Nat.Prime 11353 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,11,43])
    ⟨p2,p2,p2,p3,p11,p43,True.intro⟩ (by decide +kernel)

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

theorem p11443 : Nat.Prime 11443 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,1907])
    ⟨p2,p3,p1907,True.intro⟩ (by decide +kernel)

theorem p11447 : Nat.Prime 11447 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,59,97])
    ⟨p2,p59,p97,True.intro⟩ (by decide +kernel)

theorem p11467 : Nat.Prime 11467 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,3,7,7,13])
    ⟨p2,p3,p3,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p11471 : Nat.Prime 11471 :=
  prime_packet (g:=11) (width:=15) (qs:=[2,5,31,37])
    ⟨p2,p5,p31,p37,True.intro⟩ (by decide +kernel)

theorem p11489 : Nat.Prime 11489 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,359])
    ⟨p2,p2,p2,p2,p2,p359,True.intro⟩ (by decide +kernel)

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

theorem p11597 : Nat.Prime 11597 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,13,223])
    ⟨p2,p2,p13,p223,True.intro⟩ (by decide +kernel)

theorem p11617 : Nat.Prime 11617 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,2,2,2,3,11,11])
    ⟨p2,p2,p2,p2,p2,p3,p11,p11,True.intro⟩ (by decide +kernel)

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

theorem p11717 : Nat.Prime 11717 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,29,101])
    ⟨p2,p2,p29,p101,True.intro⟩ (by decide +kernel)

theorem p11719 : Nat.Prime 11719 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,3,3,3,7,31])
    ⟨p2,p3,p3,p3,p7,p31,True.intro⟩ (by decide +kernel)

theorem p11731 : Nat.Prime 11731 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,5,17,23])
    ⟨p2,p3,p5,p17,p23,True.intro⟩ (by decide +kernel)

theorem p11743 : Nat.Prime 11743 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,19,103])
    ⟨p2,p3,p19,p103,True.intro⟩ (by decide +kernel)

theorem p11777 : Nat.Prime 11777 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,2,2,23])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p23,True.intro⟩ (by decide +kernel)

theorem p11779 : Nat.Prime 11779 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,13,151])
    ⟨p2,p3,p13,p151,True.intro⟩ (by decide +kernel)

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

theorem p11833 : Nat.Prime 11833 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,3,17,29])
    ⟨p2,p2,p2,p3,p17,p29,True.intro⟩ (by decide +kernel)

theorem p11887 : Nat.Prime 11887 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,7,283])
    ⟨p2,p3,p7,p283,True.intro⟩ (by decide +kernel)

theorem p11897 : Nat.Prime 11897 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,1487])
    ⟨p2,p2,p2,p1487,True.intro⟩ (by decide +kernel)

theorem p11923 : Nat.Prime 11923 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,1987])
    ⟨p2,p3,p1987,True.intro⟩ (by decide +kernel)

theorem p11927 : Nat.Prime 11927 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,67,89])
    ⟨p2,p67,p89,True.intro⟩ (by decide +kernel)

theorem p11933 : Nat.Prime 11933 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,19,157])
    ⟨p2,p2,p19,p157,True.intro⟩ (by decide +kernel)

theorem p11939 : Nat.Prime 11939 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,47,127])
    ⟨p2,p47,p127,True.intro⟩ (by decide +kernel)

theorem p11941 : Nat.Prime 11941 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,2,3,5,199])
    ⟨p2,p2,p3,p5,p199,True.intro⟩ (by decide +kernel)

theorem p11953 : Nat.Prime 11953 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,3,3,83])
    ⟨p2,p2,p2,p2,p3,p3,p83,True.intro⟩ (by decide +kernel)

theorem p11959 : Nat.Prime 11959 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,3,1993])
    ⟨p2,p3,p1993,True.intro⟩ (by decide +kernel)

theorem p11969 : Nat.Prime 11969 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,11,17])
    ⟨p2,p2,p2,p2,p2,p2,p11,p17,True.intro⟩ (by decide +kernel)

theorem p11971 : Nat.Prime 11971 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,3,3,5,7,19])
    ⟨p2,p3,p3,p5,p7,p19,True.intro⟩ (by decide +kernel)

theorem p11981 : Nat.Prime 11981 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,5,599])
    ⟨p2,p2,p5,p599,True.intro⟩ (by decide +kernel)

theorem p11987 : Nat.Prime 11987 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,13,461])
    ⟨p2,p13,p461,True.intro⟩ (by decide +kernel)

theorem p12007 : Nat.Prime 12007 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,3,3,23,29])
    ⟨p2,p3,p3,p23,p29,True.intro⟩ (by decide +kernel)

theorem p12011 : Nat.Prime 12011 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,1201])
    ⟨p2,p5,p1201,True.intro⟩ (by decide +kernel)

theorem p12037 : Nat.Prime 12037 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,3,17,59])
    ⟨p2,p2,p3,p17,p59,True.intro⟩ (by decide +kernel)

theorem p12041 : Nat.Prime 12041 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,5,7,43])
    ⟨p2,p2,p2,p5,p7,p43,True.intro⟩ (by decide +kernel)

theorem p12049 : Nat.Prime 12049 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,2,2,2,3,251])
    ⟨p2,p2,p2,p2,p3,p251,True.intro⟩ (by decide +kernel)

theorem p12073 : Nat.Prime 12073 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,3,503])
    ⟨p2,p2,p2,p3,p503,True.intro⟩ (by decide +kernel)

theorem p12097 : Nat.Prime 12097 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,2,2,2,2,2,3,3,3,7])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p7,True.intro⟩ (by decide +kernel)

theorem p12101 : Nat.Prime 12101 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,5,5,11,11])
    ⟨p2,p2,p5,p5,p11,p11,True.intro⟩ (by decide +kernel)

theorem p12107 : Nat.Prime 12107 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6053])
    ⟨p2,p6053,True.intro⟩ (by decide +kernel)

theorem p12109 : Nat.Prime 12109 :=
  prime_packet (g:=6) (width:=15) (qs:=[2,2,3,1009])
    ⟨p2,p2,p3,p1009,True.intro⟩ (by decide +kernel)

theorem p12113 : Nat.Prime 12113 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,757])
    ⟨p2,p2,p2,p2,p757,True.intro⟩ (by decide +kernel)

theorem p12119 : Nat.Prime 12119 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,73,83])
    ⟨p2,p73,p83,True.intro⟩ (by decide +kernel)

theorem p12143 : Nat.Prime 12143 :=
  prime_packet (g:=10) (width:=15) (qs:=[2,13,467])
    ⟨p2,p13,p467,True.intro⟩ (by decide +kernel)

theorem p12157 : Nat.Prime 12157 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,1013])
    ⟨p2,p2,p3,p1013,True.intro⟩ (by decide +kernel)

theorem p12161 : Nat.Prime 12161 :=
  prime_packet (g:=3) (width:=15) (qs:=[2,2,2,2,2,2,2,5,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p19,True.intro⟩ (by decide +kernel)

theorem p12163 : Nat.Prime 12163 :=
  prime_packet (g:=5) (width:=15) (qs:=[2,3,2027])
    ⟨p2,p3,p2027,True.intro⟩ (by decide +kernel)

theorem p12197 : Nat.Prime 12197 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3049])
    ⟨p2,p2,p3049,True.intro⟩ (by decide +kernel)

theorem p12203 : Nat.Prime 12203 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6101])
    ⟨p2,p6101,True.intro⟩ (by decide +kernel)

theorem p12211 : Nat.Prime 12211 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,3,5,11,37])
    ⟨p2,p3,p5,p11,p37,True.intro⟩ (by decide +kernel)

theorem p12227 : Nat.Prime 12227 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,6113])
    ⟨p2,p6113,True.intro⟩ (by decide +kernel)

theorem p12239 : Nat.Prime 12239 :=
  prime_packet (g:=13) (width:=15) (qs:=[2,29,211])
    ⟨p2,p29,p211,True.intro⟩ (by decide +kernel)

theorem p12241 : Nat.Prime 12241 :=
  prime_packet (g:=7) (width:=15) (qs:=[2,2,2,2,3,3,5,17])
    ⟨p2,p2,p2,p2,p3,p3,p5,p17,True.intro⟩ (by decide +kernel)

theorem p12251 : Nat.Prime 12251 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,5,5,5,7,7])
    ⟨p2,p5,p5,p5,p7,p7,True.intro⟩ (by decide +kernel)

theorem p12277 : Nat.Prime 12277 :=
  prime_packet (g:=2) (width:=15) (qs:=[2,2,3,3,11,31])
    ⟨p2,p2,p3,p3,p11,p31,True.intro⟩ (by decide +kernel)
end A154258.AdjacentEight.Adj3200001X3220000
