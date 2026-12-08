import FourSetWitness
import FourProofP000
import FourProofP001
import FourProofP003
import FourProofP007
import FourProofP008
import FourProofP013
import FourProofP006
import FourProofP011
import FourProofP010
import FourProofP002
import FourProofP009
import FourProofP014
import FourProofP005
import FourProofP004
import FourProofP012

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem p1408963 : Nat.Prime 1408963 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,449,523])
    ⟨p2,p3,p449,p523,True.intro⟩ (by decide +kernel)

theorem p1423243 : Nat.Prime 1423243 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,37,2137])
    ⟨p2,p3,p3,p37,p2137,True.intro⟩ (by decide +kernel)

theorem p1433123 : Nat.Prime 1433123 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,29,24709])
    ⟨p2,p29,p24709,True.intro⟩ (by decide +kernel)

theorem p1442393 : Nat.Prime 1442393 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,43,599])
    ⟨p2,p2,p2,p7,p43,p599,True.intro⟩ (by decide +kernel)

theorem p1471361 : Nat.Prime 1471361 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,2,5,11,11,19])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p11,p11,p19,True.intro⟩ (by decide +kernel)

theorem p1471751 : Nat.Prime 1471751 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,5,5,7,29,29])
    ⟨p2,p5,p5,p5,p7,p29,p29,True.intro⟩ (by decide +kernel)

theorem p1480883 : Nat.Prime 1480883 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,13,56957])
    ⟨p2,p13,p56957,True.intro⟩ (by decide +kernel)

theorem p1481033 : Nat.Prime 1481033 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,53,499])
    ⟨p2,p2,p2,p7,p53,p499,True.intro⟩ (by decide +kernel)

theorem p1495727 : Nat.Prime 1495727 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,747863])
    ⟨p2,p747863,True.intro⟩ (by decide +kernel)

theorem p1510427 : Nat.Prime 1510427 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,755213])
    ⟨p2,p755213,True.intro⟩ (by decide +kernel)

theorem p1515359 : Nat.Prime 1515359 :=
  prime_packet (g:=23) (width:=22) (qs:=[2,13,167,349])
    ⟨p2,p13,p167,p349,True.intro⟩ (by decide +kernel)

theorem p1530107 : Nat.Prime 1530107 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,59,12967])
    ⟨p2,p59,p12967,True.intro⟩ (by decide +kernel)

theorem p1559969 : Nat.Prime 1559969 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,29,41,41])
    ⟨p2,p2,p2,p2,p2,p29,p41,p41,True.intro⟩ (by decide +kernel)

theorem p1584137 : Nat.Prime 1584137 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,198017])
    ⟨p2,p2,p2,p198017,True.intro⟩ (by decide +kernel)

theorem p1584431 : Nat.Prime 1584431 :=
  prime_packet (g:=17) (width:=22) (qs:=[2,5,158443])
    ⟨p2,p5,p158443,True.intro⟩ (by decide +kernel)

theorem p1585027 : Nat.Prime 1585027 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,173,509])
    ⟨p2,p3,p3,p173,p509,True.intro⟩ (by decide +kernel)

theorem p1600253 : Nat.Prime 1600253 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,229,1747])
    ⟨p2,p2,p229,p1747,True.intro⟩ (by decide +kernel)

theorem p1621793 : Nat.Prime 1621793 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,59,859])
    ⟨p2,p2,p2,p2,p2,p59,p859,True.intro⟩ (by decide +kernel)

theorem p1624349 : Nat.Prime 1624349 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,11,19,29,67])
    ⟨p2,p2,p11,p19,p29,p67,True.intro⟩ (by decide +kernel)

theorem p1630721 : Nat.Prime 1630721 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,2,2,2,5,7,7,13])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p7,p7,p13,True.intro⟩ (by decide +kernel)

theorem p1635827 : Nat.Prime 1635827 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,817913])
    ⟨p2,p817913,True.intro⟩ (by decide +kernel)

theorem p1646033 : Nat.Prime 1646033 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,102877])
    ⟨p2,p2,p2,p2,p102877,True.intro⟩ (by decide +kernel)

theorem p1648781 : Nat.Prime 1648781 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,7,11777])
    ⟨p2,p2,p5,p7,p11777,True.intro⟩ (by decide +kernel)

theorem p1661519 : Nat.Prime 1661519 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,61,13619])
    ⟨p2,p61,p13619,True.intro⟩ (by decide +kernel)

theorem p1666657 : Nat.Prime 1666657 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,2,2,3,3,3,3,643])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p643,True.intro⟩ (by decide +kernel)

theorem p1682207 : Nat.Prime 1682207 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,841103])
    ⟨p2,p841103,True.intro⟩ (by decide +kernel)

theorem p1692433 : Nat.Prime 1692433 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,3,7,23,73])
    ⟨p2,p2,p2,p2,p3,p3,p7,p23,p73,True.intro⟩ (by decide +kernel)

theorem p1697071 : Nat.Prime 1697071 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,5,56569])
    ⟨p2,p3,p5,p56569,True.intro⟩ (by decide +kernel)

theorem p1697803 : Nat.Prime 1697803 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,19,53,281])
    ⟨p2,p3,p19,p53,p281,True.intro⟩ (by decide +kernel)

theorem p1708247 : Nat.Prime 1708247 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,854123])
    ⟨p2,p854123,True.intro⟩ (by decide +kernel)

theorem p1713977 : Nat.Prime 1713977 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,11,19477])
    ⟨p2,p2,p2,p11,p19477,True.intro⟩ (by decide +kernel)

theorem p1719623 : Nat.Prime 1719623 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,41,67,313])
    ⟨p2,p41,p67,p313,True.intro⟩ (by decide +kernel)

theorem p1731659 : Nat.Prime 1731659 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,865829])
    ⟨p2,p865829,True.intro⟩ (by decide +kernel)

theorem p1731937 : Nat.Prime 1731937 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,2,2,3,18041])
    ⟨p2,p2,p2,p2,p2,p3,p18041,True.intro⟩ (by decide +kernel)

theorem p1739747 : Nat.Prime 1739747 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,17,51169])
    ⟨p2,p17,p51169,True.intro⟩ (by decide +kernel)

theorem p1742843 : Nat.Prime 1742843 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,29,151,199])
    ⟨p2,p29,p151,p199,True.intro⟩ (by decide +kernel)

theorem p1745039 : Nat.Prime 1745039 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,71,12289])
    ⟨p2,p71,p12289,True.intro⟩ (by decide +kernel)

theorem p1760923 : Nat.Prime 1760923 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,97829])
    ⟨p2,p3,p3,p97829,True.intro⟩ (by decide +kernel)

theorem p1815631 : Nat.Prime 1815631 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,60521])
    ⟨p2,p3,p5,p60521,True.intro⟩ (by decide +kernel)

theorem p1852307 : Nat.Prime 1852307 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,926153])
    ⟨p2,p926153,True.intro⟩ (by decide +kernel)

theorem p1861859 : Nat.Prime 1861859 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,29,47,683])
    ⟨p2,p29,p47,p683,True.intro⟩ (by decide +kernel)

theorem p1868687 : Nat.Prime 1868687 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,934343])
    ⟨p2,p934343,True.intro⟩ (by decide +kernel)

theorem p1883971 : Nat.Prime 1883971 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,5,11,11,173])
    ⟨p2,p3,p3,p5,p11,p11,p173,True.intro⟩ (by decide +kernel)

theorem p1893877 : Nat.Prime 1893877 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,157823])
    ⟨p2,p2,p3,p157823,True.intro⟩ (by decide +kernel)

theorem p1898201 : Nat.Prime 1898201 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,5,9491])
    ⟨p2,p2,p2,p5,p5,p9491,True.intro⟩ (by decide +kernel)

theorem p1907153 : Nat.Prime 1907153 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,13,53,173])
    ⟨p2,p2,p2,p2,p13,p53,p173,True.intro⟩ (by decide +kernel)

theorem p1940821 : Nat.Prime 1940821 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,7,4621])
    ⟨p2,p2,p3,p5,p7,p4621,True.intro⟩ (by decide +kernel)

theorem p1957187 : Nat.Prime 1957187 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,11,71,179])
    ⟨p2,p7,p11,p71,p179,True.intro⟩ (by decide +kernel)

theorem p1985279 : Nat.Prime 1985279 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,107,9277])
    ⟨p2,p107,p9277,True.intro⟩ (by decide +kernel)

theorem p2024873 : Nat.Prime 2024873 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,253109])
    ⟨p2,p2,p2,p253109,True.intro⟩ (by decide +kernel)

theorem p2036323 : Nat.Prime 2036323 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,29,47,83])
    ⟨p2,p3,p3,p29,p47,p83,True.intro⟩ (by decide +kernel)

theorem p2042039 : Nat.Prime 2042039 :=
  prime_packet (g:=31) (width:=22) (qs:=[2,1021019])
    ⟨p2,p1021019,True.intro⟩ (by decide +kernel)

theorem p2053427 : Nat.Prime 2053427 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,37,27749])
    ⟨p2,p37,p27749,True.intro⟩ (by decide +kernel)

theorem p2070553 : Nat.Prime 2070553 :=
  prime_packet (g:=29) (width:=22) (qs:=[2,2,2,3,11,11,23,31])
    ⟨p2,p2,p2,p3,p11,p11,p23,p31,True.intro⟩ (by decide +kernel)

theorem p2074873 : Nat.Prime 2074873 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,86453])
    ⟨p2,p2,p2,p3,p86453,True.intro⟩ (by decide +kernel)

theorem p2093807 : Nat.Prime 2093807 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,11,13,7321])
    ⟨p2,p11,p13,p7321,True.intro⟩ (by decide +kernel)

theorem p2105377 : Nat.Prime 2105377 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,2,2,3,7,13,241])
    ⟨p2,p2,p2,p2,p2,p3,p7,p13,p241,True.intro⟩ (by decide +kernel)

theorem p2105837 : Nat.Prime 2105837 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,2,526459])
    ⟨p2,p2,p526459,True.intro⟩ (by decide +kernel)

theorem p2107403 : Nat.Prime 2107403 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,95791])
    ⟨p2,p11,p95791,True.intro⟩ (by decide +kernel)

theorem p2111177 : Nat.Prime 2111177 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,163,1619])
    ⟨p2,p2,p2,p163,p1619,True.intro⟩ (by decide +kernel)

theorem p2128667 : Nat.Prime 2128667 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1064333])
    ⟨p2,p1064333,True.intro⟩ (by decide +kernel)

theorem p2163827 : Nat.Prime 2163827 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,7,127,1217])
    ⟨p2,p7,p127,p1217,True.intro⟩ (by decide +kernel)

theorem p2163911 : Nat.Prime 2163911 :=
  prime_packet (g:=14) (width:=23) (qs:=[2,5,7,19,1627])
    ⟨p2,p5,p7,p19,p1627,True.intro⟩ (by decide +kernel)

theorem p2193353 : Nat.Prime 2193353 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,7,53,739])
    ⟨p2,p2,p2,p7,p53,p739,True.intro⟩ (by decide +kernel)

theorem p2199121 : Nat.Prime 2199121 :=
  prime_packet (g:=13) (width:=23) (qs:=[2,2,2,2,3,5,7,7,11,17])
    ⟨p2,p2,p2,p2,p3,p5,p7,p7,p11,p17,True.intro⟩ (by decide +kernel)

theorem p2211161 : Nat.Prime 2211161 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,5,7,53,149])
    ⟨p2,p2,p2,p5,p7,p53,p149,True.intro⟩ (by decide +kernel)

theorem p2217113 : Nat.Prime 2217113 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,373,743])
    ⟨p2,p2,p2,p373,p743,True.intro⟩ (by decide +kernel)

theorem p2223407 : Nat.Prime 2223407 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,1111703])
    ⟨p2,p1111703,True.intro⟩ (by decide +kernel)

theorem p2229043 : Nat.Prime 2229043 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,19,19553])
    ⟨p2,p3,p19,p19553,True.intro⟩ (by decide +kernel)

theorem p2246999 : Nat.Prime 2246999 :=
  prime_packet (g:=17) (width:=23) (qs:=[2,13,86423])
    ⟨p2,p13,p86423,True.intro⟩ (by decide +kernel)

theorem p2250419 : Nat.Prime 2250419 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,1125209])
    ⟨p2,p1125209,True.intro⟩ (by decide +kernel)

theorem p2283067 : Nat.Prime 2283067 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,3,3,3,3,17,829])
    ⟨p2,p3,p3,p3,p3,p17,p829,True.intro⟩ (by decide +kernel)

theorem p2319521 : Nat.Prime 2319521 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,5,7,19,109])
    ⟨p2,p2,p2,p2,p2,p5,p7,p19,p109,True.intro⟩ (by decide +kernel)

theorem p2343899 : Nat.Prime 2343899 :=
  prime_packet (g:=2) (width:=23) (qs:=[2,317,3697])
    ⟨p2,p317,p3697,True.intro⟩ (by decide +kernel)

theorem p2380841 : Nat.Prime 2380841 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,5,7,11,773])
    ⟨p2,p2,p2,p5,p7,p11,p773,True.intro⟩ (by decide +kernel)

theorem p2399399 : Nat.Prime 2399399 :=
  prime_packet (g:=7) (width:=23) (qs:=[2,1199699])
    ⟨p2,p1199699,True.intro⟩ (by decide +kernel)

theorem p2411777 : Nat.Prime 2411777 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,2,2,2,2,2,9421])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p9421,True.intro⟩ (by decide +kernel)

theorem p2428889 : Nat.Prime 2428889 :=
  prime_packet (g:=3) (width:=23) (qs:=[2,2,2,7,11,3943])
    ⟨p2,p2,p2,p7,p11,p3943,True.intro⟩ (by decide +kernel)

theorem p2430457 : Nat.Prime 2430457 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,2,2,3,7,17,23,37])
    ⟨p2,p2,p2,p3,p7,p17,p23,p37,True.intro⟩ (by decide +kernel)

theorem p2455487 : Nat.Prime 2455487 :=
  prime_packet (g:=5) (width:=23) (qs:=[2,11,239,467])
    ⟨p2,p11,p239,p467,True.intro⟩ (by decide +kernel)

end A154258.FourSetSeparation.Inventory
