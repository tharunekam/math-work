import AllSquareTriples
import TripleFullP000
import TripleFullP014
import TripleFullP024
import TripleFullP003
import TripleFullP012
import TripleFullP001
import TripleFullP023
import TripleFullP034
import TripleFullP059
import TripleFullP002
import TripleFullP006
import TripleFullP017
import TripleFullP010
import TripleFullP020
import TripleFullP054
import TripleFullP011
import TripleFullP033
import TripleFullP028
import TripleFullP030
import TripleFullP026
import TripleFullP008
import TripleFullP067
import TripleFullP004
import TripleFullP015
import TripleFullP007
import TripleFullP055
import TripleFullP051
import TripleFullP039
import TripleFullP048
import TripleFullP005
import TripleFullP027
import TripleFullP022
import TripleFullP035
import TripleFullP016
import TripleFullP068

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1599827 : Nat.Prime 1599827 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,67,11939])
    ⟨p2,p67,p11939,True.intro⟩ (by decide +kernel)

theorem p1599977 : Nat.Prime 1599977 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,28571])
    ⟨p2,p2,p2,p7,p28571,True.intro⟩ (by decide +kernel)

theorem p1600033 : Nat.Prime 1600033 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,2,3,7,2381])
    ⟨p2,p2,p2,p2,p2,p3,p7,p2381,True.intro⟩ (by decide +kernel)

theorem p1600051 : Nat.Prime 1600051 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,5,10667])
    ⟨p2,p3,p5,p5,p10667,True.intro⟩ (by decide +kernel)

theorem p1600061 : Nat.Prime 1600061 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,7,11,1039])
    ⟨p2,p2,p5,p7,p11,p1039,True.intro⟩ (by decide +kernel)

theorem p1600141 : Nat.Prime 1600141 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,26669])
    ⟨p2,p2,p3,p5,p26669,True.intro⟩ (by decide +kernel)

theorem p1600223 : Nat.Prime 1600223 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,13,61547])
    ⟨p2,p13,p61547,True.intro⟩ (by decide +kernel)

theorem p1600373 : Nat.Prime 1600373 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,400093])
    ⟨p2,p2,p400093,True.intro⟩ (by decide +kernel)

theorem p1600897 : Nat.Prime 1600897 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,2,2,2,2,3,11,379])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p11,p379,True.intro⟩ (by decide +kernel)

theorem p1602241 : Nat.Prime 1602241 :=
  prime_packet (g:=31) (width:=22) (qs:=[2,2,2,2,2,2,3,5,1669])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p1669,True.intro⟩ (by decide +kernel)

theorem p1605187 : Nat.Prime 1605187 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,11,11,11,67])
    ⟨p2,p3,p3,p11,p11,p11,p67,True.intro⟩ (by decide +kernel)

theorem p1607833 : Nat.Prime 1607833 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,3,137,163])
    ⟨p2,p2,p2,p3,p3,p137,p163,True.intro⟩ (by decide +kernel)

theorem p1608463 : Nat.Prime 1608463 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,193,463])
    ⟨p2,p3,p3,p193,p463,True.intro⟩ (by decide +kernel)

theorem p1610969 : Nat.Prime 1610969 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,79,2549])
    ⟨p2,p2,p2,p79,p2549,True.intro⟩ (by decide +kernel)

theorem p1611397 : Nat.Prime 1611397 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,17,2633])
    ⟨p2,p2,p3,p3,p17,p2633,True.intro⟩ (by decide +kernel)

theorem p1612937 : Nat.Prime 1612937 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,13,13,1193])
    ⟨p2,p2,p2,p13,p13,p1193,True.intro⟩ (by decide +kernel)

theorem p1613041 : Nat.Prime 1613041 :=
  prime_packet (g:=28) (width:=22) (qs:=[2,2,2,2,3,5,11,13,47])
    ⟨p2,p2,p2,p2,p3,p5,p11,p13,p47,True.intro⟩ (by decide +kernel)

theorem p1614311 : Nat.Prime 1614311 :=
  prime_packet (g:=29) (width:=22) (qs:=[2,5,37,4363])
    ⟨p2,p5,p37,p4363,True.intro⟩ (by decide +kernel)

theorem p1614733 : Nat.Prime 1614733 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,7,47,409])
    ⟨p2,p2,p3,p7,p47,p409,True.intro⟩ (by decide +kernel)

theorem p1615777 : Nat.Prime 1615777 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,2,2,2,2,3,16831])
    ⟨p2,p2,p2,p2,p2,p3,p16831,True.intro⟩ (by decide +kernel)

theorem p1616201 : Nat.Prime 1616201 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,5,8081])
    ⟨p2,p2,p2,p5,p5,p8081,True.intro⟩ (by decide +kernel)

theorem p1618481 : Nat.Prime 1618481 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,5,20231])
    ⟨p2,p2,p2,p2,p5,p20231,True.intro⟩ (by decide +kernel)

theorem p1620247 : Nat.Prime 1620247 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,31,31,281])
    ⟨p2,p3,p31,p31,p281,True.intro⟩ (by decide +kernel)

theorem p1620769 : Nat.Prime 1620769 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,2,3,16883])
    ⟨p2,p2,p2,p2,p2,p3,p16883,True.intro⟩ (by decide +kernel)

theorem p1625179 : Nat.Prime 1625179 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,439,617])
    ⟨p2,p3,p439,p617,True.intro⟩ (by decide +kernel)

theorem p1628359 : Nat.Prime 1628359 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,271393])
    ⟨p2,p3,p271393,True.intro⟩ (by decide +kernel)

theorem p1633369 : Nat.Prime 1633369 :=
  prime_packet (g:=14) (width:=22) (qs:=[2,2,2,3,11,23,269])
    ⟨p2,p2,p2,p3,p11,p23,p269,True.intro⟩ (by decide +kernel)

theorem p1634371 : Nat.Prime 1634371 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,157,347])
    ⟨p2,p3,p5,p157,p347,True.intro⟩ (by decide +kernel)

theorem p1635079 : Nat.Prime 1635079 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,29,9397])
    ⟨p2,p3,p29,p9397,True.intro⟩ (by decide +kernel)

theorem p1635091 : Nat.Prime 1635091 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,3,5,54503])
    ⟨p2,p3,p5,p54503,True.intro⟩ (by decide +kernel)

theorem p1635649 : Nat.Prime 1635649 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,2,2,2,2,2,3,7,1217])
    ⟨p2,p2,p2,p2,p2,p2,p3,p7,p1217,True.intro⟩ (by decide +kernel)

theorem p1636303 : Nat.Prime 1636303 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,272717])
    ⟨p2,p3,p272717,True.intro⟩ (by decide +kernel)

theorem p1638799 : Nat.Prime 1638799 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,3,7,39019])
    ⟨p2,p3,p7,p39019,True.intro⟩ (by decide +kernel)

theorem p1642327 : Nat.Prime 1642327 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,7,39103])
    ⟨p2,p3,p7,p39103,True.intro⟩ (by decide +kernel)

theorem p1642699 : Nat.Prime 1642699 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,263,347])
    ⟨p2,p3,p3,p263,p347,True.intro⟩ (by decide +kernel)

theorem p1642807 : Nat.Prime 1642807 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,11,8297])
    ⟨p2,p3,p3,p11,p8297,True.intro⟩ (by decide +kernel)

theorem p1643069 : Nat.Prime 1643069 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,7,83,101])
    ⟨p2,p2,p7,p7,p83,p101,True.intro⟩ (by decide +kernel)

theorem p1644373 : Nat.Prime 1644373 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,45677])
    ⟨p2,p2,p3,p3,p45677,True.intro⟩ (by decide +kernel)

theorem p1646143 : Nat.Prime 1646143 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,274357])
    ⟨p2,p3,p274357,True.intro⟩ (by decide +kernel)

theorem p1648001 : Nat.Prime 1648001 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,2,5,5,5,103])
    ⟨p2,p2,p2,p2,p2,p2,p2,p5,p5,p5,p103,True.intro⟩ (by decide +kernel)

theorem p1649299 : Nat.Prime 1649299 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,7,107,367])
    ⟨p2,p3,p7,p107,p367,True.intro⟩ (by decide +kernel)

theorem p1651093 : Nat.Prime 1651093 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,223,617])
    ⟨p2,p2,p3,p223,p617,True.intro⟩ (by decide +kernel)

theorem p1651151 : Nat.Prime 1651151 :=
  prime_packet (g:=23) (width:=22) (qs:=[2,5,5,33023])
    ⟨p2,p5,p5,p33023,True.intro⟩ (by decide +kernel)

theorem p1653433 : Nat.Prime 1653433 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,11,6263])
    ⟨p2,p2,p2,p3,p11,p6263,True.intro⟩ (by decide +kernel)

theorem p1655663 : Nat.Prime 1655663 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,41,61,331])
    ⟨p2,p41,p61,p331,True.intro⟩ (by decide +kernel)

theorem p1663813 : Nat.Prime 1663813 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,3,113,409])
    ⟨p2,p2,p3,p3,p113,p409,True.intro⟩ (by decide +kernel)

theorem p1663877 : Nat.Prime 1663877 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,415969])
    ⟨p2,p2,p415969,True.intro⟩ (by decide +kernel)

theorem p1665767 : Nat.Prime 1665767 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,832883])
    ⟨p2,p832883,True.intro⟩ (by decide +kernel)

theorem p1671983 : Nat.Prime 1671983 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,13,107,601])
    ⟨p2,p13,p107,p601,True.intro⟩ (by decide +kernel)

theorem p1673207 : Nat.Prime 1673207 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,263,3181])
    ⟨p2,p263,p3181,True.intro⟩ (by decide +kernel)

theorem p1679917 : Nat.Prime 1679917 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,7,7,2857])
    ⟨p2,p2,p3,p7,p7,p2857,True.intro⟩ (by decide +kernel)

theorem p1680023 : Nat.Prime 1680023 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,37,73,311])
    ⟨p2,p37,p73,p311,True.intro⟩ (by decide +kernel)

theorem p1680191 : Nat.Prime 1680191 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,401,419])
    ⟨p2,p5,p401,p419,True.intro⟩ (by decide +kernel)

theorem p1680583 : Nat.Prime 1680583 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,280097])
    ⟨p2,p3,p280097,True.intro⟩ (by decide +kernel)

theorem p1682509 : Nat.Prime 1682509 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,149,941])
    ⟨p2,p2,p3,p149,p941,True.intro⟩ (by decide +kernel)

theorem p1684703 : Nat.Prime 1684703 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,842351])
    ⟨p2,p842351,True.intro⟩ (by decide +kernel)

theorem p1685459 : Nat.Prime 1685459 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,842729])
    ⟨p2,p842729,True.intro⟩ (by decide +kernel)

theorem p1685713 : Nat.Prime 1685713 :=
  prime_packet (g:=15) (width:=22) (qs:=[2,2,2,2,3,7,29,173])
    ⟨p2,p2,p2,p2,p3,p7,p29,p173,True.intro⟩ (by decide +kernel)

theorem p1686491 : Nat.Prime 1686491 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,13,12973])
    ⟨p2,p5,p13,p12973,True.intro⟩ (by decide +kernel)

theorem p1692589 : Nat.Prime 1692589 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,17,8297])
    ⟨p2,p2,p3,p17,p8297,True.intro⟩ (by decide +kernel)

theorem p1698061 : Nat.Prime 1698061 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,7,13,311])
    ⟨p2,p2,p3,p5,p7,p13,p311,True.intro⟩ (by decide +kernel)

theorem p1698511 : Nat.Prime 1698511 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,11,5147])
    ⟨p2,p3,p5,p11,p5147,True.intro⟩ (by decide +kernel)

theorem p1699667 : Nat.Prime 1699667 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,849833])
    ⟨p2,p849833,True.intro⟩ (by decide +kernel)

theorem p1702709 : Nat.Prime 1702709 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,60811])
    ⟨p2,p2,p7,p60811,True.intro⟩ (by decide +kernel)

theorem p1702879 : Nat.Prime 1702879 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,283813])
    ⟨p2,p3,p283813,True.intro⟩ (by decide +kernel)

theorem p1707737 : Nat.Prime 1707737 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,213467])
    ⟨p2,p2,p2,p213467,True.intro⟩ (by decide +kernel)

theorem p1708351 : Nat.Prime 1708351 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,5,7,1627])
    ⟨p2,p3,p5,p5,p7,p1627,True.intro⟩ (by decide +kernel)

theorem p1709663 : Nat.Prime 1709663 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,491,1741])
    ⟨p2,p491,p1741,True.intro⟩ (by decide +kernel)

theorem p1710221 : Nat.Prime 1710221 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,5,233,367])
    ⟨p2,p2,p5,p233,p367,True.intro⟩ (by decide +kernel)

theorem p1712861 : Nat.Prime 1712861 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,85643])
    ⟨p2,p2,p5,p85643,True.intro⟩ (by decide +kernel)

theorem p1713931 : Nat.Prime 1713931 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,57131])
    ⟨p2,p3,p5,p57131,True.intro⟩ (by decide +kernel)

theorem p1715983 : Nat.Prime 1715983 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,3,285997])
    ⟨p2,p3,p285997,True.intro⟩ (by decide +kernel)

theorem p1716971 : Nat.Prime 1716971 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,171697])
    ⟨p2,p5,p171697,True.intro⟩ (by decide +kernel)

theorem p1718011 : Nat.Prime 1718011 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,3,3,3,3,3,5,7,101])
    ⟨p2,p3,p3,p3,p3,p3,p5,p7,p101,True.intro⟩ (by decide +kernel)

theorem p1718881 : Nat.Prime 1718881 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,2,3,5,3581])
    ⟨p2,p2,p2,p2,p2,p3,p5,p3581,True.intro⟩ (by decide +kernel)

theorem p1722793 : Nat.Prime 1722793 :=
  prime_packet (g:=22) (width:=22) (qs:=[2,2,2,3,23,3121])
    ⟨p2,p2,p2,p3,p23,p3121,True.intro⟩ (by decide +kernel)

theorem p1723451 : Nat.Prime 1723451 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,5,5,34469])
    ⟨p2,p5,p5,p34469,True.intro⟩ (by decide +kernel)

theorem p1726513 : Nat.Prime 1726513 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,2,2,3,35969])
    ⟨p2,p2,p2,p2,p3,p35969,True.intro⟩ (by decide +kernel)

theorem p1727023 : Nat.Prime 1727023 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,11,137,191])
    ⟨p2,p3,p11,p137,p191,True.intro⟩ (by decide +kernel)

theorem p1730089 : Nat.Prime 1730089 :=
  prime_packet (g:=37) (width:=22) (qs:=[2,2,2,3,3,24029])
    ⟨p2,p2,p2,p3,p3,p24029,True.intro⟩ (by decide +kernel)

theorem p1730581 : Nat.Prime 1730581 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,5,28843])
    ⟨p2,p2,p3,p5,p28843,True.intro⟩ (by decide +kernel)

theorem p1731991 : Nat.Prime 1731991 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,13,4441])
    ⟨p2,p3,p5,p13,p4441,True.intro⟩ (by decide +kernel)

theorem p1734041 : Nat.Prime 1734041 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,5,7,11,563])
    ⟨p2,p2,p2,p5,p7,p11,p563,True.intro⟩ (by decide +kernel)

theorem p1737311 : Nat.Prime 1737311 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,67,2593])
    ⟨p2,p5,p67,p2593,True.intro⟩ (by decide +kernel)

theorem p1737991 : Nat.Prime 1737991 :=
  prime_packet (g:=15) (width:=22) (qs:=[2,3,3,3,5,41,157])
    ⟨p2,p3,p3,p3,p5,p41,p157,True.intro⟩ (by decide +kernel)

theorem p1738127 : Nat.Prime 1738127 :=
  prime_packet (g:=15) (width:=22) (qs:=[2,13,66851])
    ⟨p2,p13,p66851,True.intro⟩ (by decide +kernel)

theorem p1742947 : Nat.Prime 1742947 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,19,15289])
    ⟨p2,p3,p19,p15289,True.intro⟩ (by decide +kernel)

theorem p1744357 : Nat.Prime 1744357 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,61,2383])
    ⟨p2,p2,p3,p61,p2383,True.intro⟩ (by decide +kernel)

theorem p1745537 : Nat.Prime 1745537 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,2,2,2,13,1049])
    ⟨p2,p2,p2,p2,p2,p2,p2,p13,p1049,True.intro⟩ (by decide +kernel)

theorem p1746751 : Nat.Prime 1746751 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,5,5,5,17,137])
    ⟨p2,p3,p5,p5,p5,p17,p137,True.intro⟩ (by decide +kernel)

theorem p1756187 : Nat.Prime 1756187 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,131,6703])
    ⟨p2,p131,p6703,True.intro⟩ (by decide +kernel)

theorem p1759349 : Nat.Prime 1759349 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,569,773])
    ⟨p2,p2,p569,p773,True.intro⟩ (by decide +kernel)

theorem p1759379 : Nat.Prime 1759379 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,879689])
    ⟨p2,p879689,True.intro⟩ (by decide +kernel)

theorem p1759399 : Nat.Prime 1759399 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,17,47,367])
    ⟨p2,p3,p17,p47,p367,True.intro⟩ (by decide +kernel)

theorem p1762843 : Nat.Prime 1762843 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,229,1283])
    ⟨p2,p3,p229,p1283,True.intro⟩ (by decide +kernel)

theorem p1764071 : Nat.Prime 1764071 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,7,11,29,79])
    ⟨p2,p5,p7,p11,p29,p79,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
