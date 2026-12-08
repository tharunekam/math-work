import AllSquareTriples
import TripleFullP000
import TripleFullP048
import TripleFullP002
import TripleFullP017
import TripleFullP007
import TripleFullP026
import TripleFullP003
import TripleFullP065
import TripleFullP034
import TripleFullP018
import TripleFullP001
import TripleFullP011
import TripleFullP016
import TripleFullP057
import TripleFullP046
import TripleFullP038
import TripleFullP066
import TripleFullP024
import TripleFullP030
import TripleFullP039
import TripleFullP019
import TripleFullP009
import TripleFullP004
import TripleFullP023
import TripleFullP015
import TripleFullP025
import TripleFullP053
import TripleFullP037
import TripleFullP021
import TripleFullP028
import TripleFullP012
import TripleFullP022
import TripleFullP058
import TripleFullP008
import TripleFullP045

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p1441241 : Nat.Prime 1441241 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,5,137,263])
    ⟨p2,p2,p2,p5,p137,p263,True.intro⟩ (by decide +kernel)

theorem p1443353 : Nat.Prime 1443353 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,180419])
    ⟨p2,p2,p2,p180419,True.intro⟩ (by decide +kernel)

theorem p1443817 : Nat.Prime 1443817 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,3,11,1823])
    ⟨p2,p2,p2,p3,p3,p11,p1823,True.intro⟩ (by decide +kernel)

theorem p1445671 : Nat.Prime 1445671 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,5,16063])
    ⟨p2,p3,p3,p5,p16063,True.intro⟩ (by decide +kernel)

theorem p1446761 : Nat.Prime 1446761 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,7,5167])
    ⟨p2,p2,p2,p5,p7,p5167,True.intro⟩ (by decide +kernel)

theorem p1448801 : Nat.Prime 1448801 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,5,5,1811])
    ⟨p2,p2,p2,p2,p2,p5,p5,p1811,True.intro⟩ (by decide +kernel)

theorem p1449523 : Nat.Prime 1449523 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,3,17,1579])
    ⟨p2,p3,p3,p3,p17,p1579,True.intro⟩ (by decide +kernel)

theorem p1450109 : Nat.Prime 1450109 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,11,32957])
    ⟨p2,p2,p11,p32957,True.intro⟩ (by decide +kernel)

theorem p1451423 : Nat.Prime 1451423 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,7,43,2411])
    ⟨p2,p7,p43,p2411,True.intro⟩ (by decide +kernel)

theorem p1453537 : Nat.Prime 1453537 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,2,3,3,7,7,103])
    ⟨p2,p2,p2,p2,p2,p3,p3,p7,p7,p103,True.intro⟩ (by decide +kernel)

theorem p1454339 : Nat.Prime 1454339 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,727169])
    ⟨p2,p727169,True.intro⟩ (by decide +kernel)

theorem p1456243 : Nat.Prime 1456243 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,163,1489])
    ⟨p2,p3,p163,p1489,True.intro⟩ (by decide +kernel)

theorem p1456603 : Nat.Prime 1456603 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,7,79,439])
    ⟨p2,p3,p7,p79,p439,True.intro⟩ (by decide +kernel)

theorem p1461791 : Nat.Prime 1461791 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,11,97,137])
    ⟨p2,p5,p11,p97,p137,True.intro⟩ (by decide +kernel)

theorem p1462873 : Nat.Prime 1462873 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,3,60953])
    ⟨p2,p2,p2,p3,p60953,True.intro⟩ (by decide +kernel)

theorem p1463197 : Nat.Prime 1463197 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,7,17419])
    ⟨p2,p2,p3,p7,p17419,True.intro⟩ (by decide +kernel)

theorem p1464011 : Nat.Prime 1464011 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,281,521])
    ⟨p2,p5,p281,p521,True.intro⟩ (by decide +kernel)

theorem p1464997 : Nat.Prime 1464997 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,13,9391])
    ⟨p2,p2,p3,p13,p9391,True.intro⟩ (by decide +kernel)

theorem p1465249 : Nat.Prime 1465249 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,2,2,2,2,3,15263])
    ⟨p2,p2,p2,p2,p2,p3,p15263,True.intro⟩ (by decide +kernel)

theorem p1466299 : Nat.Prime 1466299 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,29,53,53])
    ⟨p2,p3,p3,p29,p53,p53,True.intro⟩ (by decide +kernel)

theorem p1467493 : Nat.Prime 1467493 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,13,23,409])
    ⟨p2,p2,p3,p13,p23,p409,True.intro⟩ (by decide +kernel)

theorem p1468877 : Nat.Prime 1468877 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,367219])
    ⟨p2,p2,p367219,True.intro⟩ (by decide +kernel)

theorem p1470971 : Nat.Prime 1470971 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,147097])
    ⟨p2,p5,p147097,True.intro⟩ (by decide +kernel)

theorem p1471289 : Nat.Prime 1471289 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,7,13,43,47])
    ⟨p2,p2,p2,p7,p13,p43,p47,True.intro⟩ (by decide +kernel)

theorem p1471297 : Nat.Prime 1471297 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,2,2,2,2,3,79,97])
    ⟨p2,p2,p2,p2,p2,p2,p3,p79,p97,True.intro⟩ (by decide +kernel)

theorem p1472491 : Nat.Prime 1472491 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,5,16361])
    ⟨p2,p3,p3,p5,p16361,True.intro⟩ (by decide +kernel)

theorem p1477169 : Nat.Prime 1477169 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,7,11,11,109])
    ⟨p2,p2,p2,p2,p7,p11,p11,p109,True.intro⟩ (by decide +kernel)

theorem p1479727 : Nat.Prime 1479727 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,82207])
    ⟨p2,p3,p3,p82207,True.intro⟩ (by decide +kernel)

theorem p1480429 : Nat.Prime 1480429 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,17,41,59])
    ⟨p2,p2,p3,p3,p17,p41,p59,True.intro⟩ (by decide +kernel)

theorem p1481027 : Nat.Prime 1481027 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,740513])
    ⟨p2,p740513,True.intro⟩ (by decide +kernel)

theorem p1487197 : Nat.Prime 1487197 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,109,379])
    ⟨p2,p2,p3,p3,p109,p379,True.intro⟩ (by decide +kernel)

theorem p1492163 : Nat.Prime 1492163 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,7,53,2011])
    ⟨p2,p7,p53,p2011,True.intro⟩ (by decide +kernel)

theorem p1495157 : Nat.Prime 1495157 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,13,28753])
    ⟨p2,p2,p13,p28753,True.intro⟩ (by decide +kernel)

theorem p1495163 : Nat.Prime 1495163 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,83,9007])
    ⟨p2,p83,p9007,True.intro⟩ (by decide +kernel)

theorem p1496321 : Nat.Prime 1496321 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,2,2,2,2,2,2,2,5,7,167])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p7,p167,True.intro⟩ (by decide +kernel)

theorem p1496987 : Nat.Prime 1496987 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,17,44029])
    ⟨p2,p17,p44029,True.intro⟩ (by decide +kernel)

theorem p1497187 : Nat.Prime 1497187 :=
  prime_packet (g:=19) (width:=22) (qs:=[2,3,3,83177])
    ⟨p2,p3,p3,p83177,True.intro⟩ (by decide +kernel)

theorem p1497511 : Nat.Prime 1497511 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,5,7,2377])
    ⟨p2,p3,p3,p5,p7,p2377,True.intro⟩ (by decide +kernel)

theorem p1500479 : Nat.Prime 1500479 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,7,7,61,251])
    ⟨p2,p7,p7,p61,p251,True.intro⟩ (by decide +kernel)

theorem p1500997 : Nat.Prime 1500997 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,7,107,167])
    ⟨p2,p2,p3,p7,p107,p167,True.intro⟩ (by decide +kernel)

theorem p1501207 : Nat.Prime 1501207 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,7,31,1153])
    ⟨p2,p3,p7,p31,p1153,True.intro⟩ (by decide +kernel)

theorem p1501889 : Nat.Prime 1501889 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,2,2,31,757])
    ⟨p2,p2,p2,p2,p2,p2,p31,p757,True.intro⟩ (by decide +kernel)

theorem p1502047 : Nat.Prime 1502047 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,3,7,7,13,131])
    ⟨p2,p3,p3,p7,p7,p13,p131,True.intro⟩ (by decide +kernel)

theorem p1502869 : Nat.Prime 1502869 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,17,53,139])
    ⟨p2,p2,p3,p17,p53,p139,True.intro⟩ (by decide +kernel)

theorem p1506103 : Nat.Prime 1506103 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,13,19309])
    ⟨p2,p3,p13,p19309,True.intro⟩ (by decide +kernel)

theorem p1506641 : Nat.Prime 1506641 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,5,37,509])
    ⟨p2,p2,p2,p2,p5,p37,p509,True.intro⟩ (by decide +kernel)

theorem p1506653 : Nat.Prime 1506653 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,7,7,7687])
    ⟨p2,p2,p7,p7,p7687,True.intro⟩ (by decide +kernel)

theorem p1510507 : Nat.Prime 1510507 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,3,31,2707])
    ⟨p2,p3,p3,p31,p2707,True.intro⟩ (by decide +kernel)

theorem p1511273 : Nat.Prime 1511273 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,26987])
    ⟨p2,p2,p2,p7,p26987,True.intro⟩ (by decide +kernel)

theorem p1511999 : Nat.Prime 1511999 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,41,18439])
    ⟨p2,p41,p18439,True.intro⟩ (by decide +kernel)

theorem p1513693 : Nat.Prime 1513693 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,3,19,2213])
    ⟨p2,p2,p3,p3,p19,p2213,True.intro⟩ (by decide +kernel)

theorem p1514917 : Nat.Prime 1514917 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,3,3,3,13,13,83])
    ⟨p2,p2,p3,p3,p3,p13,p13,p83,True.intro⟩ (by decide +kernel)

theorem p1517227 : Nat.Prime 1517227 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,19,13309])
    ⟨p2,p3,p19,p13309,True.intro⟩ (by decide +kernel)

theorem p1518463 : Nat.Prime 1518463 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,3,11,7669])
    ⟨p2,p3,p3,p11,p7669,True.intro⟩ (by decide +kernel)

theorem p1519153 : Nat.Prime 1519153 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,31649])
    ⟨p2,p2,p2,p2,p3,p31649,True.intro⟩ (by decide +kernel)

theorem p1520203 : Nat.Prime 1520203 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,253367])
    ⟨p2,p3,p253367,True.intro⟩ (by decide +kernel)

theorem p1520879 : Nat.Prime 1520879 :=
  prime_packet (g:=19) (width:=22) (qs:=[2,307,2477])
    ⟨p2,p307,p2477,True.intro⟩ (by decide +kernel)

theorem p1520971 : Nat.Prime 1520971 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,11,11,419])
    ⟨p2,p3,p5,p11,p11,p419,True.intro⟩ (by decide +kernel)

theorem p1522511 : Nat.Prime 1522511 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,5,11,13841])
    ⟨p2,p5,p11,p13841,True.intro⟩ (by decide +kernel)

theorem p1523293 : Nat.Prime 1523293 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,61,2081])
    ⟨p2,p2,p3,p61,p2081,True.intro⟩ (by decide +kernel)

theorem p1525163 : Nat.Prime 1525163 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,277,2753])
    ⟨p2,p277,p2753,True.intro⟩ (by decide +kernel)

theorem p1525297 : Nat.Prime 1525297 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,43,739])
    ⟨p2,p2,p2,p2,p3,p43,p739,True.intro⟩ (by decide +kernel)

theorem p1526179 : Nat.Prime 1526179 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,113,2251])
    ⟨p2,p3,p113,p2251,True.intro⟩ (by decide +kernel)

theorem p1526611 : Nat.Prime 1526611 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,5,151,337])
    ⟨p2,p3,p5,p151,p337,True.intro⟩ (by decide +kernel)

theorem p1528321 : Nat.Prime 1528321 :=
  prime_packet (g:=13) (width:=22) (qs:=[2,2,2,2,2,2,2,2,2,3,5,199])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p5,p199,True.intro⟩ (by decide +kernel)

theorem p1528421 : Nat.Prime 1528421 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,76421])
    ⟨p2,p2,p5,p76421,True.intro⟩ (by decide +kernel)

theorem p1529393 : Nat.Prime 1529393 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,61,1567])
    ⟨p2,p2,p2,p2,p61,p1567,True.intro⟩ (by decide +kernel)

theorem p1531709 : Nat.Prime 1531709 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,23,16649])
    ⟨p2,p2,p23,p16649,True.intro⟩ (by decide +kernel)

theorem p1532983 : Nat.Prime 1532983 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,3,11,23227])
    ⟨p2,p3,p11,p23227,True.intro⟩ (by decide +kernel)

theorem p1535621 : Nat.Prime 1535621 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,5,76781])
    ⟨p2,p2,p5,p76781,True.intro⟩ (by decide +kernel)

theorem p1536401 : Nat.Prime 1536401 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,2,5,5,23,167])
    ⟨p2,p2,p2,p2,p5,p5,p23,p167,True.intro⟩ (by decide +kernel)

theorem p1537961 : Nat.Prime 1537961 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,5,38449])
    ⟨p2,p2,p2,p5,p38449,True.intro⟩ (by decide +kernel)

theorem p1538851 : Nat.Prime 1538851 :=
  prime_packet (g:=12) (width:=22) (qs:=[2,3,5,5,10259])
    ⟨p2,p3,p5,p5,p10259,True.intro⟩ (by decide +kernel)

theorem p1540079 : Nat.Prime 1540079 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,770039])
    ⟨p2,p770039,True.intro⟩ (by decide +kernel)

theorem p1541171 : Nat.Prime 1541171 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,5,229,673])
    ⟨p2,p5,p229,p673,True.intro⟩ (by decide +kernel)

theorem p1542881 : Nat.Prime 1542881 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,2,2,2,5,9643])
    ⟨p2,p2,p2,p2,p2,p5,p9643,True.intro⟩ (by decide +kernel)

theorem p1548553 : Nat.Prime 1548553 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,3,113,571])
    ⟨p2,p2,p2,p3,p113,p571,True.intro⟩ (by decide +kernel)

theorem p1548991 : Nat.Prime 1548991 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,3,5,5737])
    ⟨p2,p3,p3,p3,p5,p5737,True.intro⟩ (by decide +kernel)

theorem p1549319 : Nat.Prime 1549319 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,31,24989])
    ⟨p2,p31,p24989,True.intro⟩ (by decide +kernel)

theorem p1549699 : Nat.Prime 1549699 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,258283])
    ⟨p2,p3,p258283,True.intro⟩ (by decide +kernel)

theorem p1551929 : Nat.Prime 1551929 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,2,2,7,7,37,107])
    ⟨p2,p2,p2,p7,p7,p37,p107,True.intro⟩ (by decide +kernel)

theorem p1555423 : Nat.Prime 1555423 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,3,11,23567])
    ⟨p2,p3,p11,p23567,True.intro⟩ (by decide +kernel)

theorem p1558279 : Nat.Prime 1558279 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,3,3,3,9619])
    ⟨p2,p3,p3,p3,p3,p9619,True.intro⟩ (by decide +kernel)

theorem p1559989 : Nat.Prime 1559989 :=
  prime_packet (g:=6) (width:=22) (qs:=[2,2,3,3,17,2549])
    ⟨p2,p2,p3,p3,p17,p2549,True.intro⟩ (by decide +kernel)

theorem p1560859 : Nat.Prime 1560859 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,3,13,20011])
    ⟨p2,p3,p13,p20011,True.intro⟩ (by decide +kernel)

theorem p1561597 : Nat.Prime 1561597 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,179,727])
    ⟨p2,p2,p3,p179,p727,True.intro⟩ (by decide +kernel)

theorem p1566613 : Nat.Prime 1566613 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,3,3,43517])
    ⟨p2,p2,p3,p3,p43517,True.intro⟩ (by decide +kernel)

theorem p1569961 : Nat.Prime 1569961 :=
  prime_packet (g:=11) (width:=22) (qs:=[2,2,2,3,3,5,7,7,89])
    ⟨p2,p2,p2,p3,p3,p5,p7,p7,p89,True.intro⟩ (by decide +kernel)

theorem p1570999 : Nat.Prime 1570999 :=
  prime_packet (g:=3) (width:=22) (qs:=[2,3,11,13,1831])
    ⟨p2,p3,p11,p13,p1831,True.intro⟩ (by decide +kernel)

theorem p1571953 : Nat.Prime 1571953 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,2,2,2,3,32749])
    ⟨p2,p2,p2,p2,p3,p32749,True.intro⟩ (by decide +kernel)

theorem p1575887 : Nat.Prime 1575887 :=
  prime_packet (g:=5) (width:=22) (qs:=[2,13,60611])
    ⟨p2,p13,p60611,True.intro⟩ (by decide +kernel)

theorem p1578347 : Nat.Prime 1578347 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,7,11,37,277])
    ⟨p2,p7,p11,p37,p277,True.intro⟩ (by decide +kernel)

theorem p1580429 : Nat.Prime 1580429 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,2,395107])
    ⟨p2,p2,p395107,True.intro⟩ (by decide +kernel)

theorem p1592699 : Nat.Prime 1592699 :=
  prime_packet (g:=2) (width:=22) (qs:=[2,131,6079])
    ⟨p2,p131,p6079,True.intro⟩ (by decide +kernel)

theorem p1592869 : Nat.Prime 1592869 :=
  prime_packet (g:=7) (width:=22) (qs:=[2,2,3,132739])
    ⟨p2,p2,p3,p132739,True.intro⟩ (by decide +kernel)

theorem p1599109 : Nat.Prime 1599109 :=
  prime_packet (g:=10) (width:=22) (qs:=[2,2,3,7,19037])
    ⟨p2,p2,p3,p7,p19037,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
