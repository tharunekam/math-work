import AllSquareTriples
import TripleFullP000
import TripleFullP002
import TripleFullP080
import TripleFullP119
import TripleFullP027
import TripleFullP019
import TripleFullP040
import TripleFullP001
import TripleFullP003
import TripleFullP141
import TripleFullP062
import TripleFullP079
import TripleFullP041
import TripleFullP006
import TripleFullP052
import TripleFullP122
import TripleFullP131
import TripleFullP043
import TripleFullP015
import TripleFullP085
import TripleFullP014
import TripleFullP072
import TripleFullP020
import TripleFullP084
import TripleFullP114
import TripleFullP088
import TripleFullP005
import TripleFullP090
import TripleFullP138
import TripleFullP140
import TripleFullP091
import TripleFullP104
import TripleFullP115
import TripleFullP039
import TripleFullP048
import TripleFullP105
import TripleFullP128
import TripleFullP086
import TripleFullP026
import TripleFullP087
import TripleFullP083
import TripleFullP106
import TripleFullP093
import TripleFullP116
import TripleFullP004
import TripleFullP016
import TripleFullP033
import TripleFullP011
import TripleFullP036
import TripleFullP038
import TripleFullP007
import TripleFullP018
import TripleFullP112
import TripleFullP017
import TripleFullP023
import TripleFullP129
import TripleFullP103
import TripleFullP125
import TripleFullP092
import TripleFullP061
import TripleFullP110
import TripleFullP008
import TripleFullP054
import TripleFullP045
import TripleFullP126
import TripleFullP133
import TripleFullP139
import TripleFullP099
import TripleFullP101
import TripleFullP025
import TripleFullP034
import TripleFullP081
import TripleFullP009
import TripleFullP134
import TripleFullP124
import TripleFullP035
import TripleFullP109
import TripleFullP095
import TripleFullP118

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240172198647 : Nat.Prime 10240172198647 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,23,1723,3312833])
    ⟨p2,p3,p13,p23,p1723,p3312833,True.intro⟩ (by decide +kernel)

theorem p10240172198681 : Nat.Prime 10240172198681 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,103,2485478689])
    ⟨p2,p2,p2,p5,p103,p2485478689,True.intro⟩ (by decide +kernel)

theorem p10240172202833 : Nat.Prime 10240172202833 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,11,13,13,19,23,23,34253])
    ⟨p2,p2,p2,p2,p11,p13,p13,p19,p23,p23,p34253,True.intro⟩ (by decide +kernel)

theorem p10240172205391 : Nat.Prime 10240172205391 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,47,2420844493])
    ⟨p2,p3,p3,p5,p47,p2420844493,True.intro⟩ (by decide +kernel)

theorem p10240172216369 : Nat.Prime 10240172216369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,373,18797,91283])
    ⟨p2,p2,p2,p2,p373,p18797,p91283,True.intro⟩ (by decide +kernel)

theorem p10240172216371 : Nat.Prime 10240172216371 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,251,431,523,2011])
    ⟨p2,p3,p3,p5,p251,p431,p523,p2011,True.intro⟩ (by decide +kernel)

theorem p10240172227283 : Nat.Prime 10240172227283 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120086113641])
    ⟨p2,p5120086113641,True.intro⟩ (by decide +kernel)

theorem p10240172265823 : Nat.Prime 10240172265823 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,545023,3131419])
    ⟨p2,p3,p545023,p3131419,True.intro⟩ (by decide +kernel)

theorem p10240172285513 : Nat.Prime 10240172285513 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,13,569,1777,97381])
    ⟨p2,p2,p2,p13,p569,p1777,p97381,True.intro⟩ (by decide +kernel)

theorem p10240172286301 : Nat.Prime 10240172286301 :=
  prime_packet (g:=18) (width:=45) (qs:=[2,2,3,3,5,5,11,4273,242069])
    ⟨p2,p2,p3,p3,p5,p5,p11,p4273,p242069,True.intro⟩ (by decide +kernel)

theorem p10240172286497 : Nat.Prime 10240172286497 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,59,5423820067])
    ⟨p2,p2,p2,p2,p2,p59,p5423820067,True.intro⟩ (by decide +kernel)

theorem p10240172290681 : Nat.Prime 10240172290681 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,5,85334769089])
    ⟨p2,p2,p2,p3,p5,p85334769089,True.intro⟩ (by decide +kernel)

theorem p10240172294501 : Nat.Prime 10240172294501 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,5,5,5,101,1693,119773])
    ⟨p2,p2,p5,p5,p5,p101,p1693,p119773,True.intro⟩ (by decide +kernel)

theorem p10240172294797 : Nat.Prime 10240172294797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,13907,6817891])
    ⟨p2,p2,p3,p3,p3,p13907,p6817891,True.intro⟩ (by decide +kernel)

theorem p10240172298593 : Nat.Prime 10240172298593 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,19,12527,1344487])
    ⟨p2,p2,p2,p2,p2,p19,p12527,p1344487,True.intro⟩ (by decide +kernel)

theorem p10240172304211 : Nat.Prime 10240172304211 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,20929,5436461])
    ⟨p2,p3,p3,p5,p20929,p5436461,True.intro⟩ (by decide +kernel)

theorem p10240172306081 : Nat.Prime 10240172306081 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,73,876727081])
    ⟨p2,p2,p2,p2,p2,p5,p73,p876727081,True.intro⟩ (by decide +kernel)

theorem p10240172307067 : Nat.Prime 10240172307067 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,13,19,751,9200663])
    ⟨p2,p3,p13,p19,p751,p9200663,True.intro⟩ (by decide +kernel)

theorem p10240172307227 : Nat.Prime 10240172307227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,101,4001,12670313])
    ⟨p2,p101,p4001,p12670313,True.intro⟩ (by decide +kernel)

theorem p10240172312141 : Nat.Prime 10240172312141 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,229,1609,1389587])
    ⟨p2,p2,p5,p229,p1609,p1389587,True.intro⟩ (by decide +kernel)

theorem p10240172320051 : Nat.Prime 10240172320051 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,5,17,383,3494999])
    ⟨p2,p3,p3,p5,p5,p17,p383,p3494999,True.intro⟩ (by decide +kernel)

theorem p10240172333033 : Nat.Prime 10240172333033 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280021541629])
    ⟨p2,p2,p2,p1280021541629,True.intro⟩ (by decide +kernel)

theorem p10240172335829 : Nat.Prime 10240172335829 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560043083957])
    ⟨p2,p2,p2560043083957,True.intro⟩ (by decide +kernel)

theorem p10240172340623 : Nat.Prime 10240172340623 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,163,293,15315247])
    ⟨p2,p7,p163,p293,p15315247,True.intro⟩ (by decide +kernel)

theorem p10240172340641 : Nat.Prime 10240172340641 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,11,53,109778863])
    ⟨p2,p2,p2,p2,p2,p5,p11,p53,p109778863,True.intro⟩ (by decide +kernel)

theorem p10240172340709 : Nat.Prime 10240172340709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,757,1127275687])
    ⟨p2,p2,p3,p757,p1127275687,True.intro⟩ (by decide +kernel)

theorem p10240172340743 : Nat.Prime 10240172340743 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,359,83383,171043])
    ⟨p2,p359,p83383,p171043,True.intro⟩ (by decide +kernel)

theorem p10240172341013 : Nat.Prime 10240172341013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,59,281,154414807])
    ⟨p2,p2,p59,p281,p154414807,True.intro⟩ (by decide +kernel)

theorem p10240172341141 : Nat.Prime 10240172341141 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,3,5,7,24381362717])
    ⟨p2,p2,p3,p5,p7,p24381362717,True.intro⟩ (by decide +kernel)

theorem p10240172341937 : Nat.Prime 10240172341937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,23,27826555277])
    ⟨p2,p2,p2,p2,p23,p27826555277,True.intro⟩ (by decide +kernel)

theorem p10240172343581 : Nat.Prime 10240172343581 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,89,5752905811])
    ⟨p2,p2,p5,p89,p5752905811,True.intro⟩ (by decide +kernel)

theorem p10240172358509 : Nat.Prime 10240172358509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,499,661,7761493])
    ⟨p2,p2,p499,p661,p7761493,True.intro⟩ (by decide +kernel)

theorem p10240172369447 : Nat.Prime 10240172369447 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,33577,152487899])
    ⟨p2,p33577,p152487899,True.intro⟩ (by decide +kernel)

theorem p10240172372471 : Nat.Prime 10240172372471 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,1024017237247])
    ⟨p2,p5,p1024017237247,True.intro⟩ (by decide +kernel)

theorem p10240172374429 : Nat.Prime 10240172374429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,139,229,8936233])
    ⟨p2,p2,p3,p3,p139,p229,p8936233,True.intro⟩ (by decide +kernel)

theorem p10240172386001 : Nat.Prime 10240172386001 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,5,5,1033,4956521])
    ⟨p2,p2,p2,p2,p5,p5,p5,p1033,p4956521,True.intro⟩ (by decide +kernel)

theorem p10240172394091 : Nat.Prime 10240172394091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,5,1861,183417023])
    ⟨p2,p3,p5,p1861,p183417023,True.intro⟩ (by decide +kernel)

theorem p10240172395081 : Nat.Prime 10240172395081 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,3911,21819169])
    ⟨p2,p2,p2,p3,p5,p3911,p21819169,True.intro⟩ (by decide +kernel)

theorem p10240172404877 : Nat.Prime 10240172404877 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,37,53,1305478379])
    ⟨p2,p2,p37,p53,p1305478379,True.intro⟩ (by decide +kernel)

theorem p10240172407453 : Nat.Prime 10240172407453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,13,137,163,883,3329])
    ⟨p2,p2,p3,p13,p137,p163,p883,p3329,True.intro⟩ (by decide +kernel)

theorem p10240172408309 : Nat.Prime 10240172408309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3109,14549,56597])
    ⟨p2,p2,p3109,p14549,p56597,True.intro⟩ (by decide +kernel)

theorem p10240172410477 : Nat.Prime 10240172410477 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,23,1223,1423,21319])
    ⟨p2,p2,p3,p23,p1223,p1423,p21319,True.intro⟩ (by decide +kernel)

theorem p10240172415373 : Nat.Prime 10240172415373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853347701281])
    ⟨p2,p2,p3,p853347701281,True.intro⟩ (by decide +kernel)

theorem p10240172425837 : Nat.Prime 10240172425837 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,431,9497,69493])
    ⟨p2,p2,p3,p3,p431,p9497,p69493,True.intro⟩ (by decide +kernel)

theorem p10240172425981 : Nat.Prime 10240172425981 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,3,5,7,80627,100799])
    ⟨p2,p2,p3,p3,p5,p7,p80627,p100799,True.intro⟩ (by decide +kernel)

theorem p10240172427731 : Nat.Prime 10240172427731 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,7,7,7,31,5437,17713])
    ⟨p2,p5,p7,p7,p7,p31,p5437,p17713,True.intro⟩ (by decide +kernel)

theorem p10240172428193 : Nat.Prime 10240172428193 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,7,83,550783801])
    ⟨p2,p2,p2,p2,p2,p7,p83,p550783801,True.intro⟩ (by decide +kernel)

theorem p10240172428429 : Nat.Prime 10240172428429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,73,127,1873,16381])
    ⟨p2,p2,p3,p3,p73,p127,p1873,p16381,True.intro⟩ (by decide +kernel)

theorem p10240172428463 : Nat.Prime 10240172428463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,23,1999,111361903])
    ⟨p2,p23,p1999,p111361903,True.intro⟩ (by decide +kernel)

theorem p10240172428481 : Nat.Prime 10240172428481 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,5,32000538839])
    ⟨p2,p2,p2,p2,p2,p2,p5,p32000538839,True.intro⟩ (by decide +kernel)

theorem p10240172429387 : Nat.Prime 10240172429387 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,317,607,1033,25759])
    ⟨p2,p317,p607,p1033,p25759,True.intro⟩ (by decide +kernel)

theorem p10240172429699 : Nat.Prime 10240172429699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,127,40315639487])
    ⟨p2,p127,p40315639487,True.intro⟩ (by decide +kernel)

theorem p10240172429827 : Nat.Prime 10240172429827 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,18217,93686963])
    ⟨p2,p3,p18217,p93686963,True.intro⟩ (by decide +kernel)

theorem p10240172430217 : Nat.Prime 10240172430217 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,41,10406679299])
    ⟨p2,p2,p2,p3,p41,p10406679299,True.intro⟩ (by decide +kernel)

theorem p10240172432263 : Nat.Prime 10240172432263 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,2029,15959,17569])
    ⟨p2,p3,p3,p2029,p15959,p17569,True.intro⟩ (by decide +kernel)

theorem p10240172432801 : Nat.Prime 10240172432801 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,5,733,17462777])
    ⟨p2,p2,p2,p2,p2,p5,p5,p733,p17462777,True.intro⟩ (by decide +kernel)

theorem p10240172433251 : Nat.Prime 10240172433251 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,5,29,41,71,485207])
    ⟨p2,p5,p5,p5,p29,p41,p71,p485207,True.intro⟩ (by decide +kernel)

theorem p10240172436181 : Nat.Prime 10240172436181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,431,395985013])
    ⟨p2,p2,p3,p5,p431,p395985013,True.intro⟩ (by decide +kernel)

theorem p10240172439529 : Nat.Prime 10240172439529 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,271,5903,266719])
    ⟨p2,p2,p2,p3,p271,p5903,p266719,True.intro⟩ (by decide +kernel)

theorem p10240172440013 : Nat.Prime 10240172440013 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,136193,18797171])
    ⟨p2,p2,p136193,p18797171,True.intro⟩ (by decide +kernel)

theorem p10240172442601 : Nat.Prime 10240172442601 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,5,17066954071])
    ⟨p2,p2,p2,p3,p5,p5,p17066954071,True.intro⟩ (by decide +kernel)

theorem p10240172445197 : Nat.Prime 10240172445197 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,134739111121])
    ⟨p2,p2,p19,p134739111121,True.intro⟩ (by decide +kernel)

theorem p10240172446331 : Nat.Prime 10240172446331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,31,1997,16541219])
    ⟨p2,p5,p31,p1997,p16541219,True.intro⟩ (by decide +kernel)

theorem p10240172447119 : Nat.Prime 10240172447119 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706695407853])
    ⟨p2,p3,p1706695407853,True.intro⟩ (by decide +kernel)

theorem p10240172448433 : Nat.Prime 10240172448433 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,4363,48896843])
    ⟨p2,p2,p2,p2,p3,p4363,p48896843,True.intro⟩ (by decide +kernel)

theorem p10240172449453 : Nat.Prime 10240172449453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,3,3,3,11,19,73,337,683])
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p11,p19,p73,p337,p683,True.intro⟩ (by decide +kernel)

theorem p10240172458429 : Nat.Prime 10240172458429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,77577064079])
    ⟨p2,p2,p3,p11,p77577064079,True.intro⟩ (by decide +kernel)

theorem p10240172461741 : Nat.Prime 10240172461741 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,13,13,5897,171253])
    ⟨p2,p2,p3,p5,p13,p13,p5897,p171253,True.intro⟩ (by decide +kernel)

theorem p10240172462183 : Nat.Prime 10240172462183 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,19,307,67521479])
    ⟨p2,p13,p19,p307,p67521479,True.intro⟩ (by decide +kernel)

theorem p10240172462207 : Nat.Prime 10240172462207 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2609,31973,61379])
    ⟨p2,p2609,p31973,p61379,True.intro⟩ (by decide +kernel)

theorem p10240172463571 : Nat.Prime 10240172463571 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,7,227,1549,138679])
    ⟨p2,p3,p5,p7,p227,p1549,p138679,True.intro⟩ (by decide +kernel)

theorem p10240172473129 : Nat.Prime 10240172473129 :=
  prime_packet (g:=38) (width:=45) (qs:=[2,2,2,3,13,23,353,4042501])
    ⟨p2,p2,p2,p3,p13,p23,p353,p4042501,True.intro⟩ (by decide +kernel)

theorem p10240172474933 : Nat.Prime 10240172474933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560043118733])
    ⟨p2,p2,p2560043118733,True.intro⟩ (by decide +kernel)

theorem p10240172475077 : Nat.Prime 10240172475077 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,43,47,307,577,7151])
    ⟨p2,p2,p43,p47,p307,p577,p7151,True.intro⟩ (by decide +kernel)

theorem p10240172475671 : Nat.Prime 10240172475671 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,5,1024017247567])
    ⟨p2,p5,p1024017247567,True.intro⟩ (by decide +kernel)

theorem p10240172476763 : Nat.Prime 10240172476763 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222612445147])
    ⟨p2,p23,p222612445147,True.intro⟩ (by decide +kernel)

theorem p10240172480389 : Nat.Prime 10240172480389 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,281,1049,2894971])
    ⟨p2,p2,p3,p281,p1049,p2894971,True.intro⟩ (by decide +kernel)

theorem p10240172482543 : Nat.Prime 10240172482543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,173,9865291409])
    ⟨p2,p3,p173,p9865291409,True.intro⟩ (by decide +kernel)

theorem p10240172482777 : Nat.Prime 10240172482777 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,89,107,661,67783])
    ⟨p2,p2,p2,p3,p89,p107,p661,p67783,True.intro⟩ (by decide +kernel)

theorem p10240172482951 : Nat.Prime 10240172482951 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,5,71,320506181])
    ⟨p2,p3,p3,p5,p5,p71,p320506181,True.intro⟩ (by decide +kernel)

theorem p10240172483059 : Nat.Prime 10240172483059 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,307,491,539159])
    ⟨p2,p3,p3,p7,p307,p491,p539159,True.intro⟩ (by decide +kernel)

theorem p10240172485021 : Nat.Prime 10240172485021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,19,103,29069927])
    ⟨p2,p2,p3,p3,p5,p19,p103,p29069927,True.intro⟩ (by decide +kernel)

theorem p10240172485997 : Nat.Prime 10240172485997 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,101,25346961599])
    ⟨p2,p2,p101,p25346961599,True.intro⟩ (by decide +kernel)

theorem p10240172489851 : Nat.Prime 10240172489851 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,5,68267816599])
    ⟨p2,p3,p5,p5,p68267816599,True.intro⟩ (by decide +kernel)

theorem p10240172490487 : Nat.Prime 10240172490487 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,41,431,96581711])
    ⟨p2,p3,p41,p431,p96581711,True.intro⟩ (by decide +kernel)

theorem p10240172490859 : Nat.Prime 10240172490859 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,61,27978613363])
    ⟨p2,p3,p61,p27978613363,True.intro⟩ (by decide +kernel)

theorem p10240172494301 : Nat.Prime 10240172494301 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,5,7,17,241,1063,3359])
    ⟨p2,p2,p5,p5,p7,p17,p241,p1063,p3359,True.intro⟩ (by decide +kernel)

theorem p10240172500189 : Nat.Prime 10240172500189 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,37,43,43,173,72101])
    ⟨p2,p2,p3,p37,p43,p43,p173,p72101,True.intro⟩ (by decide +kernel)

theorem p10240172500469 : Nat.Prime 10240172500469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560043125117])
    ⟨p2,p2,p2560043125117,True.intro⟩ (by decide +kernel)

theorem p10240172502503 : Nat.Prime 10240172502503 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,29,31,53,193,556781])
    ⟨p2,p29,p31,p53,p193,p556781,True.intro⟩ (by decide +kernel)

theorem p10240172504027 : Nat.Prime 10240172504027 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,271,5717,3304759])
    ⟨p2,p271,p5717,p3304759,True.intro⟩ (by decide +kernel)

theorem p10240172505247 : Nat.Prime 10240172505247 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,41,107,389034743])
    ⟨p2,p3,p41,p107,p389034743,True.intro⟩ (by decide +kernel)

theorem p10240172515861 : Nat.Prime 10240172515861 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,7,24381363133])
    ⟨p2,p2,p3,p5,p7,p24381363133,True.intro⟩ (by decide +kernel)

theorem p10240172529283 : Nat.Prime 10240172529283 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,281,2024549729])
    ⟨p2,p3,p3,p281,p2024549729,True.intro⟩ (by decide +kernel)

theorem p10240172535169 : Nat.Prime 10240172535169 :=
  prime_packet (g:=31) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3,17,522884627])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p17,p522884627,True.intro⟩ (by decide +kernel)

theorem p10240172535779 : Nat.Prime 10240172535779 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120086267889])
    ⟨p2,p5120086267889,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
