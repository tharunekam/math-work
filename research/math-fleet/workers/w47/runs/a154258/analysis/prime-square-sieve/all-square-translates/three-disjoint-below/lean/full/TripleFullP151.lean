import AllSquareTriples
import TripleFullP000
import TripleFullP120
import TripleFullP002
import TripleFullP001
import TripleFullP066
import TripleFullP009
import TripleFullP056
import TripleFullP110
import TripleFullP086
import TripleFullP109
import TripleFullP092
import TripleFullP003
import TripleFullP049
import TripleFullP112
import TripleFullP141
import TripleFullP004
import TripleFullP031
import TripleFullP118
import TripleFullP138
import TripleFullP114
import TripleFullP064
import TripleFullP076
import TripleFullP099
import TripleFullP040
import TripleFullP103
import TripleFullP127
import TripleFullP024
import TripleFullP027
import TripleFullP028
import TripleFullP104
import TripleFullP135
import TripleFullP012
import TripleFullP019
import TripleFullP080
import TripleFullP082
import TripleFullP128
import TripleFullP136
import TripleFullP005
import TripleFullP068
import TripleFullP095
import TripleFullP036
import TripleFullP015
import TripleFullP046
import TripleFullP055
import TripleFullP007
import TripleFullP088
import TripleFullP134
import TripleFullP102
import TripleFullP011
import TripleFullP079
import TripleFullP137
import TripleFullP116
import TripleFullP060
import TripleFullP100
import TripleFullP050
import TripleFullP074
import TripleFullP034
import TripleFullP013
import TripleFullP106
import TripleFullP130
import TripleFullP108
import TripleFullP020
import TripleFullP021
import TripleFullP084
import TripleFullP089
import TripleFullP139
import TripleFullP073
import TripleFullP018
import TripleFullP081
import TripleFullP129
import TripleFullP078
import TripleFullP022
import TripleFullP025
import TripleFullP140
import TripleFullP111
import TripleFullP010
import TripleFullP096
import TripleFullP113
import TripleFullP131
import TripleFullP026
import TripleFullP038
import TripleFullP065

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240019145661 : Nat.Prime 10240019145661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,47,3631212463])
    ⟨p2,p2,p3,p5,p47,p3631212463,True.intro⟩ (by decide +kernel)

theorem p10240019145899 : Nat.Prime 10240019145899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1481,3457130029])
    ⟨p2,p1481,p3457130029,True.intro⟩ (by decide +kernel)

theorem p10240019145901 : Nat.Prime 10240019145901 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,5,5,19,797,751357])
    ⟨p2,p2,p3,p3,p5,p5,p19,p797,p751357,True.intro⟩ (by decide +kernel)

theorem p10240019146009 : Nat.Prime 10240019146009 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,3,61,7549,308851])
    ⟨p2,p2,p2,p3,p3,p61,p7549,p308851,True.intro⟩ (by decide +kernel)

theorem p10240019146051 : Nat.Prime 10240019146051 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,5,163,418814689])
    ⟨p2,p3,p5,p5,p163,p418814689,True.intro⟩ (by decide +kernel)

theorem p10240019146127 : Nat.Prime 10240019146127 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,7,11,11,11,11,7136807])
    ⟨p2,p7,p7,p11,p11,p11,p11,p7136807,True.intro⟩ (by decide +kernel)

theorem p10240019146163 : Nat.Prime 10240019146163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,1193,330131509])
    ⟨p2,p13,p1193,p330131509,True.intro⟩ (by decide +kernel)

theorem p10240019146211 : Nat.Prime 10240019146211 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,29,271,18613817])
    ⟨p2,p5,p7,p29,p271,p18613817,True.intro⟩ (by decide +kernel)

theorem p10240019146873 : Nat.Prime 10240019146873 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,3,353,2213,182059])
    ⟨p2,p2,p2,p3,p3,p353,p2213,p182059,True.intro⟩ (by decide +kernel)

theorem p10240019147317 : Nat.Prime 10240019147317 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,227,537026387])
    ⟨p2,p2,p3,p7,p227,p537026387,True.intro⟩ (by decide +kernel)

theorem p10240019147339 : Nat.Prime 10240019147339 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120009573669])
    ⟨p2,p5120009573669,True.intro⟩ (by decide +kernel)

theorem p10240019147431 : Nat.Prime 10240019147431 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,5,877,2677,48463])
    ⟨p2,p3,p3,p5,p877,p2677,p48463,True.intro⟩ (by decide +kernel)

theorem p10240019147719 : Nat.Prime 10240019147719 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,3,29,2179654991])
    ⟨p2,p3,p3,p3,p3,p29,p2179654991,True.intro⟩ (by decide +kernel)

theorem p10240019147753 : Nat.Prime 10240019147753 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280002393469])
    ⟨p2,p2,p2,p1280002393469,True.intro⟩ (by decide +kernel)

theorem p10240019148311 : Nat.Prime 10240019148311 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,7,167,875963999])
    ⟨p2,p5,p7,p167,p875963999,True.intro⟩ (by decide +kernel)

theorem p10240019148329 : Nat.Prime 10240019148329 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,637573,2007617])
    ⟨p2,p2,p2,p637573,p2007617,True.intro⟩ (by decide +kernel)

theorem p10240019148661 : Nat.Prime 10240019148661 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,7,479,50899787])
    ⟨p2,p2,p3,p5,p7,p479,p50899787,True.intro⟩ (by decide +kernel)

theorem p10240019148719 : Nat.Prime 10240019148719 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,5120009574359])
    ⟨p2,p5120009574359,True.intro⟩ (by decide +kernel)

theorem p10240019148739 : Nat.Prime 10240019148739 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,89983,18966581])
    ⟨p2,p3,p89983,p18966581,True.intro⟩ (by decide +kernel)

theorem p10240019148761 : Nat.Prime 10240019148761 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,2713,94360663])
    ⟨p2,p2,p2,p5,p2713,p94360663,True.intro⟩ (by decide +kernel)

theorem p10240019148923 : Nat.Prime 10240019148923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120009574461])
    ⟨p2,p5120009574461,True.intro⟩ (by decide +kernel)

theorem p10240019149117 : Nat.Prime 10240019149117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,43,19844998351])
    ⟨p2,p2,p3,p43,p19844998351,True.intro⟩ (by decide +kernel)

theorem p10240019149499 : Nat.Prime 10240019149499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120009574749])
    ⟨p2,p5120009574749,True.intro⟩ (by decide +kernel)

theorem p10240019150719 : Nat.Prime 10240019150719 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,7,233,28297,36979])
    ⟨p2,p3,p7,p233,p28297,p36979,True.intro⟩ (by decide +kernel)

theorem p10240019151023 : Nat.Prime 10240019151023 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,39799,128646689])
    ⟨p2,p39799,p128646689,True.intro⟩ (by decide +kernel)

theorem p10240019151091 : Nat.Prime 10240019151091 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,341333971703])
    ⟨p2,p3,p5,p341333971703,True.intro⟩ (by decide +kernel)

theorem p10240019152217 : Nat.Prime 10240019152217 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,103,211,787,10691])
    ⟨p2,p2,p2,p7,p103,p211,p787,p10691,True.intro⟩ (by decide +kernel)

theorem p10240019152633 : Nat.Prime 10240019152633 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,3,3,31,107,751,19031])
    ⟨p2,p2,p2,p3,p3,p3,p31,p107,p751,p19031,True.intro⟩ (by decide +kernel)

theorem p10240019153369 : Nat.Prime 10240019153369 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,47,7673,3549341])
    ⟨p2,p2,p2,p47,p7673,p3549341,True.intro⟩ (by decide +kernel)

theorem p10240019153411 : Nat.Prime 10240019153411 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024001915341])
    ⟨p2,p5,p1024001915341,True.intro⟩ (by decide +kernel)

theorem p10240019153629 : Nat.Prime 10240019153629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,11,1637,4308097])
    ⟨p2,p2,p3,p11,p11,p1637,p4308097,True.intro⟩ (by decide +kernel)

theorem p10240019153641 : Nat.Prime 10240019153641 :=
  prime_packet (g:=19) (width:=45) (qs:=[2,2,2,3,3,5,28444497649])
    ⟨p2,p2,p2,p3,p3,p5,p28444497649,True.intro⟩ (by decide +kernel)

theorem p10240019153783 : Nat.Prime 10240019153783 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,465455416081])
    ⟨p2,p11,p465455416081,True.intro⟩ (by decide +kernel)

theorem p10240019154091 : Nat.Prime 10240019154091 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,5,11,3739,922123])
    ⟨p2,p3,p3,p3,p5,p11,p3739,p922123,True.intro⟩ (by decide +kernel)

theorem p10240019154797 : Nat.Prime 10240019154797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,67,1409,27117833])
    ⟨p2,p2,p67,p1409,p27117833,True.intro⟩ (by decide +kernel)

theorem p10240019154809 : Nat.Prime 10240019154809 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,197,70457,92219])
    ⟨p2,p2,p2,p197,p70457,p92219,True.intro⟩ (by decide +kernel)

theorem p10240019155489 : Nat.Prime 10240019155489 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,41,227,881,13009])
    ⟨p2,p2,p2,p2,p2,p3,p41,p227,p881,p13009,True.intro⟩ (by decide +kernel)

theorem p10240019155783 : Nat.Prime 10240019155783 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,13,154267,283669])
    ⟨p2,p3,p3,p13,p154267,p283669,True.intro⟩ (by decide +kernel)

theorem p10240019156057 : Nat.Prime 10240019156057 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,37,107,449,563,1279])
    ⟨p2,p2,p2,p37,p107,p449,p563,p1279,True.intro⟩ (by decide +kernel)

theorem p10240019156699 : Nat.Prime 10240019156699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,107,5231,9147497])
    ⟨p2,p107,p5231,p9147497,True.intro⟩ (by decide +kernel)

theorem p10240019157073 : Nat.Prime 10240019157073 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,19,53,83,251,10169])
    ⟨p2,p2,p2,p2,p3,p19,p53,p83,p251,p10169,True.intro⟩ (by decide +kernel)

theorem p10240019157107 : Nat.Prime 10240019157107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222609112111])
    ⟨p2,p23,p222609112111,True.intro⟩ (by decide +kernel)

theorem p10240019157733 : Nat.Prime 10240019157733 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,13,113,82985017])
    ⟨p2,p2,p3,p7,p13,p113,p82985017,True.intro⟩ (by decide +kernel)

theorem p10240019158529 : Nat.Prime 10240019158529 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,2,769,26007851])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p769,p26007851,True.intro⟩ (by decide +kernel)

theorem p10240019158571 : Nat.Prime 10240019158571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024001915857])
    ⟨p2,p5,p1024001915857,True.intro⟩ (by decide +kernel)

theorem p10240019160401 : Nat.Prime 10240019160401 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,5,8753,2924717])
    ⟨p2,p2,p2,p2,p5,p5,p8753,p2924717,True.intro⟩ (by decide +kernel)

theorem p10240019160461 : Nat.Prime 10240019160461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,241,2124485303])
    ⟨p2,p2,p5,p241,p2124485303,True.intro⟩ (by decide +kernel)

theorem p10240019161553 : Nat.Prime 10240019161553 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640001197597])
    ⟨p2,p2,p2,p2,p640001197597,True.intro⟩ (by decide +kernel)

theorem p10240019161571 : Nat.Prime 10240019161571 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,11,73,1275220319])
    ⟨p2,p5,p11,p73,p1275220319,True.intro⟩ (by decide +kernel)

theorem p10240019161859 : Nat.Prime 10240019161859 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,71,153719,469121])
    ⟨p2,p71,p153719,p469121,True.intro⟩ (by decide +kernel)

theorem p10240019163461 : Nat.Prime 10240019163461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,79,109,59458943])
    ⟨p2,p2,p5,p79,p109,p59458943,True.intro⟩ (by decide +kernel)

theorem p10240019163511 : Nat.Prime 10240019163511 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,208283,1638799])
    ⟨p2,p3,p5,p208283,p1638799,True.intro⟩ (by decide +kernel)

theorem p10240019164747 : Nat.Prime 10240019164747 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,7,62171,186743])
    ⟨p2,p3,p3,p7,p7,p62171,p186743,True.intro⟩ (by decide +kernel)

theorem p10240019165003 : Nat.Prime 10240019165003 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,11,29,337,4329697])
    ⟨p2,p11,p11,p29,p337,p4329697,True.intro⟩ (by decide +kernel)

theorem p10240019166449 : Nat.Prime 10240019166449 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,11783,54315641])
    ⟨p2,p2,p2,p2,p11783,p54315641,True.intro⟩ (by decide +kernel)

theorem p10240019168051 : Nat.Prime 10240019168051 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,5,7,29257197623])
    ⟨p2,p5,p5,p7,p29257197623,True.intro⟩ (by decide +kernel)

theorem p10240019170937 : Nat.Prime 10240019170937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7349,174173683])
    ⟨p2,p2,p2,p7349,p174173683,True.intro⟩ (by decide +kernel)

theorem p10240019171119 : Nat.Prime 10240019171119 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,11,51717268541])
    ⟨p2,p3,p3,p11,p51717268541,True.intro⟩ (by decide +kernel)

theorem p10240019171299 : Nat.Prime 10240019171299 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,7,317,256372219])
    ⟨p2,p3,p3,p7,p317,p256372219,True.intro⟩ (by decide +kernel)

theorem p10240019171497 : Nat.Prime 10240019171497 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,3,499,285015007])
    ⟨p2,p2,p2,p3,p3,p499,p285015007,True.intro⟩ (by decide +kernel)

theorem p10240019171593 : Nat.Prime 10240019171593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,269,10889,20809])
    ⟨p2,p2,p2,p3,p7,p269,p10889,p20809,True.intro⟩ (by decide +kernel)

theorem p10240019171713 : Nat.Prime 10240019171713 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,2,3,3,11,808082321])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p11,p808082321,True.intro⟩ (by decide +kernel)

theorem p10240019171729 : Nat.Prime 10240019171729 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,31,2069,9978347])
    ⟨p2,p2,p2,p2,p31,p2069,p9978347,True.intro⟩ (by decide +kernel)

theorem p10240019171923 : Nat.Prime 10240019171923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,2111,23333,34649])
    ⟨p2,p3,p2111,p23333,p34649,True.intro⟩ (by decide +kernel)

theorem p10240019171983 : Nat.Prime 10240019171983 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,263,347,6233659])
    ⟨p2,p3,p3,p263,p347,p6233659,True.intro⟩ (by decide +kernel)

theorem p10240019172323 : Nat.Prime 10240019172323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,471061,10869101])
    ⟨p2,p471061,p10869101,True.intro⟩ (by decide +kernel)

theorem p10240019172499 : Nat.Prime 10240019172499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706669862083])
    ⟨p2,p3,p1706669862083,True.intro⟩ (by decide +kernel)

theorem p10240019172781 : Nat.Prime 10240019172781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,37,2927,1575887])
    ⟨p2,p2,p3,p5,p37,p2927,p1575887,True.intro⟩ (by decide +kernel)

theorem p10240019172973 : Nat.Prime 10240019172973 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,53,523,10261733])
    ⟨p2,p2,p3,p3,p53,p523,p10261733,True.intro⟩ (by decide +kernel)

theorem p10240019173009 : Nat.Prime 10240019173009 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,3,83,17749,48271])
    ⟨p2,p2,p2,p2,p3,p3,p83,p17749,p48271,True.intro⟩ (by decide +kernel)

theorem p10240019174009 : Nat.Prime 10240019174009 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,13,13,1931,3922309])
    ⟨p2,p2,p2,p13,p13,p1931,p3922309,True.intro⟩ (by decide +kernel)

theorem p10240019174213 : Nat.Prime 10240019174213 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,71,36056405543])
    ⟨p2,p2,p71,p36056405543,True.intro⟩ (by decide +kernel)

theorem p10240019174221 : Nat.Prime 10240019174221 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,2,3,5,11,1697,9142711])
    ⟨p2,p2,p3,p5,p11,p1697,p9142711,True.intro⟩ (by decide +kernel)

theorem p10240019174467 : Nat.Prime 10240019174467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,139,1669,2452207])
    ⟨p2,p3,p3,p139,p1669,p2452207,True.intro⟩ (by decide +kernel)

theorem p10240019174779 : Nat.Prime 10240019174779 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,37,46126212499])
    ⟨p2,p3,p37,p46126212499,True.intro⟩ (by decide +kernel)

theorem p10240019174813 : Nat.Prime 10240019174813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,199,727,1123,2251])
    ⟨p2,p2,p7,p199,p727,p1123,p2251,True.intro⟩ (by decide +kernel)

theorem p10240019175101 : Nat.Prime 10240019175101 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,5,11,13,23761,30137])
    ⟨p2,p2,p5,p5,p11,p13,p23761,p30137,True.intro⟩ (by decide +kernel)

theorem p10240019175557 : Nat.Prime 10240019175557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560004793889])
    ⟨p2,p2,p2560004793889,True.intro⟩ (by decide +kernel)

theorem p10240019175677 : Nat.Prime 10240019175677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560004793919])
    ⟨p2,p2,p2560004793919,True.intro⟩ (by decide +kernel)

theorem p10240019175973 : Nat.Prime 10240019175973 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,1889,451738979])
    ⟨p2,p2,p3,p1889,p451738979,True.intro⟩ (by decide +kernel)

theorem p10240019176957 : Nat.Prime 10240019176957 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853334931413])
    ⟨p2,p2,p3,p853334931413,True.intro⟩ (by decide +kernel)

theorem p10240019178913 : Nat.Prime 10240019178913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,3,35555622149])
    ⟨p2,p2,p2,p2,p2,p3,p3,p35555622149,True.intro⟩ (by decide +kernel)

theorem p10240019179109 : Nat.Prime 10240019179109 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560004794777])
    ⟨p2,p2,p2560004794777,True.intro⟩ (by decide +kernel)

theorem p10240019179193 : Nat.Prime 10240019179193 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,11,61,139,1777,7723])
    ⟨p2,p2,p2,p11,p61,p139,p1777,p7723,True.intro⟩ (by decide +kernel)

theorem p10240019179421 : Nat.Prime 10240019179421 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512000958971])
    ⟨p2,p2,p5,p512000958971,True.intro⟩ (by decide +kernel)

theorem p10240019179651 : Nat.Prime 10240019179651 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,5,13,53,33026993])
    ⟨p2,p3,p3,p5,p5,p13,p53,p33026993,True.intro⟩ (by decide +kernel)

theorem p10240019179721 : Nat.Prime 10240019179721 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,11,19,67,18281831])
    ⟨p2,p2,p2,p5,p11,p19,p67,p18281831,True.intro⟩ (by decide +kernel)

theorem p10240019179727 : Nat.Prime 10240019179727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,31,59,399907021])
    ⟨p2,p7,p31,p59,p399907021,True.intro⟩ (by decide +kernel)

theorem p10240019179837 : Nat.Prime 10240019179837 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,1277,668234089])
    ⟨p2,p2,p3,p1277,p668234089,True.intro⟩ (by decide +kernel)

theorem p10240019179889 : Nat.Prime 10240019179889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640001198743])
    ⟨p2,p2,p2,p2,p640001198743,True.intro⟩ (by decide +kernel)

theorem p10240019180197 : Nat.Prime 10240019180197 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,13,65641148591])
    ⟨p2,p2,p3,p13,p65641148591,True.intro⟩ (by decide +kernel)

theorem p10240019180201 : Nat.Prime 10240019180201 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,5,269,5857,32497])
    ⟨p2,p2,p2,p5,p5,p269,p5857,p32497,True.intro⟩ (by decide +kernel)

theorem p10240019180471 : Nat.Prime 10240019180471 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,5,31,33032319937])
    ⟨p2,p5,p31,p33032319937,True.intro⟩ (by decide +kernel)

theorem p10240019180801 : Nat.Prime 10240019180801 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,2,5,5,1801,888397])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p5,p5,p1801,p888397,True.intro⟩ (by decide +kernel)

theorem p10240019180861 : Nat.Prime 10240019180861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,19,139,27695189])
    ⟨p2,p2,p5,p7,p19,p139,p27695189,True.intro⟩ (by decide +kernel)

theorem p10240019181167 : Nat.Prime 10240019181167 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,89,80077,718411])
    ⟨p2,p89,p80077,p718411,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
