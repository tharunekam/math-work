import AllSquareTriples
import TripleFullP000
import TripleFullP086
import TripleFullP039
import TripleFullP082
import TripleFullP001
import TripleFullP108
import TripleFullP119
import TripleFullP105
import TripleFullP002
import TripleFullP032
import TripleFullP112
import TripleFullP109
import TripleFullP072
import TripleFullP131
import TripleFullP114
import TripleFullP136
import TripleFullP127
import TripleFullP104
import TripleFullP070
import TripleFullP077
import TripleFullP004
import TripleFullP003
import TripleFullP005
import TripleFullP123
import TripleFullP101
import TripleFullP113
import TripleFullP098
import TripleFullP116
import TripleFullP041
import TripleFullP008
import TripleFullP057
import TripleFullP036
import TripleFullP055
import TripleFullP134
import TripleFullP058
import TripleFullP122
import TripleFullP027
import TripleFullP093
import TripleFullP025
import TripleFullP133
import TripleFullP118
import TripleFullP037
import TripleFullP030
import TripleFullP034
import TripleFullP141
import TripleFullP090
import TripleFullP073
import TripleFullP083
import TripleFullP139
import TripleFullP029
import TripleFullP140
import TripleFullP033
import TripleFullP049
import TripleFullP121
import TripleFullP069
import TripleFullP107
import TripleFullP100
import TripleFullP044
import TripleFullP096
import TripleFullP071
import TripleFullP129
import TripleFullP015
import TripleFullP017
import TripleFullP142
import TripleFullP011
import TripleFullP106
import TripleFullP074
import TripleFullP075
import TripleFullP052
import TripleFullP099
import TripleFullP068
import TripleFullP130
import TripleFullP028
import TripleFullP079
import TripleFullP110
import TripleFullP137
import TripleFullP089
import TripleFullP016
import TripleFullP022
import TripleFullP043
import TripleFullP013
import TripleFullP054
import TripleFullP048
import TripleFullP091
import TripleFullP103
import TripleFullP092
import TripleFullP006
import TripleFullP076

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240517443777 : Nat.Prime 10240517443777 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,19,379,7406753])
    ⟨p2,p2,p2,p2,p2,p2,p3,p19,p379,p7406753,True.intro⟩ (by decide +kernel)

theorem p10240517450099 : Nat.Prime 10240517450099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,13,88237,4463729])
    ⟨p2,p13,p88237,p4463729,True.intro⟩ (by decide +kernel)

theorem p10240517450557 : Nat.Prime 10240517450557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,1063,267600017])
    ⟨p2,p2,p3,p3,p1063,p267600017,True.intro⟩ (by decide +kernel)

theorem p10240517452519 : Nat.Prime 10240517452519 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,197,2887906783])
    ⟨p2,p3,p3,p197,p2887906783,True.intro⟩ (by decide +kernel)

theorem p10240517453209 : Nat.Prime 10240517453209 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,7,401,152008631])
    ⟨p2,p2,p2,p3,p7,p401,p152008631,True.intro⟩ (by decide +kernel)

theorem p10240517453497 : Nat.Prime 10240517453497 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,11,419,1847,50123])
    ⟨p2,p2,p2,p3,p11,p419,p1847,p50123,True.intro⟩ (by decide +kernel)

theorem p10240517461129 : Nat.Prime 10240517461129 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,691,617493817])
    ⟨p2,p2,p2,p3,p691,p617493817,True.intro⟩ (by decide +kernel)

theorem p10240517464061 : Nat.Prime 10240517464061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,13,127,310130753])
    ⟨p2,p2,p5,p13,p127,p310130753,True.intro⟩ (by decide +kernel)

theorem p10240517468593 : Nat.Prime 10240517468593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,59,863,1396679])
    ⟨p2,p2,p2,p2,p3,p3,p59,p863,p1396679,True.intro⟩ (by decide +kernel)

theorem p10240517485697 : Nat.Prime 10240517485697 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,2,80004042857])
    ⟨p2,p2,p2,p2,p2,p2,p2,p80004042857,True.intro⟩ (by decide +kernel)

theorem p10240517485927 : Nat.Prime 10240517485927 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,7,13,893120311])
    ⟨p2,p3,p3,p7,p7,p13,p893120311,True.intro⟩ (by decide +kernel)

theorem p10240517486669 : Nat.Prime 10240517486669 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,365732767381])
    ⟨p2,p2,p7,p365732767381,True.intro⟩ (by decide +kernel)

theorem p10240517486681 : Nat.Prime 10240517486681 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,5,13,19693302859])
    ⟨p2,p2,p2,p5,p13,p19693302859,True.intro⟩ (by decide +kernel)

theorem p10240517486791 : Nat.Prime 10240517486791 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,23,41,120661217])
    ⟨p2,p3,p3,p5,p23,p41,p120661217,True.intro⟩ (by decide +kernel)

theorem p10240517487289 : Nat.Prime 10240517487289 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,11,11,757,4658321])
    ⟨p2,p2,p2,p3,p11,p11,p757,p4658321,True.intro⟩ (by decide +kernel)

theorem p10240517488277 : Nat.Prime 10240517488277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1175243,2178383])
    ⟨p2,p2,p1175243,p2178383,True.intro⟩ (by decide +kernel)

theorem p10240517490773 : Nat.Prime 10240517490773 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,379,2903,2326889])
    ⟨p2,p2,p379,p2903,p2326889,True.intro⟩ (by decide +kernel)

theorem p10240517492731 : Nat.Prime 10240517492731 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,3,5,7,1787,2579,3527])
    ⟨p2,p3,p3,p5,p7,p1787,p2579,p3527,True.intro⟩ (by decide +kernel)

theorem p10240517507497 : Nat.Prime 10240517507497 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,67,6368481037])
    ⟨p2,p2,p2,p3,p67,p6368481037,True.intro⟩ (by decide +kernel)

theorem p10240517547461 : Nat.Prime 10240517547461 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,29,257,68700641])
    ⟨p2,p2,p5,p29,p257,p68700641,True.intro⟩ (by decide +kernel)

theorem p10240517553781 : Nat.Prime 10240517553781 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,2437,70034999])
    ⟨p2,p2,p3,p5,p2437,p70034999,True.intro⟩ (by decide +kernel)

theorem p10240517553941 : Nat.Prime 10240517553941 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,5,743,689133079])
    ⟨p2,p2,p5,p743,p689133079,True.intro⟩ (by decide +kernel)

theorem p10240517554933 : Nat.Prime 10240517554933 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,41,67,44379659])
    ⟨p2,p2,p3,p7,p41,p67,p44379659,True.intro⟩ (by decide +kernel)

theorem p10240517556721 : Nat.Prime 10240517556721 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,3,3,5,11,1292994641])
    ⟨p2,p2,p2,p2,p3,p3,p5,p11,p1292994641,True.intro⟩ (by decide +kernel)

theorem p10240517566159 : Nat.Prime 10240517566159 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,43,131,271,101641])
    ⟨p2,p3,p11,p43,p131,p271,p101641,True.intro⟩ (by decide +kernel)

theorem p10240517567759 : Nat.Prime 10240517567759 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2477,6029,342863])
    ⟨p2,p2477,p6029,p342863,True.intro⟩ (by decide +kernel)

theorem p10240517571971 : Nat.Prime 10240517571971 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,7,7,70241,297533])
    ⟨p2,p5,p7,p7,p70241,p297533,True.intro⟩ (by decide +kernel)

theorem p10240517574377 : Nat.Prime 10240517574377 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,17,70327,1070683])
    ⟨p2,p2,p2,p17,p70327,p1070683,True.intro⟩ (by decide +kernel)

theorem p10240517574467 : Nat.Prime 10240517574467 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,222619947271])
    ⟨p2,p23,p222619947271,True.intro⟩ (by decide +kernel)

theorem p10240517574533 : Nat.Prime 10240517574533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,233,4079,384817])
    ⟨p2,p2,p7,p233,p4079,p384817,True.intro⟩ (by decide +kernel)

theorem p10240517574541 : Nat.Prime 10240517574541 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,3,5,11,5171978573])
    ⟨p2,p2,p3,p3,p5,p11,p5171978573,True.intro⟩ (by decide +kernel)

theorem p10240517574607 : Nat.Prime 10240517574607 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,11,35533,4366627])
    ⟨p2,p3,p11,p35533,p4366627,True.intro⟩ (by decide +kernel)

theorem p10240517574877 : Nat.Prime 10240517574877 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,19,2089,21500503])
    ⟨p2,p2,p3,p19,p2089,p21500503,True.intro⟩ (by decide +kernel)

theorem p10240517574961 : Nat.Prime 10240517574961 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,3,5,32051,1331279])
    ⟨p2,p2,p2,p2,p3,p5,p32051,p1331279,True.intro⟩ (by decide +kernel)

theorem p10240517575741 : Nat.Prime 10240517575741 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,170675292929])
    ⟨p2,p2,p3,p5,p170675292929,True.intro⟩ (by decide +kernel)

theorem p10240517578699 : Nat.Prime 10240517578699 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,11,23,2248686337])
    ⟨p2,p3,p3,p11,p23,p2248686337,True.intro⟩ (by decide +kernel)

theorem p10240517580299 : Nat.Prime 10240517580299 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,77713,65886773])
    ⟨p2,p77713,p65886773,True.intro⟩ (by decide +kernel)

theorem p10240517592143 : Nat.Prime 10240517592143 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,1931,45247,58603])
    ⟨p2,p1931,p45247,p58603,True.intro⟩ (by decide +kernel)

theorem p10240517596853 : Nat.Prime 10240517596853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560129399213])
    ⟨p2,p2,p2560129399213,True.intro⟩ (by decide +kernel)

theorem p10240517628641 : Nat.Prime 10240517628641 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,5,13,17,37,7827227])
    ⟨p2,p2,p2,p2,p2,p5,p13,p17,p37,p7827227,True.intro⟩ (by decide +kernel)

theorem p10240517629217 : Nat.Prime 10240517629217 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,7,19,199,12091139])
    ⟨p2,p2,p2,p2,p2,p7,p19,p199,p12091139,True.intro⟩ (by decide +kernel)

theorem p10240517630953 : Nat.Prime 10240517630953 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,2,2,3,3,3,3,3,3,7,17,149,167,593])
    ⟨p2,p2,p2,p3,p3,p3,p3,p3,p3,p7,p17,p149,p167,p593,True.intro⟩ (by decide +kernel)

theorem p10240517649541 : Nat.Prime 10240517649541 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,3,5,29,4001,1470971])
    ⟨p2,p2,p3,p5,p29,p4001,p1470971,True.intro⟩ (by decide +kernel)

theorem p10240517650261 : Nat.Prime 10240517650261 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,5,131,257,5069513])
    ⟨p2,p2,p3,p5,p131,p257,p5069513,True.intro⟩ (by decide +kernel)

theorem p10240517662369 : Nat.Prime 10240517662369 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,2,2,3,7,17,896403857])
    ⟨p2,p2,p2,p2,p2,p3,p7,p17,p896403857,True.intro⟩ (by decide +kernel)

theorem p10240517667257 : Nat.Prime 10240517667257 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1280064708407])
    ⟨p2,p2,p2,p1280064708407,True.intro⟩ (by decide +kernel)

theorem p10240517670281 : Nat.Prime 10240517670281 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,50377,5081941])
    ⟨p2,p2,p2,p5,p50377,p5081941,True.intro⟩ (by decide +kernel)

theorem p10240517743439 : Nat.Prime 10240517743439 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,41957,122035867])
    ⟨p2,p41957,p122035867,True.intro⟩ (by decide +kernel)

theorem p10240517743879 : Nat.Prime 10240517743879 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706752957313])
    ⟨p2,p3,p1706752957313,True.intro⟩ (by decide +kernel)

theorem p10240517747683 : Nat.Prime 10240517747683 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,53,56951,188483])
    ⟨p2,p3,p3,p53,p56951,p188483,True.intro⟩ (by decide +kernel)

theorem p10240517753227 : Nat.Prime 10240517753227 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,131,4342882847])
    ⟨p2,p3,p3,p131,p4342882847,True.intro⟩ (by decide +kernel)

theorem p10240517763019 : Nat.Prime 10240517763019 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,31,127,139,1039607])
    ⟨p2,p3,p3,p31,p127,p139,p1039607,True.intro⟩ (by decide +kernel)

theorem p10240517770667 : Nat.Prime 10240517770667 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,43,601,198129431])
    ⟨p2,p43,p601,p198129431,True.intro⟩ (by decide +kernel)

theorem p10240517773963 : Nat.Prime 10240517773963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,1429,56874703])
    ⟨p2,p3,p3,p7,p1429,p56874703,True.intro⟩ (by decide +kernel)

theorem p10240517793601 : Nat.Prime 10240517793601 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,2,2,3,3,3,3,5,5,643,122887])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p5,p5,p643,p122887,True.intro⟩ (by decide +kernel)

theorem p10240517804497 : Nat.Prime 10240517804497 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,7,31,31,31714601])
    ⟨p2,p2,p2,p2,p3,p7,p31,p31,p31714601,True.intro⟩ (by decide +kernel)

theorem p10240517804861 : Nat.Prime 10240517804861 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,7,73,787,1273199])
    ⟨p2,p2,p5,p7,p73,p787,p1273199,True.intro⟩ (by decide +kernel)

theorem p10240517822203 : Nat.Prime 10240517822203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,17,33465744517])
    ⟨p2,p3,p3,p17,p33465744517,True.intro⟩ (by decide +kernel)

theorem p10240517825203 : Nat.Prime 10240517825203 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,7,7,157,2551,86969])
    ⟨p2,p3,p7,p7,p157,p2551,p86969,True.intro⟩ (by decide +kernel)

theorem p10240517845249 : Nat.Prime 10240517845249 :=
  prime_packet (g:=14) (width:=45) (qs:=[2,2,2,2,2,2,2,2,3,59,13309,16981])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p59,p13309,p16981,True.intro⟩ (by decide +kernel)

theorem p10240517868571 : Nat.Prime 10240517868571 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,5,11,137,75503339])
    ⟨p2,p3,p3,p5,p11,p137,p75503339,True.intro⟩ (by decide +kernel)

theorem p10240517885567 : Nat.Prime 10240517885567 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120258942783])
    ⟨p2,p5120258942783,True.intro⟩ (by decide +kernel)

theorem p10240517889311 : Nat.Prime 10240517889311 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,389,9103,289193])
    ⟨p2,p5,p389,p9103,p289193,True.intro⟩ (by decide +kernel)

theorem p10240517892331 : Nat.Prime 10240517892331 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,11,59,175321313])
    ⟨p2,p3,p3,p5,p11,p59,p175321313,True.intro⟩ (by decide +kernel)

theorem p10240517897231 : Nat.Prime 10240517897231 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,5,19,31153,1730089])
    ⟨p2,p5,p19,p31153,p1730089,True.intro⟩ (by decide +kernel)

theorem p10240517899097 : Nat.Prime 10240517899097 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,757,887,1906393])
    ⟨p2,p2,p2,p757,p887,p1906393,True.intro⟩ (by decide +kernel)

theorem p10240517910067 : Nat.Prime 10240517910067 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,238939,7143049])
    ⟨p2,p3,p238939,p7143049,True.intro⟩ (by decide +kernel)

theorem p10240517914661 : Nat.Prime 10240517914661 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,11,11,2351,1799923])
    ⟨p2,p2,p5,p11,p11,p2351,p1799923,True.intro⟩ (by decide +kernel)

theorem p10240517929079 : Nat.Prime 10240517929079 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,43,2437,48861629])
    ⟨p2,p43,p2437,p48861629,True.intro⟩ (by decide +kernel)

theorem p10240517933809 : Nat.Prime 10240517933809 :=
  prime_packet (g:=23) (width:=45) (qs:=[2,2,2,2,3,43,4961491247])
    ⟨p2,p2,p2,p2,p3,p43,p4961491247,True.intro⟩ (by decide +kernel)

theorem p10240517946473 : Nat.Prime 10240517946473 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,11,17,6845266007])
    ⟨p2,p2,p2,p11,p17,p6845266007,True.intro⟩ (by decide +kernel)

theorem p10240517946541 : Nat.Prime 10240517946541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,7,17,1621,884791])
    ⟨p2,p2,p3,p5,p7,p17,p1621,p884791,True.intro⟩ (by decide +kernel)

theorem p10240517946559 : Nat.Prime 10240517946559 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,29,58853551417])
    ⟨p2,p3,p29,p58853551417,True.intro⟩ (by decide +kernel)

theorem p10240517946623 : Nat.Prime 10240517946623 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,43,38053,3129209])
    ⟨p2,p43,p38053,p3129209,True.intro⟩ (by decide +kernel)

theorem p10240517946643 : Nat.Prime 10240517946643 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,17,271,370469501])
    ⟨p2,p3,p17,p271,p370469501,True.intro⟩ (by decide +kernel)

theorem p10240517947061 : Nat.Prime 10240517947061 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512025897353])
    ⟨p2,p2,p5,p512025897353,True.intro⟩ (by decide +kernel)

theorem p10240517947607 : Nat.Prime 10240517947607 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,439,6287,1855171])
    ⟨p2,p439,p6287,p1855171,True.intro⟩ (by decide +kernel)

theorem p10240517947633 : Nat.Prime 10240517947633 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,7,2539,12003833])
    ⟨p2,p2,p2,p2,p3,p7,p2539,p12003833,True.intro⟩ (by decide +kernel)

theorem p10240517949269 : Nat.Prime 10240517949269 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560129487317])
    ⟨p2,p2,p2560129487317,True.intro⟩ (by decide +kernel)

theorem p10240517964323 : Nat.Prime 10240517964323 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,17,15401,19556633])
    ⟨p2,p17,p15401,p19556633,True.intro⟩ (by decide +kernel)

theorem p10240517967349 : Nat.Prime 10240517967349 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,17,43,43,139,173,1129])
    ⟨p2,p2,p3,p17,p43,p43,p139,p173,p1129,True.intro⟩ (by decide +kernel)

theorem p10240517967373 : Nat.Prime 10240517967373 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,7,11,107,457,25183])
    ⟨p2,p2,p3,p3,p3,p7,p11,p107,p457,p25183,True.intro⟩ (by decide +kernel)

theorem p10240517967629 : Nat.Prime 10240517967629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,23,223,317,121123])
    ⟨p2,p2,p13,p23,p223,p317,p121123,True.intro⟩ (by decide +kernel)

theorem p10240517980261 : Nat.Prime 10240517980261 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,5,19,10847,276049])
    ⟨p2,p2,p3,p3,p5,p19,p10847,p276049,True.intro⟩ (by decide +kernel)

theorem p10240518000677 : Nat.Prime 10240518000677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,177841,14395609])
    ⟨p2,p2,p177841,p14395609,True.intro⟩ (by decide +kernel)

theorem p10240518005813 : Nat.Prime 10240518005813 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560129501453])
    ⟨p2,p2,p2560129501453,True.intro⟩ (by decide +kernel)

theorem p10240518013309 : Nat.Prime 10240518013309 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,11,271,95423963])
    ⟨p2,p2,p3,p3,p11,p271,p95423963,True.intro⟩ (by decide +kernel)

theorem p10240518013727 : Nat.Prime 10240518013727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,11,13,2309,2215307])
    ⟨p2,p7,p11,p13,p2309,p2215307,True.intro⟩ (by decide +kernel)

theorem p10240518016919 : Nat.Prime 10240518016919 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,7,37,2753,7181017])
    ⟨p2,p7,p37,p2753,p7181017,True.intro⟩ (by decide +kernel)

theorem p10240518023579 : Nat.Prime 10240518023579 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,113,739,829,1999])
    ⟨p2,p37,p113,p739,p829,p1999,True.intro⟩ (by decide +kernel)

theorem p10240518027721 : Nat.Prime 10240518027721 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,5,43,107,18547631])
    ⟨p2,p2,p2,p3,p5,p43,p107,p18547631,True.intro⟩ (by decide +kernel)

theorem p10240518033313 : Nat.Prime 10240518033313 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,7,67,6067,37489])
    ⟨p2,p2,p2,p2,p2,p3,p7,p67,p6067,p37489,True.intro⟩ (by decide +kernel)

theorem p10240518034441 : Nat.Prime 10240518034441 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,3,3,5,4651,2038693])
    ⟨p2,p2,p2,p3,p3,p3,p5,p4651,p2038693,True.intro⟩ (by decide +kernel)

theorem p10240518034463 : Nat.Prime 10240518034463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120259017231])
    ⟨p2,p5120259017231,True.intro⟩ (by decide +kernel)

theorem p10240518034469 : Nat.Prime 10240518034469 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,41,101,618239437])
    ⟨p2,p2,p41,p101,p618239437,True.intro⟩ (by decide +kernel)

theorem p10240518034693 : Nat.Prime 10240518034693 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,3,11,11,433,2081,2609])
    ⟨p2,p2,p3,p3,p11,p11,p433,p2081,p2609,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
