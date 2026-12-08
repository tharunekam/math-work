import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP058
import TripleFullP036
import TripleFullP006
import TripleFullP027
import TripleFullP059
import TripleFullP094
import TripleFullP008
import TripleFullP078
import TripleFullP034
import TripleFullP028
import TripleFullP021
import TripleFullP047
import TripleFullP069
import TripleFullP003
import TripleFullP043
import TripleFullP002
import TripleFullP016
import TripleFullP009
import TripleFullP020
import TripleFullP030
import TripleFullP067
import TripleFullP049
import TripleFullP013
import TripleFullP050
import TripleFullP068
import TripleFullP025
import TripleFullP046
import TripleFullP023
import TripleFullP005
import TripleFullP087
import TripleFullP048
import TripleFullP031
import TripleFullP012
import TripleFullP041
import TripleFullP082
import TripleFullP090
import TripleFullP061
import TripleFullP022
import TripleFullP081
import TripleFullP057
import TripleFullP060
import TripleFullP083
import TripleFullP055
import TripleFullP024
import TripleFullP015
import TripleFullP054
import TripleFullP037
import TripleFullP095
import TripleFullP011
import TripleFullP007
import TripleFullP039
import TripleFullP026
import TripleFullP018
import TripleFullP017
import TripleFullP010

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p46738957 : Nat.Prime 46738957 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,11,401,883])
    ⟨p2,p2,p3,p11,p401,p883,True.intro⟩ (by decide +kernel)

theorem p46767143 : Nat.Prime 46767143 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,23,41,137,181])
    ⟨p2,p23,p41,p137,p181,True.intro⟩ (by decide +kernel)

theorem p46836899 : Nat.Prime 46836899 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,61,383909])
    ⟨p2,p61,p383909,True.intro⟩ (by decide +kernel)

theorem p46843481 : Nat.Prime 46843481 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,5,31,37,1021])
    ⟨p2,p2,p2,p5,p31,p37,p1021,True.intro⟩ (by decide +kernel)

theorem p46853771 : Nat.Prime 46853771 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,5,67,69931])
    ⟨p2,p5,p67,p69931,True.intro⟩ (by decide +kernel)

theorem p46878497 : Nat.Prime 46878497 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,7,7,7,4271])
    ⟨p2,p2,p2,p2,p2,p7,p7,p7,p4271,True.intro⟩ (by decide +kernel)

theorem p47221943 : Nat.Prime 47221943 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,647,36493])
    ⟨p2,p647,p36493,True.intro⟩ (by decide +kernel)

theorem p47378743 : Nat.Prime 47378743 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,19,415603])
    ⟨p2,p3,p19,p415603,True.intro⟩ (by decide +kernel)

theorem p47415587 : Nat.Prime 47415587 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,59,401827])
    ⟨p2,p59,p401827,True.intro⟩ (by decide +kernel)

theorem p47442743 : Nat.Prime 47442743 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,23721371])
    ⟨p2,p23721371,True.intro⟩ (by decide +kernel)

theorem p47585509 : Nat.Prime 47585509 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,3,617,6427])
    ⟨p2,p2,p3,p617,p6427,True.intro⟩ (by decide +kernel)

theorem p47620207 : Nat.Prime 47620207 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,3,2645567])
    ⟨p2,p3,p3,p2645567,True.intro⟩ (by decide +kernel)

theorem p47653807 : Nat.Prime 47653807 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,137,57973])
    ⟨p2,p3,p137,p57973,True.intro⟩ (by decide +kernel)

theorem p47698099 : Nat.Prime 47698099 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,7,29,39161])
    ⟨p2,p3,p7,p29,p39161,True.intro⟩ (by decide +kernel)

theorem p47768509 : Nat.Prime 47768509 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,3,3,3,19,23279])
    ⟨p2,p2,p3,p3,p3,p19,p23279,True.intro⟩ (by decide +kernel)

theorem p47808209 : Nat.Prime 47808209 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,7,426859])
    ⟨p2,p2,p2,p2,p7,p426859,True.intro⟩ (by decide +kernel)

theorem p47918609 : Nat.Prime 47918609 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,19,157627])
    ⟨p2,p2,p2,p2,p19,p157627,True.intro⟩ (by decide +kernel)

theorem p47969809 : Nat.Prime 47969809 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,2,2,3,999371])
    ⟨p2,p2,p2,p2,p3,p999371,True.intro⟩ (by decide +kernel)

theorem p48082049 : Nat.Prime 48082049 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,2,2,7,103,521])
    ⟨p2,p2,p2,p2,p2,p2,p2,p7,p103,p521,True.intro⟩ (by decide +kernel)

theorem p48149071 : Nat.Prime 48149071 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,5,811,1979])
    ⟨p2,p3,p5,p811,p1979,True.intro⟩ (by decide +kernel)

theorem p48280283 : Nat.Prime 48280283 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,24140141])
    ⟨p2,p24140141,True.intro⟩ (by decide +kernel)

theorem p48375707 : Nat.Prime 48375707 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,199,121547])
    ⟨p2,p199,p121547,True.intro⟩ (by decide +kernel)

theorem p48488221 : Nat.Prime 48488221 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,3,3,3,5,11,907])
    ⟨p2,p2,p3,p3,p3,p3,p3,p5,p11,p907,True.intro⟩ (by decide +kernel)

theorem p48570661 : Nat.Prime 48570661 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,5,151,1787])
    ⟨p2,p2,p3,p3,p5,p151,p1787,True.intro⟩ (by decide +kernel)

theorem p48689621 : Nat.Prime 48689621 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,7,23,15121])
    ⟨p2,p2,p5,p7,p23,p15121,True.intro⟩ (by decide +kernel)

theorem p48776561 : Nat.Prime 48776561 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,5,7,7,23,541])
    ⟨p2,p2,p2,p2,p5,p7,p7,p23,p541,True.intro⟩ (by decide +kernel)

theorem p48854363 : Nat.Prime 48854363 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,17,191,7523])
    ⟨p2,p17,p191,p7523,True.intro⟩ (by decide +kernel)

theorem p48861629 : Nat.Prime 48861629 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,599,20393])
    ⟨p2,p2,p599,p20393,True.intro⟩ (by decide +kernel)

theorem p48866977 : Nat.Prime 48866977 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,2,2,2,3,3,3,3,17,1109])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p17,p1109,True.intro⟩ (by decide +kernel)

theorem p48896843 : Nat.Prime 48896843 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,19,29,44371])
    ⟨p2,p19,p29,p44371,True.intro⟩ (by decide +kernel)

theorem p49013273 : Nat.Prime 49013273 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,2,7,11,251,317])
    ⟨p2,p2,p2,p7,p11,p251,p317,True.intro⟩ (by decide +kernel)

theorem p49184987 : Nat.Prime 49184987 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,29,848017])
    ⟨p2,p29,p848017,True.intro⟩ (by decide +kernel)

theorem p49223047 : Nat.Prime 49223047 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,3,43,190787])
    ⟨p2,p3,p43,p190787,True.intro⟩ (by decide +kernel)

theorem p49258493 : Nat.Prime 49258493 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,1087,11329])
    ⟨p2,p2,p1087,p11329,True.intro⟩ (by decide +kernel)

theorem p49272527 : Nat.Prime 49272527 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,24636263])
    ⟨p2,p24636263,True.intro⟩ (by decide +kernel)

theorem p49299599 : Nat.Prime 49299599 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,24649799])
    ⟨p2,p24649799,True.intro⟩ (by decide +kernel)

theorem p49340713 : Nat.Prime 49340713 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,2,2,3,41,41,1223])
    ⟨p2,p2,p2,p3,p41,p41,p1223,True.intro⟩ (by decide +kernel)

theorem p49344809 : Nat.Prime 49344809 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,31,198971])
    ⟨p2,p2,p2,p31,p198971,True.intro⟩ (by decide +kernel)

theorem p49396649 : Nat.Prime 49396649 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,7,882083])
    ⟨p2,p2,p2,p7,p882083,True.intro⟩ (by decide +kernel)

theorem p49400411 : Nat.Prime 49400411 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,5,163,30307])
    ⟨p2,p5,p163,p30307,True.intro⟩ (by decide +kernel)

theorem p49463957 : Nat.Prime 49463957 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,67,184567])
    ⟨p2,p2,p67,p184567,True.intro⟩ (by decide +kernel)

theorem p49474421 : Nat.Prime 49474421 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,17,145513])
    ⟨p2,p2,p5,p17,p145513,True.intro⟩ (by decide +kernel)

theorem p49556359 : Nat.Prime 49556359 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,3,2753131])
    ⟨p2,p3,p3,p2753131,True.intro⟩ (by decide +kernel)

theorem p49618841 : Nat.Prime 49618841 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,5,47,26393])
    ⟨p2,p2,p2,p5,p47,p26393,True.intro⟩ (by decide +kernel)

theorem p49708019 : Nat.Prime 49708019 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3709,6701])
    ⟨p2,p3709,p6701,True.intro⟩ (by decide +kernel)

theorem p49916983 : Nat.Prime 49916983 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,8319497])
    ⟨p2,p3,p8319497,True.intro⟩ (by decide +kernel)

theorem p49971301 : Nat.Prime 49971301 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,5,5,166571])
    ⟨p2,p2,p3,p5,p5,p166571,True.intro⟩ (by decide +kernel)

theorem p50068649 : Nat.Prime 50068649 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,7,19,47057])
    ⟨p2,p2,p2,p7,p19,p47057,True.intro⟩ (by decide +kernel)

theorem p50374223 : Nat.Prime 50374223 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2591,9721])
    ⟨p2,p2591,p9721,True.intro⟩ (by decide +kernel)

theorem p50479201 : Nat.Prime 50479201 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,2,2,2,2,3,3,3,3,5,5,19,41])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p5,p5,p19,p41,True.intro⟩ (by decide +kernel)

theorem p50617453 : Nat.Prime 50617453 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,41,102881])
    ⟨p2,p2,p3,p41,p102881,True.intro⟩ (by decide +kernel)

theorem p50696599 : Nat.Prime 50696599 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,19,439,1013])
    ⟨p2,p3,p19,p439,p1013,True.intro⟩ (by decide +kernel)

theorem p50781229 : Nat.Prime 50781229 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,4231769])
    ⟨p2,p2,p3,p4231769,True.intro⟩ (by decide +kernel)

theorem p50798717 : Nat.Prime 50798717 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,12699679])
    ⟨p2,p2,p12699679,True.intro⟩ (by decide +kernel)

theorem p50830937 : Nat.Prime 50830937 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,13,488759])
    ⟨p2,p2,p2,p13,p488759,True.intro⟩ (by decide +kernel)

theorem p50871419 : Nat.Prime 50871419 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,13,79,24767])
    ⟨p2,p13,p79,p24767,True.intro⟩ (by decide +kernel)

theorem p50899787 : Nat.Prime 50899787 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,7,3635699])
    ⟨p2,p7,p3635699,True.intro⟩ (by decide +kernel)

theorem p50903819 : Nat.Prime 50903819 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,7,3635987])
    ⟨p2,p7,p3635987,True.intro⟩ (by decide +kernel)

theorem p50947951 : Nat.Prime 50947951 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,5,5,339653])
    ⟨p2,p3,p5,p5,p339653,True.intro⟩ (by decide +kernel)

theorem p50998721 : Nat.Prime 50998721 :=
  prime_packet (g:=13) (width:=27) (qs:=[2,2,2,2,2,2,5,31,53,97])
    ⟨p2,p2,p2,p2,p2,p2,p5,p31,p53,p97,True.intro⟩ (by decide +kernel)

theorem p51040853 : Nat.Prime 51040853 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,12760213])
    ⟨p2,p2,p12760213,True.intro⟩ (by decide +kernel)

theorem p51059681 : Nat.Prime 51059681 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,5,7,45589])
    ⟨p2,p2,p2,p2,p2,p5,p7,p45589,True.intro⟩ (by decide +kernel)

theorem p51070301 : Nat.Prime 51070301 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,5,71,7193])
    ⟨p2,p2,p5,p5,p71,p7193,True.intro⟩ (by decide +kernel)

theorem p51322357 : Nat.Prime 51322357 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,3,3,475207])
    ⟨p2,p2,p3,p3,p3,p475207,True.intro⟩ (by decide +kernel)

theorem p51406871 : Nat.Prime 51406871 :=
  prime_packet (g:=17) (width:=27) (qs:=[2,5,5140687])
    ⟨p2,p5,p5140687,True.intro⟩ (by decide +kernel)

theorem p51519953 : Nat.Prime 51519953 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,11,292727])
    ⟨p2,p2,p2,p2,p11,p292727,True.intro⟩ (by decide +kernel)

theorem p51531433 : Nat.Prime 51531433 :=
  prime_packet (g:=5) (width:=27) (qs:=[2,2,2,3,491,4373])
    ⟨p2,p2,p2,p3,p491,p4373,True.intro⟩ (by decide +kernel)

theorem p51547973 : Nat.Prime 51547973 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,7,241,7639])
    ⟨p2,p2,p7,p241,p7639,True.intro⟩ (by decide +kernel)

theorem p51654643 : Nat.Prime 51654643 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,13,23,28793])
    ⟨p2,p3,p13,p23,p28793,True.intro⟩ (by decide +kernel)

theorem p51693211 : Nat.Prime 51693211 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,5,41,14009])
    ⟨p2,p3,p3,p5,p41,p14009,True.intro⟩ (by decide +kernel)

theorem p51706861 : Nat.Prime 51706861 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,5,17,163,311])
    ⟨p2,p2,p3,p5,p17,p163,p311,True.intro⟩ (by decide +kernel)

theorem p51768389 : Nat.Prime 51768389 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,7,19,31,43,73])
    ⟨p2,p2,p7,p19,p31,p43,p73,True.intro⟩ (by decide +kernel)

theorem p51805097 : Nat.Prime 51805097 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,7,19,181,269])
    ⟨p2,p2,p2,p7,p19,p181,p269,True.intro⟩ (by decide +kernel)

theorem p52090217 : Nat.Prime 52090217 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,23,283099])
    ⟨p2,p2,p2,p23,p283099,True.intro⟩ (by decide +kernel)

theorem p52210813 : Nat.Prime 52210813 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,3,4350901])
    ⟨p2,p2,p3,p4350901,True.intro⟩ (by decide +kernel)

theorem p52274347 : Nat.Prime 52274347 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,241,36151])
    ⟨p2,p3,p241,p36151,True.intro⟩ (by decide +kernel)

theorem p52496681 : Nat.Prime 52496681 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,2,5,17,77201])
    ⟨p2,p2,p2,p5,p17,p77201,True.intro⟩ (by decide +kernel)

theorem p52515479 : Nat.Prime 52515479 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,26257739])
    ⟨p2,p26257739,True.intro⟩ (by decide +kernel)

theorem p52541581 : Nat.Prime 52541581 :=
  prime_packet (g:=6) (width:=27) (qs:=[2,2,3,5,7,13,9623])
    ⟨p2,p2,p3,p5,p7,p13,p9623,True.intro⟩ (by decide +kernel)

theorem p52567913 : Nat.Prime 52567913 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,1249,5261])
    ⟨p2,p2,p2,p1249,p5261,True.intro⟩ (by decide +kernel)

theorem p52648951 : Nat.Prime 52648951 :=
  prime_packet (g:=11) (width:=27) (qs:=[2,3,5,5,373,941])
    ⟨p2,p3,p5,p5,p373,p941,True.intro⟩ (by decide +kernel)

theorem p52658737 : Nat.Prime 52658737 :=
  prime_packet (g:=11) (width:=27) (qs:=[2,2,2,2,3,13,84389])
    ⟨p2,p2,p2,p2,p3,p13,p84389,True.intro⟩ (by decide +kernel)

theorem p52670909 : Nat.Prime 52670909 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,131,100517])
    ⟨p2,p2,p131,p100517,True.intro⟩ (by decide +kernel)

theorem p52768769 : Nat.Prime 52768769 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,2,2,2,2,2,2,2,2,2,13,991])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p13,p991,True.intro⟩ (by decide +kernel)

theorem p52772723 : Nat.Prime 52772723 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,73,181,1997])
    ⟨p2,p73,p181,p1997,True.intro⟩ (by decide +kernel)

theorem p53042879 : Nat.Prime 53042879 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,7,113,33529])
    ⟨p2,p7,p113,p33529,True.intro⟩ (by decide +kernel)

theorem p53274989 : Nat.Prime 53274989 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,13,31,33049])
    ⟨p2,p2,p13,p31,p33049,True.intro⟩ (by decide +kernel)

theorem p53336761 : Nat.Prime 53336761 :=
  prime_packet (g:=23) (width:=27) (qs:=[2,2,2,3,5,444473])
    ⟨p2,p2,p2,p3,p5,p444473,True.intro⟩ (by decide +kernel)

theorem p53344219 : Nat.Prime 53344219 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,509,17467])
    ⟨p2,p3,p509,p17467,True.intro⟩ (by decide +kernel)

theorem p53424937 : Nat.Prime 53424937 :=
  prime_packet (g:=7) (width:=27) (qs:=[2,2,2,3,3,499,1487])
    ⟨p2,p2,p2,p3,p3,p499,p1487,True.intro⟩ (by decide +kernel)

theorem p53501419 : Nat.Prime 53501419 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,3,3,3,990767])
    ⟨p2,p3,p3,p3,p990767,True.intro⟩ (by decide +kernel)

theorem p53592941 : Nat.Prime 53592941 :=
  prime_packet (g:=2) (width:=27) (qs:=[2,2,5,2679647])
    ⟨p2,p2,p5,p2679647,True.intro⟩ (by decide +kernel)

theorem p53930959 : Nat.Prime 53930959 :=
  prime_packet (g:=11) (width:=27) (qs:=[2,3,569,15797])
    ⟨p2,p3,p569,p15797,True.intro⟩ (by decide +kernel)

theorem p54286039 : Nat.Prime 54286039 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,3,3,3,3,43,7793])
    ⟨p2,p3,p3,p3,p3,p43,p7793,True.intro⟩ (by decide +kernel)

theorem p54315641 : Nat.Prime 54315641 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,5,139,9769])
    ⟨p2,p2,p2,p5,p139,p9769,True.intro⟩ (by decide +kernel)

theorem p54424217 : Nat.Prime 54424217 :=
  prime_packet (g:=3) (width:=27) (qs:=[2,2,2,7,11,53,1667])
    ⟨p2,p2,p2,p7,p11,p53,p1667,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
