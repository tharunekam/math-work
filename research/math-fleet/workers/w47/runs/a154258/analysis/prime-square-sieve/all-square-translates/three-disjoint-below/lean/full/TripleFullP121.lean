import AllSquareTriples
import TripleFullP000
import TripleFullP001
import TripleFullP004
import TripleFullP041
import TripleFullP008
import TripleFullP010
import TripleFullP057
import TripleFullP097
import TripleFullP042
import TripleFullP031
import TripleFullP118
import TripleFullP009
import TripleFullP002
import TripleFullP006
import TripleFullP024
import TripleFullP017
import TripleFullP011
import TripleFullP051
import TripleFullP047
import TripleFullP059
import TripleFullP023
import TripleFullP027
import TripleFullP069
import TripleFullP003
import TripleFullP087
import TripleFullP107
import TripleFullP013
import TripleFullP038
import TripleFullP095
import TripleFullP084
import TripleFullP005
import TripleFullP113
import TripleFullP050
import TripleFullP021
import TripleFullP007
import TripleFullP014
import TripleFullP029
import TripleFullP085
import TripleFullP039
import TripleFullP101
import TripleFullP070
import TripleFullP062
import TripleFullP052
import TripleFullP075
import TripleFullP090
import TripleFullP016
import TripleFullP060
import TripleFullP022
import TripleFullP034
import TripleFullP073
import TripleFullP112
import TripleFullP115
import TripleFullP111
import TripleFullP044
import TripleFullP100
import TripleFullP012
import TripleFullP079
import TripleFullP030
import TripleFullP094
import TripleFullP088
import TripleFullP096
import TripleFullP032
import TripleFullP046
import TripleFullP086
import TripleFullP066
import TripleFullP104

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p3683611739 : Nat.Prime 3683611739 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,19,37,787,3329])
    ⟨p2,p19,p37,p787,p3329,True.intro⟩ (by decide +kernel)

theorem p3688850707 : Nat.Prime 3688850707 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,3,17,353,102451])
    ⟨p2,p3,p17,p353,p102451,True.intro⟩ (by decide +kernel)

theorem p3694242869 : Nat.Prime 3694242869 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,17,6337,8573])
    ⟨p2,p2,p17,p6337,p8573,True.intro⟩ (by decide +kernel)

theorem p3694270709 : Nat.Prime 3694270709 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,2677,345001])
    ⟨p2,p2,p2677,p345001,True.intro⟩ (by decide +kernel)

theorem p3696910141 : Nat.Prime 3696910141 :=
  prime_packet (g:=6) (width:=33) (qs:=[2,2,3,5,7,11,29,41,673])
    ⟨p2,p2,p3,p5,p7,p11,p29,p41,p673,True.intro⟩ (by decide +kernel)

theorem p3715535003 : Nat.Prime 3715535003 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,53,35052217])
    ⟨p2,p53,p35052217,True.intro⟩ (by decide +kernel)

theorem p3721010653 : Nat.Prime 3721010653 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,3,937,110311])
    ⟨p2,p2,p3,p3,p937,p110311,True.intro⟩ (by decide +kernel)

theorem p3742696961 : Nat.Prime 3742696961 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,2,2,2,2,2,2,5,31,47161])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p5,p31,p47161,True.intro⟩ (by decide +kernel)

theorem p3742753187 : Nat.Prime 3742753187 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,1871376593])
    ⟨p2,p1871376593,True.intro⟩ (by decide +kernel)

theorem p3742878959 : Nat.Prime 3742878959 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,7,13,2749,7481])
    ⟨p2,p7,p13,p2749,p7481,True.intro⟩ (by decide +kernel)

theorem p3745434967 : Nat.Prime 3745434967 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,3,7,13,1433,4787])
    ⟨p2,p3,p7,p13,p1433,p4787,True.intro⟩ (by decide +kernel)

theorem p3751035311 : Nat.Prime 3751035311 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,5,11,34100321])
    ⟨p2,p5,p11,p34100321,True.intro⟩ (by decide +kernel)

theorem p3751099733 : Nat.Prime 3751099733 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,89,103,102299])
    ⟨p2,p2,p89,p103,p102299,True.intro⟩ (by decide +kernel)

theorem p3751104359 : Nat.Prime 3751104359 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,1875552179])
    ⟨p2,p1875552179,True.intro⟩ (by decide +kernel)

theorem p3753727247 : Nat.Prime 3753727247 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,1876863623])
    ⟨p2,p1876863623,True.intro⟩ (by decide +kernel)

theorem p3753827551 : Nat.Prime 3753827551 :=
  prime_packet (g:=6) (width:=33) (qs:=[2,3,3,3,3,3,5,5,11,28087])
    ⟨p2,p3,p3,p3,p3,p3,p5,p5,p11,p28087,True.intro⟩ (by decide +kernel)

theorem p3764768801 : Nat.Prime 3764768801 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,2,2,2,2,5,5,13,23,15739])
    ⟨p2,p2,p2,p2,p2,p5,p5,p13,p23,p15739,True.intro⟩ (by decide +kernel)

theorem p3770342267 : Nat.Prime 3770342267 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,8923,211271])
    ⟨p2,p8923,p211271,True.intro⟩ (by decide +kernel)

theorem p3770370407 : Nat.Prime 3770370407 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,11,11,97,160619])
    ⟨p2,p11,p11,p97,p160619,True.intro⟩ (by decide +kernel)

theorem p3792654121 : Nat.Prime 3792654121 :=
  prime_packet (g:=29) (width:=33) (qs:=[2,2,2,3,5,79,400069])
    ⟨p2,p2,p2,p3,p5,p79,p400069,True.intro⟩ (by decide +kernel)

theorem p3809524949 : Nat.Prime 3809524949 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,27539,34583])
    ⟨p2,p2,p27539,p34583,True.intro⟩ (by decide +kernel)

theorem p3809602253 : Nat.Prime 3809602253 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,953,999371])
    ⟨p2,p2,p953,p999371,True.intro⟩ (by decide +kernel)

theorem p3809716117 : Nat.Prime 3809716117 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,17,73,109,2347])
    ⟨p2,p2,p3,p17,p73,p109,p2347,True.intro⟩ (by decide +kernel)

theorem p3832456597 : Nat.Prime 3832456597 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,37,8631659])
    ⟨p2,p2,p3,p37,p8631659,True.intro⟩ (by decide +kernel)

theorem p3838174399 : Nat.Prime 3838174399 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,3,213231911])
    ⟨p2,p3,p3,p213231911,True.intro⟩ (by decide +kernel)

theorem p3841125797 : Nat.Prime 3841125797 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,11677,82237])
    ⟨p2,p2,p11677,p82237,True.intro⟩ (by decide +kernel)

theorem p3887718137 : Nat.Prime 3887718137 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,19,25577093])
    ⟨p2,p2,p2,p19,p25577093,True.intro⟩ (by decide +kernel)

theorem p3899473693 : Nat.Prime 3899473693 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,2,3,109,439,6791])
    ⟨p2,p2,p3,p109,p439,p6791,True.intro⟩ (by decide +kernel)

theorem p3902548919 : Nat.Prime 3902548919 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,331,5895089])
    ⟨p2,p331,p5895089,True.intro⟩ (by decide +kernel)

theorem p3905495449 : Nat.Prime 3905495449 :=
  prime_packet (g:=23) (width:=33) (qs:=[2,2,2,3,19,293,29231])
    ⟨p2,p2,p2,p3,p19,p293,p29231,True.intro⟩ (by decide +kernel)

theorem p3914541767 : Nat.Prime 3914541767 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,19,19,5421803])
    ⟨p2,p19,p19,p5421803,True.intro⟩ (by decide +kernel)

theorem p3935601433 : Nat.Prime 3935601433 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,2,2,3,3,3,3,7,263,3299])
    ⟨p2,p2,p2,p3,p3,p3,p3,p7,p263,p3299,True.intro⟩ (by decide +kernel)

theorem p3938586761 : Nat.Prime 3938586761 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,5,19,1319,3929])
    ⟨p2,p2,p2,p5,p19,p1319,p3929,True.intro⟩ (by decide +kernel)

theorem p3950682503 : Nat.Prime 3950682503 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,13,19,7997333])
    ⟨p2,p13,p19,p7997333,True.intro⟩ (by decide +kernel)

theorem p3962929567 : Nat.Prime 3962929567 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,660488261])
    ⟨p2,p3,p660488261,True.intro⟩ (by decide +kernel)

theorem p3963019153 : Nat.Prime 3963019153 :=
  prime_packet (g:=5) (width:=33) (qs:=[2,2,2,2,3,397,207967])
    ⟨p2,p2,p2,p2,p3,p397,p207967,True.intro⟩ (by decide +kernel)

theorem p3969117127 : Nat.Prime 3969117127 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,3,3,3,13,17,110863])
    ⟨p2,p3,p3,p3,p3,p13,p17,p110863,True.intro⟩ (by decide +kernel)

theorem p3978415219 : Nat.Prime 3978415219 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,3,1559,425317])
    ⟨p2,p3,p1559,p425317,True.intro⟩ (by decide +kernel)

theorem p3978445379 : Nat.Prime 3978445379 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,19,23,47,96851])
    ⟨p2,p19,p23,p47,p96851,True.intro⟩ (by decide +kernel)

theorem p3981417991 : Nat.Prime 3981417991 :=
  prime_packet (g:=15) (width:=33) (qs:=[2,3,5,11,23,23,22807])
    ⟨p2,p3,p5,p11,p23,p23,p22807,True.intro⟩ (by decide +kernel)

theorem p4003194977 : Nat.Prime 4003194977 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,2,2,11,11,191,5413])
    ⟨p2,p2,p2,p2,p2,p11,p11,p191,p5413,True.intro⟩ (by decide +kernel)

theorem p4009477687 : Nat.Prime 4009477687 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,3049,219169])
    ⟨p2,p3,p3049,p219169,True.intro⟩ (by decide +kernel)

theorem p4009524049 : Nat.Prime 4009524049 :=
  prime_packet (g:=7) (width:=33) (qs:=[2,2,2,2,3,3,89,193,1621])
    ⟨p2,p2,p2,p2,p3,p3,p89,p193,p1621,True.intro⟩ (by decide +kernel)

theorem p4012634881 : Nat.Prime 4012634881 :=
  prime_packet (g:=19) (width:=33) (qs:=[2,2,2,2,2,2,2,2,3,3,5,29,12011])
    ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p5,p29,p12011,True.intro⟩ (by decide +kernel)

theorem p4057227169 : Nat.Prime 4057227169 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,2,2,2,2,3,19,53,41969])
    ⟨p2,p2,p2,p2,p2,p3,p19,p53,p41969,True.intro⟩ (by decide +kernel)

theorem p4063494979 : Nat.Prime 4063494979 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,3,3,3,1523,49409])
    ⟨p2,p3,p3,p3,p1523,p49409,True.intro⟩ (by decide +kernel)

theorem p4063570961 : Nat.Prime 4063570961 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,2,5,509,99793])
    ⟨p2,p2,p2,p2,p5,p509,p99793,True.intro⟩ (by decide +kernel)

theorem p4063574483 : Nat.Prime 4063574483 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,11,29,6369239])
    ⟨p2,p11,p29,p6369239,True.intro⟩ (by decide +kernel)

theorem p4063666799 : Nat.Prime 4063666799 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,23027,88237])
    ⟨p2,p23027,p88237,True.intro⟩ (by decide +kernel)

theorem p4076513941 : Nat.Prime 4076513941 :=
  prime_packet (g:=10) (width:=33) (qs:=[2,2,3,5,67941899])
    ⟨p2,p2,p3,p5,p67941899,True.intro⟩ (by decide +kernel)

theorem p4083034121 : Nat.Prime 4083034121 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,5,11,29,433,739])
    ⟨p2,p2,p2,p5,p11,p29,p433,p739,True.intro⟩ (by decide +kernel)

theorem p4105954129 : Nat.Prime 4105954129 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,2,2,2,3,97,389,2267])
    ⟨p2,p2,p2,p2,p3,p97,p389,p2267,True.intro⟩ (by decide +kernel)

theorem p4112519197 : Nat.Prime 4112519197 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,307,1116319])
    ⟨p2,p2,p3,p307,p1116319,True.intro⟩ (by decide +kernel)

theorem p4112580401 : Nat.Prime 4112580401 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,2,5,5,19,541129])
    ⟨p2,p2,p2,p2,p5,p5,p19,p541129,True.intro⟩ (by decide +kernel)

theorem p4122561019 : Nat.Prime 4122561019 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,3,2879,238657])
    ⟨p2,p3,p2879,p238657,True.intro⟩ (by decide +kernel)

theorem p4125882961 : Nat.Prime 4125882961 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,2,2,2,3,3,3,5,1910131])
    ⟨p2,p2,p2,p2,p3,p3,p3,p5,p1910131,True.intro⟩ (by decide +kernel)

theorem p4135803547 : Nat.Prime 4135803547 :=
  prime_packet (g:=13) (width:=33) (qs:=[2,3,7,7,14067359])
    ⟨p2,p3,p7,p7,p14067359,True.intro⟩ (by decide +kernel)

theorem p4142495659 : Nat.Prime 4142495659 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,3,7,443,222643])
    ⟨p2,p3,p7,p443,p222643,True.intro⟩ (by decide +kernel)

theorem p4162733851 : Nat.Prime 4162733851 :=
  prime_packet (g:=11) (width:=33) (qs:=[2,3,5,5,11,167,15107])
    ⟨p2,p3,p5,p5,p11,p167,p15107,True.intro⟩ (by decide +kernel)

theorem p4172786957 : Nat.Prime 4172786957 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,13,773,103811])
    ⟨p2,p2,p13,p773,p103811,True.intro⟩ (by decide +kernel)

theorem p4183108291 : Nat.Prime 4183108291 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,3,3,5,107,434383])
    ⟨p2,p3,p3,p5,p107,p434383,True.intro⟩ (by decide +kernel)

theorem p4200371627 : Nat.Prime 4200371627 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,11,8087,23609])
    ⟨p2,p11,p8087,p23609,True.intro⟩ (by decide +kernel)

theorem p4214172481 : Nat.Prime 4214172481 :=
  prime_packet (g:=33) (width:=33) (qs:=[2,2,2,2,2,2,3,5,7,7,101,887])
    ⟨p2,p2,p2,p2,p2,p2,p3,p5,p7,p7,p101,p887,True.intro⟩ (by decide +kernel)

theorem p4234912417 : Nat.Prime 4234912417 :=
  prime_packet (g:=20) (width:=33) (qs:=[2,2,2,2,2,3,3,3,7,7,67,1493])
    ⟨p2,p2,p2,p2,p2,p3,p3,p3,p7,p7,p67,p1493,True.intro⟩ (by decide +kernel)

theorem p4235005499 : Nat.Prime 4235005499 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,34883,60703])
    ⟨p2,p34883,p60703,True.intro⟩ (by decide +kernel)

theorem p4238513893 : Nat.Prime 4238513893 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,3,3,3,3,3,1453537])
    ⟨p2,p2,p3,p3,p3,p3,p3,p3,p1453537,True.intro⟩ (by decide +kernel)

theorem p4245574793 : Nat.Prime 4245574793 :=
  prime_packet (g:=3) (width:=33) (qs:=[2,2,2,530696849])
    ⟨p2,p2,p2,p530696849,True.intro⟩ (by decide +kernel)

theorem p4245654389 : Nat.Prime 4245654389 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,1061413597])
    ⟨p2,p2,p1061413597,True.intro⟩ (by decide +kernel)

theorem p4259783029 : Nat.Prime 4259783029 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,2,3,227,809,1933])
    ⟨p2,p2,p3,p227,p809,p1933,True.intro⟩ (by decide +kernel)

theorem p4266867659 : Nat.Prime 4266867659 :=
  prime_packet (g:=2) (width:=33) (qs:=[2,19,19,5909789])
    ⟨p2,p19,p19,p5909789,True.intro⟩ (by decide +kernel)

theorem p4306228331 : Nat.Prime 4306228331 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,5,430622833])
    ⟨p2,p5,p430622833,True.intro⟩ (by decide +kernel)

theorem p4309949627 : Nat.Prime 4309949627 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,19,1453,78059])
    ⟨p2,p19,p1453,p78059,True.intro⟩ (by decide +kernel)

theorem p4328181887 : Nat.Prime 4328181887 :=
  prime_packet (g:=5) (width:=34) (qs:=[2,7,101,107,28607])
    ⟨p2,p7,p101,p107,p28607,True.intro⟩ (by decide +kernel)

theorem p4328198033 : Nat.Prime 4328198033 :=
  prime_packet (g:=3) (width:=34) (qs:=[2,2,2,2,29,73,127781])
    ⟨p2,p2,p2,p2,p29,p73,p127781,True.intro⟩ (by decide +kernel)

theorem p4339072523 : Nat.Prime 4339072523 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,19,863,132313])
    ⟨p2,p19,p863,p132313,True.intro⟩ (by decide +kernel)

theorem p4339088813 : Nat.Prime 4339088813 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,2,1084772203])
    ⟨p2,p2,p1084772203,True.intro⟩ (by decide +kernel)

theorem p4342882847 : Nat.Prime 4342882847 :=
  prime_packet (g:=5) (width:=34) (qs:=[2,2171441423])
    ⟨p2,p2171441423,True.intro⟩ (by decide +kernel)

theorem p4346455651 : Nat.Prime 4346455651 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,3,5,5,28976371])
    ⟨p2,p3,p5,p5,p28976371,True.intro⟩ (by decide +kernel)

theorem p4353879269 : Nat.Prime 4353879269 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,2,1088469817])
    ⟨p2,p2,p1088469817,True.intro⟩ (by decide +kernel)

theorem p4376076581 : Nat.Prime 4376076581 :=
  prime_packet (g:=3) (width:=34) (qs:=[2,2,5,19,37,547,569])
    ⟨p2,p2,p5,p19,p37,p547,p569,True.intro⟩ (by decide +kernel)

theorem p4387507099 : Nat.Prime 4387507099 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,3,13,56250091])
    ⟨p2,p3,p13,p56250091,True.intro⟩ (by decide +kernel)

theorem p4395072161 : Nat.Prime 4395072161 :=
  prime_packet (g:=3) (width:=34) (qs:=[2,2,2,2,2,5,2687,10223])
    ⟨p2,p2,p2,p2,p2,p5,p2687,p10223,True.intro⟩ (by decide +kernel)

theorem p4417606979 : Nat.Prime 4417606979 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,17,43,3021619])
    ⟨p2,p17,p43,p3021619,True.intro⟩ (by decide +kernel)

theorem p4444512803 : Nat.Prime 4444512803 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,46171,48131])
    ⟨p2,p46171,p48131,True.intro⟩ (by decide +kernel)

theorem p4444585381 : Nat.Prime 4444585381 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,2,3,3,5,24692141])
    ⟨p2,p2,p3,p3,p5,p24692141,True.intro⟩ (by decide +kernel)

theorem p4456240907 : Nat.Prime 4456240907 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,13,17,10081993])
    ⟨p2,p13,p17,p10081993,True.intro⟩ (by decide +kernel)

theorem p4456274321 : Nat.Prime 4456274321 :=
  prime_packet (g:=3) (width:=34) (qs:=[2,2,2,2,5,55703429])
    ⟨p2,p2,p2,p2,p5,p55703429,True.intro⟩ (by decide +kernel)

theorem p4471842097 : Nat.Prime 4471842097 :=
  prime_packet (g:=10) (width:=34) (qs:=[2,2,2,2,3,3,31054459])
    ⟨p2,p2,p2,p2,p3,p3,p31054459,True.intro⟩ (by decide +kernel)

theorem p4491371173 : Nat.Prime 4491371173 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,2,3,29,239,54001])
    ⟨p2,p2,p3,p29,p239,p54001,True.intro⟩ (by decide +kernel)

theorem p4491437443 : Nat.Prime 4491437443 :=
  prime_packet (g:=5) (width:=34) (qs:=[2,3,61,113,131,829])
    ⟨p2,p3,p61,p113,p131,p829,True.intro⟩ (by decide +kernel)

theorem p4514998991 : Nat.Prime 4514998991 :=
  prime_packet (g:=29) (width:=34) (qs:=[2,5,2971,151969])
    ⟨p2,p5,p2971,p151969,True.intro⟩ (by decide +kernel)

theorem p4523061383 : Nat.Prime 4523061383 :=
  prime_packet (g:=7) (width:=34) (qs:=[2,7,43,7513391])
    ⟨p2,p7,p43,p7513391,True.intro⟩ (by decide +kernel)

theorem p4535182247 : Nat.Prime 4535182247 :=
  prime_packet (g:=5) (width:=34) (qs:=[2,7,433,748133])
    ⟨p2,p7,p433,p748133,True.intro⟩ (by decide +kernel)

theorem p4539015563 : Nat.Prime 4539015563 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,29,521,150209])
    ⟨p2,p29,p521,p150209,True.intro⟩ (by decide +kernel)

theorem p4543113493 : Nat.Prime 4543113493 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,2,3,3,126197597])
    ⟨p2,p2,p3,p3,p126197597,True.intro⟩ (by decide +kernel)

theorem p4555390747 : Nat.Prime 4555390747 :=
  prime_packet (g:=2) (width:=34) (qs:=[2,3,79,9610529])
    ⟨p2,p3,p79,p9610529,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
