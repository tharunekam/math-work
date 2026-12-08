import AllSquareTriples
import TripleFullP000
import TripleFullP018
import TripleFullP091
import TripleFullP120
import TripleFullP034
import TripleFullP071
import TripleFullP142
import TripleFullP069
import TripleFullP074
import TripleFullP021
import TripleFullP073
import TripleFullP014
import TripleFullP137
import TripleFullP001
import TripleFullP003
import TripleFullP009
import TripleFullP031
import TripleFullP032
import TripleFullP027
import TripleFullP097
import TripleFullP043
import TripleFullP078
import TripleFullP039
import TripleFullP050
import TripleFullP075
import TripleFullP134
import TripleFullP011
import TripleFullP019
import TripleFullP020
import TripleFullP065
import TripleFullP002
import TripleFullP136
import TripleFullP013
import TripleFullP058
import TripleFullP062
import TripleFullP007
import TripleFullP035
import TripleFullP088
import TripleFullP004
import TripleFullP083
import TripleFullP059
import TripleFullP084
import TripleFullP010
import TripleFullP114
import TripleFullP106
import TripleFullP102
import TripleFullP125
import TripleFullP045
import TripleFullP131
import TripleFullP140
import TripleFullP135
import TripleFullP041
import TripleFullP064
import TripleFullP087
import TripleFullP118
import TripleFullP095
import TripleFullP132
import TripleFullP042
import TripleFullP024
import TripleFullP055
import TripleFullP012
import TripleFullP030
import TripleFullP104
import TripleFullP107
import TripleFullP096
import TripleFullP109
import TripleFullP022
import TripleFullP082
import TripleFullP130
import TripleFullP092
import TripleFullP115
import TripleFullP121
import TripleFullP040
import TripleFullP005
import TripleFullP127
import TripleFullP044
import TripleFullP094
import TripleFullP139
import TripleFullP057
import TripleFullP119
import TripleFullP138
import TripleFullP046
import TripleFullP089
import TripleFullP123
import TripleFullP054
import TripleFullP015
import TripleFullP099
import TripleFullP008
import TripleFullP129
import TripleFullP086

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240249587059 : Nat.Prime 10240249587059 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,17291,15585001])
    ⟨p2,p19,p17291,p15585001,True.intro⟩ (by decide +kernel)

theorem p10240249587541 : Nat.Prime 10240249587541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,7,7,3483078091])
    ⟨p2,p2,p3,p5,p7,p7,p3483078091,True.intro⟩ (by decide +kernel)

theorem p10240249587613 : Nat.Prime 10240249587613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,11,62273,1245767])
    ⟨p2,p2,p3,p11,p62273,p1245767,True.intro⟩ (by decide +kernel)

theorem p10240249588007 : Nat.Prime 10240249588007 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124794003])
    ⟨p2,p5120124794003,True.intro⟩ (by decide +kernel)

theorem p10240249588159 : Nat.Prime 10240249588159 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1032221,1653433])
    ⟨p2,p3,p1032221,p1653433,True.intro⟩ (by decide +kernel)

theorem p10240249588423 : Nat.Prime 10240249588423 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7,7,23059,1510507])
    ⟨p2,p3,p7,p7,p23059,p1510507,True.intro⟩ (by decide +kernel)

theorem p10240249588651 : Nat.Prime 10240249588651 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,5,59,139,233,11909])
    ⟨p2,p3,p3,p5,p5,p59,p139,p233,p11909,True.intro⟩ (by decide +kernel)

theorem p10240249588703 : Nat.Prime 10240249588703 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,731446399193])
    ⟨p2,p7,p731446399193,True.intro⟩ (by decide +kernel)

theorem p10240249588847 : Nat.Prime 10240249588847 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124794423])
    ⟨p2,p5120124794423,True.intro⟩ (by decide +kernel)

theorem p10240249589863 : Nat.Prime 10240249589863 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,823,1999,1037401])
    ⟨p2,p3,p823,p1999,p1037401,True.intro⟩ (by decide +kernel)

theorem p10240249590407 : Nat.Prime 10240249590407 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,11,101,307,15011639])
    ⟨p2,p11,p101,p307,p15011639,True.intro⟩ (by decide +kernel)

theorem p10240249590577 : Nat.Prime 10240249590577 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,3,3,37,41,67,97,7213])
    ⟨p2,p2,p2,p2,p3,p3,p37,p41,p67,p97,p7213,True.intro⟩ (by decide +kernel)

theorem p10240249590913 : Nat.Prime 10240249590913 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,2,2,2,2,3,11,48487,49999])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p11,p48487,p49999,True.intro⟩ (by decide +kernel)

theorem p10240249591193 : Nat.Prime 10240249591193 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,37003,34592633])
    ⟨p2,p2,p2,p37003,p34592633,True.intro⟩ (by decide +kernel)

theorem p10240249591457 : Nat.Prime 10240249591457 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,115589,2768497])
    ⟨p2,p2,p2,p2,p2,p115589,p2768497,True.intro⟩ (by decide +kernel)

theorem p10240249591709 : Nat.Prime 10240249591709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,139,88423,208291])
    ⟨p2,p2,p139,p88423,p208291,True.intro⟩ (by decide +kernel)

theorem p10240249591727 : Nat.Prime 10240249591727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,7,11,36809,1806491])
    ⟨p2,p7,p11,p36809,p1806491,True.intro⟩ (by decide +kernel)

theorem p10240249591769 : Nat.Prime 10240249591769 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,7,182861599853])
    ⟨p2,p2,p2,p7,p182861599853,True.intro⟩ (by decide +kernel)

theorem p10240249591879 : Nat.Prime 10240249591879 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,43,239,8753,18973])
    ⟨p2,p3,p43,p239,p8753,p18973,True.intro⟩ (by decide +kernel)

theorem p10240249591963 : Nat.Prime 10240249591963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,13,21211,687721])
    ⟨p2,p3,p3,p3,p13,p21211,p687721,True.intro⟩ (by decide +kernel)

theorem p10240249592099 : Nat.Prime 10240249592099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,1493,3429420493])
    ⟨p2,p1493,p3429420493,True.intro⟩ (by decide +kernel)

theorem p10240249593433 : Nat.Prime 10240249593433 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426677066393])
    ⟨p2,p2,p2,p3,p426677066393,True.intro⟩ (by decide +kernel)

theorem p10240249593481 : Nat.Prime 10240249593481 :=
  prime_packet (g:=22) (width:=45) (qs:=[2,2,2,3,5,19,11497,390653])
    ⟨p2,p2,p2,p3,p5,p19,p11497,p390653,True.intro⟩ (by decide +kernel)

theorem p10240249593557 : Nat.Prime 10240249593557 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,19,9133,14753107])
    ⟨p2,p2,p19,p9133,p14753107,True.intro⟩ (by decide +kernel)

theorem p10240249593631 : Nat.Prime 10240249593631 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,7,227,409,525221])
    ⟨p2,p3,p5,p7,p227,p409,p525221,True.intro⟩ (by decide +kernel)

theorem p10240249593677 : Nat.Prime 10240249593677 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,389,5309,1239619])
    ⟨p2,p2,p389,p5309,p1239619,True.intro⟩ (by decide +kernel)

theorem p10240249593713 : Nat.Prime 10240249593713 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,67307,9508901])
    ⟨p2,p2,p2,p2,p67307,p9508901,True.intro⟩ (by decide +kernel)

theorem p10240249593913 : Nat.Prime 10240249593913 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,13,541,2753,22037])
    ⟨p2,p2,p2,p3,p13,p541,p2753,p22037,True.intro⟩ (by decide +kernel)

theorem p10240249593923 : Nat.Prime 10240249593923 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,23,31,1447,4962751])
    ⟨p2,p23,p31,p1447,p4962751,True.intro⟩ (by decide +kernel)

theorem p10240249593989 : Nat.Prime 10240249593989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,426527,6002111])
    ⟨p2,p2,p426527,p6002111,True.intro⟩ (by decide +kernel)

theorem p10240249594021 : Nat.Prime 10240249594021 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,41,191,2687,8111])
    ⟨p2,p2,p3,p5,p41,p191,p2687,p8111,True.intro⟩ (by decide +kernel)

theorem p10240249594049 : Nat.Prime 10240249594049 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,2,181,883999447])
    ⟨p2,p2,p2,p2,p2,p2,p181,p883999447,True.intro⟩ (by decide +kernel)

theorem p10240249594051 : Nat.Prime 10240249594051 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,5,5,7,19,171098573])
    ⟨p2,p3,p3,p5,p5,p7,p19,p171098573,True.intro⟩ (by decide +kernel)

theorem p10240249594093 : Nat.Prime 10240249594093 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,1327,91867169])
    ⟨p2,p2,p3,p7,p1327,p91867169,True.intro⟩ (by decide +kernel)

theorem p10240249594271 : Nat.Prime 10240249594271 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,311,3292684757])
    ⟨p2,p5,p311,p3292684757,True.intro⟩ (by decide +kernel)

theorem p10240249594649 : Nat.Prime 10240249594649 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,101,12673576231])
    ⟨p2,p2,p2,p101,p12673576231,True.intro⟩ (by decide +kernel)

theorem p10240249594769 : Nat.Prime 10240249594769 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,29,79,1993,140171])
    ⟨p2,p2,p2,p2,p29,p79,p1993,p140171,True.intro⟩ (by decide +kernel)

theorem p10240249594921 : Nat.Prime 10240249594921 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,2,2,3,5,85335413291])
    ⟨p2,p2,p2,p3,p5,p85335413291,True.intro⟩ (by decide +kernel)

theorem p10240249594997 : Nat.Prime 10240249594997 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560062398749])
    ⟨p2,p2,p2560062398749,True.intro⟩ (by decide +kernel)

theorem p10240249595293 : Nat.Prime 10240249595293 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,284451377647])
    ⟨p2,p2,p3,p3,p284451377647,True.intro⟩ (by decide +kernel)

theorem p10240249595311 : Nat.Prime 10240249595311 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,3,3,3,5,7,17569,102797])
    ⟨p2,p3,p3,p3,p3,p5,p7,p17569,p102797,True.intro⟩ (by decide +kernel)

theorem p10240249595327 : Nat.Prime 10240249595327 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,620813,8247451])
    ⟨p2,p620813,p8247451,True.intro⟩ (by decide +kernel)

theorem p10240249595363 : Nat.Prime 10240249595363 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120124797681])
    ⟨p2,p5120124797681,True.intro⟩ (by decide +kernel)

theorem p10240249595549 : Nat.Prime 10240249595549 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,191,1914781151])
    ⟨p2,p2,p7,p191,p1914781151,True.intro⟩ (by decide +kernel)

theorem p10240249595599 : Nat.Prime 10240249595599 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,11,18773,2754937])
    ⟨p2,p3,p3,p11,p18773,p2754937,True.intro⟩ (by decide +kernel)

theorem p10240249595903 : Nat.Prime 10240249595903 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124797951])
    ⟨p2,p5120124797951,True.intro⟩ (by decide +kernel)

theorem p10240249595921 : Nat.Prime 10240249595921 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,5,43,113,26343511])
    ⟨p2,p2,p2,p2,p5,p43,p113,p26343511,True.intro⟩ (by decide +kernel)

theorem p10240249596211 : Nat.Prime 10240249596211 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,3,5,113780551069])
    ⟨p2,p3,p3,p5,p113780551069,True.intro⟩ (by decide +kernel)

theorem p10240249596277 : Nat.Prime 10240249596277 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,7,29,263,15983707])
    ⟨p2,p2,p3,p7,p29,p263,p15983707,True.intro⟩ (by decide +kernel)

theorem p10240249596361 : Nat.Prime 10240249596361 :=
  prime_packet (g:=31) (width:=45) (qs:=[2,2,2,3,5,7,7,23,691,109579])
    ⟨p2,p2,p2,p3,p5,p7,p7,p23,p691,p109579,True.intro⟩ (by decide +kernel)

theorem p10240249596377 : Nat.Prime 10240249596377 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1931,10723,61819])
    ⟨p2,p2,p2,p1931,p10723,p61819,True.intro⟩ (by decide +kernel)

theorem p10240249596397 : Nat.Prime 10240249596397 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,97,28661,306949])
    ⟨p2,p2,p3,p97,p28661,p306949,True.intro⟩ (by decide +kernel)

theorem p10240249596571 : Nat.Prime 10240249596571 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,3,5,7,37,9811,44777])
    ⟨p2,p3,p3,p5,p7,p37,p9811,p44777,True.intro⟩ (by decide +kernel)

theorem p10240249596583 : Nat.Prime 10240249596583 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,73,181,129168869])
    ⟨p2,p3,p73,p181,p129168869,True.intro⟩ (by decide +kernel)

theorem p10240249596631 : Nat.Prime 10240249596631 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,5,341341653221])
    ⟨p2,p3,p5,p341341653221,True.intro⟩ (by decide +kernel)

theorem p10240249596641 : Nat.Prime 10240249596641 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,7,149,5867,10459])
    ⟨p2,p2,p2,p2,p2,p5,p7,p149,p5867,p10459,True.intro⟩ (by decide +kernel)

theorem p10240249596793 : Nat.Prime 10240249596793 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,37,59,195454451])
    ⟨p2,p2,p2,p3,p37,p59,p195454451,True.intro⟩ (by decide +kernel)

theorem p10240249596911 : Nat.Prime 10240249596911 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,59,571,30396419])
    ⟨p2,p5,p59,p571,p30396419,True.intro⟩ (by decide +kernel)

theorem p10240249596989 : Nat.Prime 10240249596989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7489,341843023])
    ⟨p2,p2,p7489,p341843023,True.intro⟩ (by decide +kernel)

theorem p10240249597283 : Nat.Prime 10240249597283 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,47,25523,4268261])
    ⟨p2,p47,p25523,p4268261,True.intro⟩ (by decide +kernel)

theorem p10240249597351 : Nat.Prime 10240249597351 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,5,5,229,2141,139241])
    ⟨p2,p3,p5,p5,p229,p2141,p139241,True.intro⟩ (by decide +kernel)

theorem p10240249597367 : Nat.Prime 10240249597367 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,97,52784791739])
    ⟨p2,p97,p52784791739,True.intro⟩ (by decide +kernel)

theorem p10240249597537 : Nat.Prime 10240249597537 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,3,7,7,131,16617739])
    ⟨p2,p2,p2,p2,p2,p3,p7,p7,p131,p16617739,True.intro⟩ (by decide +kernel)

theorem p10240249597709 : Nat.Prime 10240249597709 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,199,989587321])
    ⟨p2,p2,p13,p199,p989587321,True.intro⟩ (by decide +kernel)

theorem p10240249597727 : Nat.Prime 10240249597727 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,29,43,4105954129])
    ⟨p2,p29,p43,p4105954129,True.intro⟩ (by decide +kernel)

theorem p10240249597801 : Nat.Prime 10240249597801 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,5,5,17,10667,94117])
    ⟨p2,p2,p2,p3,p5,p5,p17,p10667,p94117,True.intro⟩ (by decide +kernel)

theorem p10240249597843 : Nat.Prime 10240249597843 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,11,29,29,184489057])
    ⟨p2,p3,p11,p29,p29,p184489057,True.intro⟩ (by decide +kernel)

theorem p10240249597937 : Nat.Prime 10240249597937 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,17,3967,9490289])
    ⟨p2,p2,p2,p2,p17,p3967,p9490289,True.intro⟩ (by decide +kernel)

theorem p10240249598303 : Nat.Prime 10240249598303 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120124799151])
    ⟨p2,p5120124799151,True.intro⟩ (by decide +kernel)

theorem p10240249598311 : Nat.Prime 10240249598311 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,5,17,20078920781])
    ⟨p2,p3,p5,p17,p20078920781,True.intro⟩ (by decide +kernel)

theorem p10240249598351 : Nat.Prime 10240249598351 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,5,5,131213,1560859])
    ⟨p2,p5,p5,p131213,p1560859,True.intro⟩ (by decide +kernel)

theorem p10240249598443 : Nat.Prime 10240249598443 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,103,103,1741,10267])
    ⟨p2,p3,p3,p3,p103,p103,p1741,p10267,True.intro⟩ (by decide +kernel)

theorem p10240249598471 : Nat.Prime 10240249598471 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,980173,1044739])
    ⟨p2,p5,p980173,p1044739,True.intro⟩ (by decide +kernel)

theorem p10240249598473 : Nat.Prime 10240249598473 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,426677066603])
    ⟨p2,p2,p2,p3,p426677066603,True.intro⟩ (by decide +kernel)

theorem p10240249598659 : Nat.Prime 10240249598659 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,3,139,881,1548553])
    ⟨p2,p3,p3,p3,p139,p881,p1548553,True.intro⟩ (by decide +kernel)

theorem p10240249598681 : Nat.Prime 10240249598681 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,59,4339088813])
    ⟨p2,p2,p2,p5,p59,p4339088813,True.intro⟩ (by decide +kernel)

theorem p10240249598731 : Nat.Prime 10240249598731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,113780551097])
    ⟨p2,p3,p3,p5,p113780551097,True.intro⟩ (by decide +kernel)

theorem p10240249598749 : Nat.Prime 10240249598749 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,3,13,13,71,23706257])
    ⟨p2,p2,p3,p3,p13,p13,p71,p23706257,True.intro⟩ (by decide +kernel)

theorem p10240249598779 : Nat.Prime 10240249598779 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,3,1706708266463])
    ⟨p2,p3,p1706708266463,True.intro⟩ (by decide +kernel)

theorem p10240249598881 : Nat.Prime 10240249598881 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,2,2,2,2,3,5,7,47,463,140053])
    ⟨p2,p2,p2,p2,p2,p3,p5,p7,p47,p463,p140053,True.intro⟩ (by decide +kernel)

theorem p10240249598963 : Nat.Prime 10240249598963 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,89,127,1319,343433])
    ⟨p2,p89,p127,p1319,p343433,True.intro⟩ (by decide +kernel)

theorem p10240249598987 : Nat.Prime 10240249598987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,11,191,2436994193])
    ⟨p2,p11,p191,p2436994193,True.intro⟩ (by decide +kernel)

theorem p10240249598989 : Nat.Prime 10240249598989 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853354133249])
    ⟨p2,p2,p3,p853354133249,True.intro⟩ (by decide +kernel)

theorem p10240249599001 : Nat.Prime 10240249599001 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,2,2,3,3,5,5,5,23203,49037])
    ⟨p2,p2,p2,p3,p3,p5,p5,p5,p23203,p49037,True.intro⟩ (by decide +kernel)

theorem p10240249599043 : Nat.Prime 10240249599043 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,148301,11508407])
    ⟨p2,p3,p148301,p11508407,True.intro⟩ (by decide +kernel)

theorem p10240249599079 : Nat.Prime 10240249599079 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,227,7518538619])
    ⟨p2,p3,p227,p7518538619,True.intro⟩ (by decide +kernel)

theorem p10240249599241 : Nat.Prime 10240249599241 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,3,5,279571,305237])
    ⟨p2,p2,p2,p3,p5,p279571,p305237,True.intro⟩ (by decide +kernel)

theorem p10240249599259 : Nat.Prime 10240249599259 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,3,7,23,10600672463])
    ⟨p2,p3,p7,p23,p10600672463,True.intro⟩ (by decide +kernel)

theorem p10240249599929 : Nat.Prime 10240249599929 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,379,3377391029])
    ⟨p2,p2,p2,p379,p3377391029,True.intro⟩ (by decide +kernel)

theorem p10240249599953 : Nat.Prime 10240249599953 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,13177,48570661])
    ⟨p2,p2,p2,p2,p13177,p48570661,True.intro⟩ (by decide +kernel)

theorem p10240249599991 : Nat.Prime 10240249599991 :=
  prime_packet (g:=15) (width:=45) (qs:=[2,3,3,5,6451,17637661])
    ⟨p2,p3,p3,p5,p6451,p17637661,True.intro⟩ (by decide +kernel)

theorem p10240249600039 : Nat.Prime 10240249600039 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,46933,36364781])
    ⟨p2,p3,p46933,p36364781,True.intro⟩ (by decide +kernel)

theorem p10240249600093 : Nat.Prime 10240249600093 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,19,44913375439])
    ⟨p2,p2,p3,p19,p44913375439,True.intro⟩ (by decide +kernel)

theorem p10240249600099 : Nat.Prime 10240249600099 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,7,83,229,353,12113])
    ⟨p2,p3,p3,p7,p83,p229,p353,p12113,True.intro⟩ (by decide +kernel)

theorem p10240249600117 : Nat.Prime 10240249600117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,3,3,12497,7587191])
    ⟨p2,p2,p3,p3,p3,p12497,p7587191,True.intro⟩ (by decide +kernel)

theorem p10240249600123 : Nat.Prime 10240249600123 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,31,37,157,1087,8719])
    ⟨p2,p3,p31,p37,p157,p1087,p8719,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
