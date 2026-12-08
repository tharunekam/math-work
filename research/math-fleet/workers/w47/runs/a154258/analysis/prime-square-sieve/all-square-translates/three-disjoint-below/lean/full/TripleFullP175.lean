import AllSquareTriples
import TripleFullP000
import TripleFullP039
import TripleFullP137
import TripleFullP012
import TripleFullP029
import TripleFullP118
import TripleFullP007
import TripleFullP099
import TripleFullP053
import TripleFullP004
import TripleFullP008
import TripleFullP001
import TripleFullP052
import TripleFullP123
import TripleFullP003
import TripleFullP079
import TripleFullP131
import TripleFullP130
import TripleFullP090
import TripleFullP014
import TripleFullP038
import TripleFullP051
import TripleFullP076
import TripleFullP017
import TripleFullP036
import TripleFullP101
import TripleFullP002
import TripleFullP060
import TripleFullP009
import TripleFullP107
import TripleFullP040
import TripleFullP108
import TripleFullP005
import TripleFullP081
import TripleFullP033
import TripleFullP092
import TripleFullP139
import TripleFullP102
import TripleFullP062
import TripleFullP096
import TripleFullP072
import TripleFullP043
import TripleFullP066
import TripleFullP140
import TripleFullP113
import TripleFullP006
import TripleFullP086
import TripleFullP115
import TripleFullP109
import TripleFullP136
import TripleFullP061
import TripleFullP119
import TripleFullP097
import TripleFullP138
import TripleFullP041
import TripleFullP030
import TripleFullP022
import TripleFullP071
import TripleFullP122
import TripleFullP132
import TripleFullP095
import TripleFullP126
import TripleFullP128
import TripleFullP044
import TripleFullP121
import TripleFullP011
import TripleFullP010
import TripleFullP114
import TripleFullP035
import TripleFullP046
import TripleFullP116
import TripleFullP141
import TripleFullP031
import TripleFullP142
import TripleFullP020
import TripleFullP067
import TripleFullP124
import TripleFullP085

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AllSquareTriples.TripleFull
open A154258.AdjacentEight

theorem p10240235988781 : Nat.Prime 10240235988781 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,7,29,29,337,86027])
    ⟨p2,p2,p3,p5,p7,p29,p29,p337,p86027,True.intro⟩ (by decide +kernel)

theorem p10240236335249 : Nat.Prime 10240236335249 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,640014770953])
    ⟨p2,p2,p2,p2,p640014770953,True.intro⟩ (by decide +kernel)

theorem p10240236841621 : Nat.Prime 10240236841621 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,397,10613,40507])
    ⟨p2,p2,p3,p5,p397,p10613,p40507,True.intro⟩ (by decide +kernel)

theorem p10240236850633 : Nat.Prime 10240236850633 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,3,193,2210759251])
    ⟨p2,p2,p2,p3,p193,p2210759251,True.intro⟩ (by decide +kernel)

theorem p10240237167899 : Nat.Prime 10240237167899 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,19,5431,49618841])
    ⟨p2,p19,p5431,p49618841,True.intro⟩ (by decide +kernel)

theorem p10240237221139 : Nat.Prime 10240237221139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,101,103,211,259177])
    ⟨p2,p3,p3,p101,p103,p211,p259177,True.intro⟩ (by decide +kernel)

theorem p10240237221281 : Nat.Prime 10240237221281 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,5,11,11,29,2797,6521])
    ⟨p2,p2,p2,p2,p2,p5,p11,p11,p29,p2797,p6521,True.intro⟩ (by decide +kernel)

theorem p10240237309427 : Nat.Prime 10240237309427 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,127,277,617,235891])
    ⟨p2,p127,p277,p617,p235891,True.intro⟩ (by decide +kernel)

theorem p10240237702423 : Nat.Prime 10240237702423 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,3,7,13,6251671369])
    ⟨p2,p3,p3,p7,p13,p6251671369,True.intro⟩ (by decide +kernel)

theorem p10240237756543 : Nat.Prime 10240237756543 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,263,2309,2810471])
    ⟨p2,p3,p263,p2309,p2810471,True.intro⟩ (by decide +kernel)

theorem p10240237819907 : Nat.Prime 10240237819907 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,61,83936375573])
    ⟨p2,p61,p83936375573,True.intro⟩ (by decide +kernel)

theorem p10240237823593 : Nat.Prime 10240237823593 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,7,60953796569])
    ⟨p2,p2,p2,p3,p7,p60953796569,True.intro⟩ (by decide +kernel)

theorem p10240237823659 : Nat.Prime 10240237823659 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,41,3137,13269679])
    ⟨p2,p3,p41,p3137,p13269679,True.intro⟩ (by decide +kernel)

theorem p10240237831547 : Nat.Prime 10240237831547 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5297,12043,80263])
    ⟨p2,p5297,p12043,p80263,True.intro⟩ (by decide +kernel)

theorem p10240238195137 : Nat.Prime 10240238195137 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,2,2,3,3,81883,217117])
    ⟨p2,p2,p2,p2,p2,p2,p3,p3,p81883,p217117,True.intro⟩ (by decide +kernel)

theorem p10240238195731 : Nat.Prime 10240238195731 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,5,17,3191,2097451])
    ⟨p2,p3,p3,p5,p17,p3191,p2097451,True.intro⟩ (by decide +kernel)

theorem p10240238203667 : Nat.Prime 10240238203667 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,101,16141,3140713])
    ⟨p2,p101,p16141,p3140713,True.intro⟩ (by decide +kernel)

theorem p10240238249867 : Nat.Prime 10240238249867 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,71453,71657161])
    ⟨p2,p71453,p71657161,True.intro⟩ (by decide +kernel)

theorem p10240239169907 : Nat.Prime 10240239169907 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,29,223,1697,466547])
    ⟨p2,p29,p223,p1697,p466547,True.intro⟩ (by decide +kernel)

theorem p10240240394767 : Nat.Prime 10240240394767 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,7219,236418719])
    ⟨p2,p3,p7219,p236418719,True.intro⟩ (by decide +kernel)

theorem p10240240495889 : Nat.Prime 10240240495889 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,13,349,1543,91423])
    ⟨p2,p2,p2,p2,p13,p349,p1543,p91423,True.intro⟩ (by decide +kernel)

theorem p10240240591201 : Nat.Prime 10240240591201 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,5,5,17,250986289])
    ⟨p2,p2,p2,p2,p2,p3,p5,p5,p17,p250986289,True.intro⟩ (by decide +kernel)

theorem p10240240637579 : Nat.Prime 10240240637579 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,47,4027,3864583])
    ⟨p2,p7,p47,p4027,p3864583,True.intro⟩ (by decide +kernel)

theorem p10240240689011 : Nat.Prime 10240240689011 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,57367,17850403])
    ⟨p2,p5,p57367,p17850403,True.intro⟩ (by decide +kernel)

theorem p10240240692139 : Nat.Prime 10240240692139 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1706706782023])
    ⟨p2,p3,p1706706782023,True.intro⟩ (by decide +kernel)

theorem p10240240942133 : Nat.Prime 10240240942133 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,31,929,88894067])
    ⟨p2,p2,p31,p929,p88894067,True.intro⟩ (by decide +kernel)

theorem p10240241062811 : Nat.Prime 10240241062811 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,5,11,137,1213,560191])
    ⟨p2,p5,p11,p137,p1213,p560191,True.intro⟩ (by decide +kernel)

theorem p10240241206099 : Nat.Prime 10240241206099 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,23,2377,31217773])
    ⟨p2,p3,p23,p2377,p31217773,True.intro⟩ (by decide +kernel)

theorem p10240241209117 : Nat.Prime 10240241209117 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,17,59,599,1420369])
    ⟨p2,p2,p3,p17,p59,p599,p1420369,True.intro⟩ (by decide +kernel)

theorem p10240241259229 : Nat.Prime 10240241259229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,23,487,76185469])
    ⟨p2,p2,p3,p23,p487,p76185469,True.intro⟩ (by decide +kernel)

theorem p10240241348213 : Nat.Prime 10240241348213 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,29,116867,755371])
    ⟨p2,p2,p29,p116867,p755371,True.intro⟩ (by decide +kernel)

theorem p10240241349797 : Nat.Prime 10240241349797 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560060337449])
    ⟨p2,p2,p2560060337449,True.intro⟩ (by decide +kernel)

theorem p10240241376881 : Nat.Prime 10240241376881 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,5,167,766485133])
    ⟨p2,p2,p2,p2,p5,p167,p766485133,True.intro⟩ (by decide +kernel)

theorem p10240241394529 : Nat.Prime 10240241394529 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,3,4751,7483981])
    ⟨p2,p2,p2,p2,p2,p3,p3,p4751,p7483981,True.intro⟩ (by decide +kernel)

theorem p10240241423249 : Nat.Prime 10240241423249 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,17,157,239795837])
    ⟨p2,p2,p2,p2,p17,p157,p239795837,True.intro⟩ (by decide +kernel)

theorem p10240241466593 : Nat.Prime 10240241466593 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,2,2,59,103,6983,7541])
    ⟨p2,p2,p2,p2,p2,p59,p103,p6983,p7541,True.intro⟩ (by decide +kernel)

theorem p10240241720333 : Nat.Prime 10240241720333 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,13,23,1223,2543,2753])
    ⟨p2,p2,p13,p23,p1223,p2543,p2753,True.intro⟩ (by decide +kernel)

theorem p10240241916743 : Nat.Prime 10240241916743 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,4933,1037932487])
    ⟨p2,p4933,p1037932487,True.intro⟩ (by decide +kernel)

theorem p10240242498517 : Nat.Prime 10240242498517 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,2383,358100521])
    ⟨p2,p2,p3,p2383,p358100521,True.intro⟩ (by decide +kernel)

theorem p10240242552341 : Nat.Prime 10240242552341 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,512012127617])
    ⟨p2,p2,p5,p512012127617,True.intro⟩ (by decide +kernel)

theorem p10240242552373 : Nat.Prime 10240242552373 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,7,239,1031,494737])
    ⟨p2,p2,p3,p7,p239,p1031,p494737,True.intro⟩ (by decide +kernel)

theorem p10240242552509 : Nat.Prime 10240242552509 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560060638127])
    ⟨p2,p2,p2560060638127,True.intro⟩ (by decide +kernel)

theorem p10240242603629 : Nat.Prime 10240242603629 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1109,2308440623])
    ⟨p2,p2,p1109,p2308440623,True.intro⟩ (by decide +kernel)

theorem p10240242686573 : Nat.Prime 10240242686573 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560060671643])
    ⟨p2,p2,p2560060671643,True.intro⟩ (by decide +kernel)

theorem p10240242782713 : Nat.Prime 10240242782713 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,12547,34006279])
    ⟨p2,p2,p2,p3,p12547,p34006279,True.intro⟩ (by decide +kernel)

theorem p10240242786517 : Nat.Prime 10240242786517 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,853353565543])
    ⟨p2,p2,p3,p853353565543,True.intro⟩ (by decide +kernel)

theorem p10240242870181 : Nat.Prime 10240242870181 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,5,1213,1409,99859])
    ⟨p2,p2,p3,p5,p1213,p1409,p99859,True.intro⟩ (by decide +kernel)

theorem p10240242871163 : Nat.Prime 10240242871163 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,229,379,1373,42967])
    ⟨p2,p229,p379,p1373,p42967,True.intro⟩ (by decide +kernel)

theorem p10240242923453 : Nat.Prime 10240242923453 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,233,24809,442879])
    ⟨p2,p2,p233,p24809,p442879,True.intro⟩ (by decide +kernel)

theorem p10240242924409 : Nat.Prime 10240242924409 :=
  prime_packet (g:=29) (width:=45) (qs:=[2,2,2,3,7,83,619,1186403])
    ⟨p2,p2,p2,p3,p7,p83,p619,p1186403,True.intro⟩ (by decide +kernel)

theorem p10240242924463 : Nat.Prime 10240242924463 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,3,331,5156214967])
    ⟨p2,p3,p331,p5156214967,True.intro⟩ (by decide +kernel)

theorem p10240242924511 : Nat.Prime 10240242924511 :=
  prime_packet (g:=12) (width:=45) (qs:=[2,3,3,5,113780476939])
    ⟨p2,p3,p3,p5,p113780476939,True.intro⟩ (by decide +kernel)

theorem p10240242924529 : Nat.Prime 10240242924529 :=
  prime_packet (g:=11) (width:=45) (qs:=[2,2,2,2,3,3,3,73,324715973])
    ⟨p2,p2,p2,p2,p3,p3,p3,p73,p324715973,True.intro⟩ (by decide +kernel)

theorem p10240242924697 : Nat.Prime 10240242924697 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,2,3,419,1018321691])
    ⟨p2,p2,p2,p3,p419,p1018321691,True.intro⟩ (by decide +kernel)

theorem p10240242931229 : Nat.Prime 10240242931229 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,1049,2440477343])
    ⟨p2,p2,p1049,p2440477343,True.intro⟩ (by decide +kernel)

theorem p10240242973853 : Nat.Prime 10240242973853 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,17,2767,54424217])
    ⟨p2,p2,p17,p2767,p54424217,True.intro⟩ (by decide +kernel)

theorem p10240242979741 : Nat.Prime 10240242979741 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,5,1021,1987,84127])
    ⟨p2,p2,p3,p5,p1021,p1987,p84127,True.intro⟩ (by decide +kernel)

theorem p10240242999533 : Nat.Prime 10240242999533 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,7,13,79,809,440183])
    ⟨p2,p2,p7,p13,p79,p809,p440183,True.intro⟩ (by decide +kernel)

theorem p10240243065641 : Nat.Prime 10240243065641 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,5,7,7,191,27353999])
    ⟨p2,p2,p2,p5,p7,p7,p191,p27353999,True.intro⟩ (by decide +kernel)

theorem p10240243066541 : Nat.Prime 10240243066541 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,5,89,5752945543])
    ⟨p2,p2,p5,p89,p5752945543,True.intro⟩ (by decide +kernel)

theorem p10240243066597 : Nat.Prime 10240243066597 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,3,53,16101011111])
    ⟨p2,p2,p3,p53,p16101011111,True.intro⟩ (by decide +kernel)

theorem p10240243122311 : Nat.Prime 10240243122311 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,5,37,27676332763])
    ⟨p2,p5,p37,p27676332763,True.intro⟩ (by decide +kernel)

theorem p10240243187987 : Nat.Prime 10240243187987 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,47,1213,12829909])
    ⟨p2,p7,p47,p1213,p12829909,True.intro⟩ (by decide +kernel)

theorem p10240243236667 : Nat.Prime 10240243236667 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,568902402037])
    ⟨p2,p3,p3,p568902402037,True.intro⟩ (by decide +kernel)

theorem p10240243295201 : Nat.Prime 10240243295201 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,2,2,2,5,5,102523,124853])
    ⟨p2,p2,p2,p2,p2,p5,p5,p102523,p124853,True.intro⟩ (by decide +kernel)

theorem p10240243296191 : Nat.Prime 10240243296191 :=
  prime_packet (g:=37) (width:=45) (qs:=[2,5,1024024329619])
    ⟨p2,p5,p1024024329619,True.intro⟩ (by decide +kernel)

theorem p10240243296523 : Nat.Prime 10240243296523 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,23,74204661569])
    ⟨p2,p3,p23,p74204661569,True.intro⟩ (by decide +kernel)

theorem p10240243296583 : Nat.Prime 10240243296583 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,3,13,31,4235005499])
    ⟨p2,p3,p13,p31,p4235005499,True.intro⟩ (by decide +kernel)

theorem p10240243314263 : Nat.Prime 10240243314263 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,13,393855512087])
    ⟨p2,p13,p393855512087,True.intro⟩ (by decide +kernel)

theorem p10240243325219 : Nat.Prime 10240243325219 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,37,601,9461,24337])
    ⟨p2,p37,p601,p9461,p24337,True.intro⟩ (by decide +kernel)

theorem p10240243363733 : Nat.Prime 10240243363733 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,2560060840933])
    ⟨p2,p2,p2560060840933,True.intro⟩ (by decide +kernel)

theorem p10240243371587 : Nat.Prime 10240243371587 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7717,663486029])
    ⟨p2,p7717,p663486029,True.intro⟩ (by decide +kernel)

theorem p10240243518613 : Nat.Prime 10240243518613 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,59,131,9127,12097])
    ⟨p2,p2,p3,p59,p131,p9127,p12097,True.intro⟩ (by decide +kernel)

theorem p10240243564981 : Nat.Prime 10240243564981 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,3,5,11,13,31,3067,12553])
    ⟨p2,p2,p3,p5,p11,p13,p31,p3067,p12553,True.intro⟩ (by decide +kernel)

theorem p10240243635113 : Nat.Prime 10240243635113 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,1399,914961011])
    ⟨p2,p2,p2,p1399,p914961011,True.intro⟩ (by decide +kernel)

theorem p10240243638137 : Nat.Prime 10240243638137 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,2,2,137,65789,142019])
    ⟨p2,p2,p2,p137,p65789,p142019,True.intro⟩ (by decide +kernel)

theorem p10240243723393 : Nat.Prime 10240243723393 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,2,2,3,19,1403542177])
    ⟨p2,p2,p2,p2,p2,p2,p2,p3,p19,p1403542177,True.intro⟩ (by decide +kernel)

theorem p10240243756297 : Nat.Prime 10240243756297 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,3,167,191,13376707])
    ⟨p2,p2,p2,p3,p167,p191,p13376707,True.intro⟩ (by decide +kernel)

theorem p10240243756943 : Nat.Prime 10240243756943 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,5120121878471])
    ⟨p2,p5120121878471,True.intro⟩ (by decide +kernel)

theorem p10240243777249 : Nat.Prime 10240243777249 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,2,2,2,2,3,1583,6323,10657])
    ⟨p2,p2,p2,p2,p2,p3,p1583,p6323,p10657,True.intro⟩ (by decide +kernel)

theorem p10240243810789 : Nat.Prime 10240243810789 :=
  prime_packet (g:=6) (width:=45) (qs:=[2,2,3,173,199,503,49279])
    ⟨p2,p2,p3,p173,p199,p503,p49279,True.intro⟩ (by decide +kernel)

theorem p10240243898257 : Nat.Prime 10240243898257 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,3,3,3,3,67,911,43151])
    ⟨p2,p2,p2,p2,p3,p3,p3,p3,p3,p67,p911,p43151,True.intro⟩ (by decide +kernel)

theorem p10240243898623 : Nat.Prime 10240243898623 :=
  prime_packet (g:=3) (width:=45) (qs:=[2,3,1706707316437])
    ⟨p2,p3,p1706707316437,True.intro⟩ (by decide +kernel)

theorem p10240243898723 : Nat.Prime 10240243898723 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120121949361])
    ⟨p2,p5120121949361,True.intro⟩ (by decide +kernel)

theorem p10240243899071 : Nat.Prime 10240243899071 :=
  prime_packet (g:=7) (width:=45) (qs:=[2,5,107,21011,455491])
    ⟨p2,p5,p107,p21011,p455491,True.intro⟩ (by decide +kernel)

theorem p10240243976243 : Nat.Prime 10240243976243 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,7,731445998303])
    ⟨p2,p7,p731445998303,True.intro⟩ (by decide +kernel)

theorem p10240243981411 : Nat.Prime 10240243981411 :=
  prime_packet (g:=13) (width:=45) (qs:=[2,3,5,43,109,72827281])
    ⟨p2,p3,p5,p43,p109,p72827281,True.intro⟩ (by decide +kernel)

theorem p10240244037971 : Nat.Prime 10240244037971 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5,1024024403797])
    ⟨p2,p5,p1024024403797,True.intro⟩ (by decide +kernel)

theorem p10240244061499 : Nat.Prime 10240244061499 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,3,3,11,193,739,120871])
    ⟨p2,p3,p3,p3,p11,p193,p739,p120871,True.intro⟩ (by decide +kernel)

theorem p10240244095057 : Nat.Prime 10240244095057 :=
  prime_packet (g:=5) (width:=45) (qs:=[2,2,2,2,3,258173,826339])
    ⟨p2,p2,p2,p2,p3,p258173,p826339,True.intro⟩ (by decide +kernel)

theorem p10240244195773 : Nat.Prime 10240244195773 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,3,89,9588243629])
    ⟨p2,p2,p3,p89,p9588243629,True.intro⟩ (by decide +kernel)

theorem p10240244216429 : Nat.Prime 10240244216429 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,2,29,88277967383])
    ⟨p2,p2,p29,p88277967383,True.intro⟩ (by decide +kernel)

theorem p10240244219461 : Nat.Prime 10240244219461 :=
  prime_packet (g:=10) (width:=45) (qs:=[2,2,3,5,25307,6744013])
    ⟨p2,p2,p3,p5,p25307,p6744013,True.intro⟩ (by decide +kernel)

theorem p10240244270759 : Nat.Prime 10240244270759 :=
  prime_packet (g:=17) (width:=45) (qs:=[2,5120122135379])
    ⟨p2,p5120122135379,True.intro⟩ (by decide +kernel)

theorem p10240244271107 : Nat.Prime 10240244271107 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,5120122135553])
    ⟨p2,p5120122135553,True.intro⟩ (by decide +kernel)

theorem p10240244272267 : Nat.Prime 10240244272267 :=
  prime_packet (g:=2) (width:=45) (qs:=[2,3,1877,909274043])
    ⟨p2,p3,p1877,p909274043,True.intro⟩ (by decide +kernel)

end A154258.AllSquareTriples.TripleFull
