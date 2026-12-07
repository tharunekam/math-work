import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S010
import SquareAdjacentStripPrimesD01S012
import SquareAdjacentStripPrimesD01S015
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S007
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S009
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S015
import SquareAdjacentStripPrimesD02S021
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S036
import SquareAdjacentStripPrimesD02S048
import SquareAdjacentStripPrimesD02S055
import SquareAdjacentStripPrimesD02S057
import SquareAdjacentStripPrimesD02S074
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S003
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S007
import SquareAdjacentStripPrimesD03S012
import SquareAdjacentStripPrimesD03S015
import SquareAdjacentStripPrimesD03S019
import SquareAdjacentStripPrimesD03S020
import SquareAdjacentStripPrimesD03S022
import SquareAdjacentStripPrimesD03S025
import SquareAdjacentStripPrimesD03S027
import SquareAdjacentStripPrimesD04S000
import SquareAdjacentStripPrimesD04S001
import SquareAdjacentStripPrimesD04S002
import SquareAdjacentStripPrimesD04S003
import SquareAdjacentStripPrimesD04S004
import SquareAdjacentStripPrimesD04S005
import SquareAdjacentStripPrimesD04S006
import SquareAdjacentStripPrimesD04S007
import SquareAdjacentStripPrimesD04S008
import SquareAdjacentStripPrimesD04S009
import SquareAdjacentStripPrimesD04S010
import SquareAdjacentStripPrimesD04S011
import SquareAdjacentStripPrimesD04S012
import SquareAdjacentStripPrimesD04S013
import SquareAdjacentStripPrimesD04S014
import SquareAdjacentStripPrimesD04S015
import SquareAdjacentStripPrimesD04S016
import SquareAdjacentStripPrimesD04S017
import SquareAdjacentStripPrimesD04S018
import SquareAdjacentStripPrimesD04S019
import SquareAdjacentStripPrimesD04S020
import SquareAdjacentStripPrimesD04S021
import SquareAdjacentStripPrimesD04S022
import SquareAdjacentStripPrimesD04S023
import SquareAdjacentStripPrimesD04S024
import SquareAdjacentStripPrimesD04S025
import SquareAdjacentStripPrimesD04S026
import SquareAdjacentStripPrimesD04S027
import SquareAdjacentStripPrimesD04S028
import SquareAdjacentStripPrimesD04S029
import SquareAdjacentStripPrimesD04S030
import SquareAdjacentStripPrimesD04S031
import SquareAdjacentStripPrimesD04S032
import SquareAdjacentStripPrimesD04S033
import SquareAdjacentStripPrimesD04S034
import SquareAdjacentStripPrimesD04S035
import SquareAdjacentStripPrimesD04S036
import SquareAdjacentStripPrimesD04S037
import SquareAdjacentStripPrimesD04S038
import SquareAdjacentStripPrimesD04S039
import SquareAdjacentStripPrimesD04S040
import SquareAdjacentStripPrimesD04S041
import SquareAdjacentStripPrimesD04S042
import SquareAdjacentStripPrimesD04S043
import SquareAdjacentStripPrimesD04S044
import SquareAdjacentStripPrimesD04S045
import SquareAdjacentStripPrimesD04S046
import SquareAdjacentStripPrimesD04S047
import SquareAdjacentStripPrimesD04S048
import SquareAdjacentStripPrimesD04S049
import SquareAdjacentStripPrimesD04S050
import SquareAdjacentStripPrimesD04S051
import SquareAdjacentStripPrimesD04S053
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S055
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S057
import SquareAdjacentStripPrimesD04S058
import SquareAdjacentStripPrimesD04S062
import SquareAdjacentStripPrimesD04S063
import SquareAdjacentStripPrimesD04S065
import SquareAdjacentStripPrimesD04S066
import SquareAdjacentStripPrimesD04S073
import SquareAdjacentStripPrimesD04S074
import SquareAdjacentStripPrimesD04S082
import SquareAdjacentStripPrimesD04S083
import SquareAdjacentStripPrimesD04S099
import SquareAdjacentStripPrimesD04S100
import SquareAdjacentStripPrimesD04S101

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p2774559821381 : Nat.Prime 2774559821381 :=
  certified 2774559821381 2 42 [2, 2, 5, 138727991069]
    ⟨p2, p2, p5, p138727991069⟩ (by decide +kernel)

theorem p2774586472673 : Nat.Prime 2774586472673 :=
  certified 2774586472673 3 42 [2, 2, 2, 2, 2, 7, 7, 23, 739, 104107]
    ⟨p2, p2, p2, p2, p2, p7, p7, p23, p739, p104107⟩ (by decide +kernel)

theorem p2774759709097 : Nat.Prime 2774759709097 :=
  certified 2774759709097 10 42 [2, 2, 2, 3, 3, 46271, 832883]
    ⟨p2, p2, p2, p3, p3, p46271, p832883⟩ (by decide +kernel)

theorem p2774979593927 : Nat.Prime 2774979593927 :=
  certified 2774979593927 5 42 [2, 1387489796963]
    ⟨p2, p1387489796963⟩ (by decide +kernel)

theorem p2775119525159 : Nat.Prime 2775119525159 :=
  certified 2775119525159 7 42 [2, 313, 4433098283]
    ⟨p2, p313, p4433098283⟩ (by decide +kernel)

theorem p2775359415469 : Nat.Prime 2775359415469 :=
  certified 2775359415469 2 42 [2, 2, 3, 17, 563, 24164659]
    ⟨p2, p2, p3, p17, p563, p24164659⟩ (by decide +kernel)

theorem p2775546003947 : Nat.Prime 2775546003947 :=
  certified 2775546003947 2 42 [2, 103, 587, 22953193]
    ⟨p2, p103, p587, p22953193⟩ (by decide +kernel)

theorem p2775685949077 : Nat.Prime 2775685949077 :=
  certified 2775685949077 2 42 [2, 2, 3, 231307162423]
    ⟨p2, p2, p3, p231307162423⟩ (by decide +kernel)

theorem p2775699277679 : Nat.Prime 2775699277679 :=
  certified 2775699277679 11 42 [2, 11941, 116225579]
    ⟨p2, p11941, p116225579⟩ (by decide +kernel)

theorem p2776485705839 : Nat.Prime 2776485705839 :=
  certified 2776485705839 23 42 [2, 13, 13, 47, 174775633]
    ⟨p2, p13, p13, p47, p174775633⟩ (by decide +kernel)

theorem p2776758982301 : Nat.Prime 2776758982301 :=
  certified 2776758982301 2 42 [2, 2, 5, 5, 27767589823]
    ⟨p2, p2, p5, p5, p27767589823⟩ (by decide +kernel)

theorem p2776958949187 : Nat.Prime 2776958949187 :=
  certified 2776958949187 2 42 [2, 3, 3, 2251, 4919, 13933]
    ⟨p2, p3, p3, p2251, p4919, p13933⟩ (by decide +kernel)

theorem p2777178921091 : Nat.Prime 2777178921091 :=
  certified 2777178921091 7 42 [2, 3, 5, 7, 13224661529]
    ⟨p2, p3, p5, p7, p13224661529⟩ (by decide +kernel)

theorem p2777325573959 : Nat.Prime 2777325573959 :=
  certified 2777325573959 19 42 [2, 13, 106820214383]
    ⟨p2, p13, p106820214383⟩ (by decide +kernel)

theorem p2777978885597 : Nat.Prime 2777978885597 :=
  certified 2777978885597 2 42 [2, 2, 31, 51347, 436307]
    ⟨p2, p2, p31, p51347, p436307⟩ (by decide +kernel)

theorem p2778258909667 : Nat.Prime 2778258909667 :=
  certified 2778258909667 2 42 [2, 3, 463043151611]
    ⟨p2, p3, p463043151611⟩ (by decide +kernel)

theorem p2778598949473 : Nat.Prime 2778598949473 :=
  certified 2778598949473 5 42 [2, 2, 2, 2, 2, 3, 3, 431, 22384949]
    ⟨p2, p2, p2, p2, p2, p3, p3, p431, p22384949⟩ (by decide +kernel)

theorem p2778618952393 : Nat.Prime 2778618952393 :=
  certified 2778618952393 5 42 [2, 2, 2, 3, 31, 4481, 833453]
    ⟨p2, p2, p2, p3, p31, p4481, p833453⟩ (by decide +kernel)

theorem p2778665626481 : Nat.Prime 2778665626481 :=
  certified 2778665626481 7 42 [2, 2, 2, 2, 5, 166693, 208367]
    ⟨p2, p2, p2, p2, p5, p166693, p208367⟩ (by decide +kernel)

theorem p2779145723903 : Nat.Prime 2779145723903 :=
  certified 2779145723903 5 42 [2, 1389572861951]
    ⟨p2, p1389572861951⟩ (by decide +kernel)

theorem p2779325770717 : Nat.Prime 2779325770717 :=
  certified 2779325770717 2 42 [2, 2, 3, 3, 3, 3, 3, 3, 11, 86648141]
    ⟨p2, p2, p3, p3, p3, p3, p3, p3, p11, p86648141⟩ (by decide +kernel)

theorem p2779379119597 : Nat.Prime 2779379119597 :=
  certified 2779379119597 5 42 [2, 2, 3, 17, 8863, 1537223]
    ⟨p2, p2, p3, p17, p8863, p1537223⟩ (by decide +kernel)

theorem p2779519160711 : Nat.Prime 2779519160711 :=
  certified 2779519160711 13 42 [2, 5, 31, 8966190841]
    ⟨p2, p5, p31, p8966190841⟩ (by decide +kernel)

theorem p2779645869527 : Nat.Prime 2779645869527 :=
  certified 2779645869527 5 42 [2, 852661, 1629983]
    ⟨p2, p852661, p1629983⟩ (by decide +kernel)

theorem p2779845939929 : Nat.Prime 2779845939929 :=
  certified 2779845939929 3 42 [2, 2, 2, 101, 4127, 833633]
    ⟨p2, p2, p2, p101, p4127, p833633⟩ (by decide +kernel)

theorem p2780079365227 : Nat.Prime 2780079365227 :=
  certified 2780079365227 2 42 [2, 3, 41, 1907, 5926133]
    ⟨p2, p3, p41, p1907, p5926133⟩ (by decide +kernel)

theorem p2780279451869 : Nat.Prime 2780279451869 :=
  certified 2780279451869 2 42 [2, 2, 41, 353, 4283, 11213]
    ⟨p2, p2, p41, p353, p4283, p11213⟩ (by decide +kernel)

theorem p2780919776819 : Nat.Prime 2780919776819 :=
  certified 2780919776819 2 42 [2, 1390459888409]
    ⟨p2, p1390459888409⟩ (by decide +kernel)

theorem p2781059857757 : Nat.Prime 2781059857757 :=
  certified 2781059857757 2 42 [2, 2, 431, 1613143769]
    ⟨p2, p2, p431, p1613143769⟩ (by decide +kernel)

theorem p2781526819009 : Nat.Prime 2781526819009 :=
  certified 2781526819009 17 42 [2, 2, 2, 2, 2, 2, 3, 7, 2069588407]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p2069588407⟩ (by decide +kernel)

theorem p2781680258491 : Nat.Prime 2781680258491 :=
  certified 2781680258491 10 42 [2, 3, 5, 7, 71, 186564739]
    ⟨p2, p3, p5, p7, p71, p186564739⟩ (by decide +kernel)

theorem p2781947115853 : Nat.Prime 2781947115853 :=
  certified 2781947115853 2 42 [2, 2, 3, 199, 1164969479]
    ⟨p2, p2, p3, p199, p1164969479⟩ (by decide +kernel)

theorem p2783068071997 : Nat.Prime 2783068071997 :=
  certified 2783068071997 2 42 [2, 2, 3, 17, 23, 179, 3313697]
    ⟨p2, p2, p3, p17, p23, p179, p3313697⟩ (by decide +kernel)

theorem p2783682022943 : Nat.Prime 2783682022943 :=
  certified 2783682022943 5 42 [2, 139703, 9962857]
    ⟨p2, p139703, p9962857⟩ (by decide +kernel)

theorem p2783782129901 : Nat.Prime 2783782129901 :=
  certified 2783782129901 2 42 [2, 2, 5, 5, 43, 647391193]
    ⟨p2, p2, p5, p5, p43, p647391193⟩ (by decide +kernel)

theorem p2783802151727 : Nat.Prime 2783802151727 :=
  certified 2783802151727 5 42 [2, 23, 251, 241105331]
    ⟨p2, p23, p251, p241105331⟩ (by decide +kernel)

theorem p2784022394477 : Nat.Prime 2784022394477 :=
  certified 2784022394477 2 42 [2, 2, 181, 701, 5485499]
    ⟨p2, p2, p181, p701, p5485499⟩ (by decide +kernel)

theorem p2785050309229 : Nat.Prime 2785050309229 :=
  certified 2785050309229 6 42 [2, 2, 3, 11, 137911, 152989]
    ⟨p2, p2, p3, p11, p137911, p152989⟩ (by decide +kernel)

theorem p2785190494319 : Nat.Prime 2785190494319 :=
  certified 2785190494319 7 42 [2, 1392595247159]
    ⟨p2, p1392595247159⟩ (by decide +kernel)

theorem p2785764621701 : Nat.Prime 2785764621701 :=
  certified 2785764621701 2 42 [2, 2, 5, 5, 887, 31406591]
    ⟨p2, p2, p5, p5, p887, p31406591⟩ (by decide +kernel)

theorem p2785904824531 : Nat.Prime 2785904824531 :=
  certified 2785904824531 10 42 [2, 3, 5, 38333, 2422547]
    ⟨p2, p3, p5, p38333, p2422547⟩ (by decide +kernel)

theorem p2786231978399 : Nat.Prime 2786231978399 :=
  certified 2786231978399 7 42 [2, 11, 126646908109]
    ⟨p2, p11, p126646908109⟩ (by decide +kernel)

theorem p2786352162161 : Nat.Prime 2786352162161 :=
  certified 2786352162161 6 42 [2, 2, 2, 2, 5, 7, 7, 29, 1439, 17033]
    ⟨p2, p2, p2, p2, p5, p7, p7, p29, p1439, p17033⟩ (by decide +kernel)

theorem p2786425609003 : Nat.Prime 2786425609003 :=
  certified 2786425609003 2 42 [2, 3, 7, 127, 522389503]
    ⟨p2, p3, p7, p127, p522389503⟩ (by decide +kernel)

theorem p2786665987507 : Nat.Prime 2786665987507 :=
  certified 2786665987507 2 42 [2, 3, 464444331251]
    ⟨p2, p3, p464444331251⟩ (by decide +kernel)

theorem p2787033252461 : Nat.Prime 2787033252461 :=
  certified 2787033252461 2 42 [2, 2, 5, 114913, 1212671]
    ⟨p2, p2, p5, p114913, p1212671⟩ (by decide +kernel)

theorem p2787687711691 : Nat.Prime 2787687711691 :=
  certified 2787687711691 2 42 [2, 3, 5, 7, 859, 15453671]
    ⟨p2, p3, p5, p7, p859, p15453671⟩ (by decide +kernel)

theorem p2787727783189 : Nat.Prime 2787727783189 :=
  certified 2787727783189 2 42 [2, 2, 3, 107, 2171127557]
    ⟨p2, p2, p3, p107, p2171127557⟩ (by decide +kernel)

theorem p2787888071713 : Nat.Prime 2787888071713 :=
  certified 2787888071713 5 42 [2, 2, 2, 2, 2, 3, 151, 192321197]
    ⟨p2, p2, p2, p2, p2, p3, p151, p192321197⟩ (by decide +kernel)

theorem p2788288813411 : Nat.Prime 2788288813411 :=
  certified 2788288813411 2 42 [2, 3, 5, 73, 1273191239]
    ⟨p2, p3, p5, p73, p1273191239⟩ (by decide +kernel)

theorem p2788669544741 : Nat.Prime 2788669544741 :=
  certified 2788669544741 2 42 [2, 2, 5, 211, 2521, 262127]
    ⟨p2, p2, p5, p211, p2521, p262127⟩ (by decide +kernel)

theorem p2788676224319 : Nat.Prime 2788676224319 :=
  certified 2788676224319 13 42 [2, 79, 17649849521]
    ⟨p2, p79, p17649849521⟩ (by decide +kernel)

theorem p2788689583949 : Nat.Prime 2788689583949 :=
  certified 2788689583949 2 42 [2, 2, 2609, 267218243]
    ⟨p2, p2, p2609, p267218243⟩ (by decide +kernel)

theorem p2788956780193 : Nat.Prime 2788956780193 :=
  certified 2788956780193 7 42 [2, 2, 2, 2, 2, 3, 3, 11, 643, 1369133]
    ⟨p2, p2, p2, p2, p2, p3, p3, p11, p643, p1369133⟩ (by decide +kernel)

theorem p2789197267859 : Nat.Prime 2789197267859 :=
  certified 2789197267859 2 42 [2, 1213, 1149710333]
    ⟨p2, p1213, p1149710333⟩ (by decide +kernel)

theorem p2789210628647 : Nat.Prime 2789210628647 :=
  certified 2789210628647 5 42 [2, 13, 107277331871]
    ⟨p2, p13, p107277331871⟩ (by decide +kernel)

theorem p2790232819013 : Nat.Prime 2790232819013 :=
  certified 2790232819013 2 42 [2, 2, 697558204753]
    ⟨p2, p2, p697558204753⟩ (by decide +kernel)

theorem p2790299635559 : Nat.Prime 2790299635559 :=
  certified 2790299635559 7 42 [2, 59, 131, 180508451]
    ⟨p2, p59, p131, p180508451⟩ (by decide +kernel)

theorem p2790493407509 : Nat.Prime 2790493407509 :=
  certified 2790493407509 2 42 [2, 2, 1171, 595750087]
    ⟨p2, p2, p1171, p595750087⟩ (by decide +kernel)

theorem p2790540181069 : Nat.Prime 2790540181069 :=
  certified 2790540181069 2 42 [2, 2, 3, 13831, 16813319]
    ⟨p2, p2, p3, p13831, p16813319⟩ (by decide +kernel)

theorem p2791014620677 : Nat.Prime 2791014620677 :=
  certified 2791014620677 6 42 [2, 2, 3, 17, 439, 31165021]
    ⟨p2, p2, p3, p17, p439, p31165021⟩ (by decide +kernel)

theorem p2791515833027 : Nat.Prime 2791515833027 :=
  certified 2791515833027 2 42 [2, 1783, 8699, 89989]
    ⟨p2, p1783, p8699, p89989⟩ (by decide +kernel)

theorem p2791636130707 : Nat.Prime 2791636130707 :=
  certified 2791636130707 2 42 [2, 3, 337, 383, 3604781]
    ⟨p2, p3, p337, p383, p3604781⟩ (by decide +kernel)

theorem p2791763114279 : Nat.Prime 2791763114279 :=
  certified 2791763114279 31 42 [2, 523, 2668989593]
    ⟨p2, p523, p2668989593⟩ (by decide +kernel)

theorem p2791876733861 : Nat.Prime 2791876733861 :=
  certified 2791876733861 2 42 [2, 2, 5, 541, 15287, 16879]
    ⟨p2, p2, p5, p541, p15287, p16879⟩ (by decide +kernel)

theorem p2792418128789 : Nat.Prime 2792418128789 :=
  certified 2792418128789 2 42 [2, 2, 6007, 116215171]
    ⟨p2, p2, p6007, p116215171⟩ (by decide +kernel)

theorem p2792565183407 : Nat.Prime 2792565183407 :=
  certified 2792565183407 5 42 [2, 47, 1031, 28814879]
    ⟨p2, p47, p1031, p28814879⟩ (by decide +kernel)

theorem p2792705556167 : Nat.Prime 2792705556167 :=
  certified 2792705556167 5 42 [2, 1396352778083]
    ⟨p2, p1396352778083⟩ (by decide +kernel)

theorem p2792999685467 : Nat.Prime 2792999685467 :=
  certified 2792999685467 2 42 [2, 131, 137, 197, 394987]
    ⟨p2, p131, p137, p197, p394987⟩ (by decide +kernel)

theorem p2793440906437 : Nat.Prime 2793440906437 :=
  certified 2793440906437 2 42 [2, 2, 3, 2971, 78352993]
    ⟨p2, p2, p3, p2971, p78352993⟩ (by decide +kernel)

theorem p2793721702237 : Nat.Prime 2793721702237 :=
  certified 2793721702237 2 42 [2, 2, 3, 347, 670922599]
    ⟨p2, p2, p3, p347, p670922599⟩ (by decide +kernel)

theorem p2793888848987 : Nat.Prime 2793888848987 :=
  certified 2793888848987 2 42 [2, 1396944424493]
    ⟨p2, p1396944424493⟩ (by decide +kernel)

theorem p2793969081287 : Nat.Prime 2793969081287 :=
  certified 2793969081287 5 42 [2, 1396984540643]
    ⟨p2, p1396984540643⟩ (by decide +kernel)

theorem p2794183039391 : Nat.Prime 2794183039391 :=
  certified 2794183039391 14 42 [2, 5, 279418303939]
    ⟨p2, p5, p279418303939⟩ (by decide +kernel)

theorem p2794483932179 : Nat.Prime 2794483932179 :=
  certified 2794483932179 2 42 [2, 1397241966089]
    ⟨p2, p1397241966089⟩ (by decide +kernel)

theorem p2795507088509 : Nat.Prime 2795507088509 :=
  certified 2795507088509 2 42 [2, 2, 43, 74827, 217207]
    ⟨p2, p2, p43, p74827, p217207⟩ (by decide +kernel)

theorem p2795854870559 : Nat.Prime 2795854870559 :=
  certified 2795854870559 7 42 [2, 1397927435279]
    ⟨p2, p1397927435279⟩ (by decide +kernel)

theorem p2796316383907 : Nat.Prime 2796316383907 :=
  certified 2796316383907 13 42 [2, 3, 3, 3, 51783636739]
    ⟨p2, p3, p3, p3, p51783636739⟩ (by decide +kernel)

theorem p2796490297439 : Nat.Prime 2796490297439 :=
  certified 2796490297439 11 42 [2, 83, 16846327093]
    ⟨p2, p83, p16846327093⟩ (by decide +kernel)

theorem p2796898346371 : Nat.Prime 2796898346371 :=
  certified 2796898346371 2 42 [2, 3, 3, 5, 43, 722712751]
    ⟨p2, p3, p3, p5, p43, p722712751⟩ (by decide +kernel)

theorem p2797099036987 : Nat.Prime 2797099036987 :=
  certified 2797099036987 5 42 [2, 3, 59, 7901409709]
    ⟨p2, p3, p59, p7901409709⟩ (by decide +kernel)

theorem p2797212763133 : Nat.Prime 2797212763133 :=
  certified 2797212763133 2 42 [2, 2, 699303190783]
    ⟨p2, p2, p699303190783⟩ (by decide +kernel)

theorem p2797333185503 : Nat.Prime 2797333185503 :=
  certified 2797333185503 5 42 [2, 1398666592751]
    ⟨p2, p1398666592751⟩ (by decide +kernel)

theorem p2797600795607 : Nat.Prime 2797600795607 :=
  certified 2797600795607 5 42 [2, 83, 1931, 8727611]
    ⟨p2, p83, p1931, p8727611⟩ (by decide +kernel)

theorem p2798082525829 : Nat.Prime 2798082525829 :=
  certified 2798082525829 6 42 [2, 2, 3, 233173543819]
    ⟨p2, p2, p3, p233173543819⟩ (by decide +kernel)

theorem p2798463925141 : Nat.Prime 2798463925141 :=
  certified 2798463925141 7 42 [2, 2, 3, 5, 13, 3587774263]
    ⟨p2, p2, p3, p5, p13, p3587774263⟩ (by decide +kernel)

theorem p2798805199367 : Nat.Prime 2798805199367 :=
  certified 2798805199367 5 42 [2, 11, 107, 131, 9076009]
    ⟨p2, p11, p107, p131, p9076009⟩ (by decide +kernel)

theorem p2798818583087 : Nat.Prime 2798818583087 :=
  certified 2798818583087 5 42 [2, 23, 60843882241]
    ⟨p2, p23, p60843882241⟩ (by decide +kernel)

theorem p2798965806101 : Nat.Prime 2798965806101 :=
  certified 2798965806101 7 42 [2, 2, 5, 5, 883, 31698367]
    ⟨p2, p2, p5, p5, p883, p31698367⟩ (by decide +kernel)

theorem p2799019342507 : Nat.Prime 2799019342507 :=
  certified 2799019342507 2 42 [2, 3, 17, 27441366103]
    ⟨p2, p3, p17, p27441366103⟩ (by decide +kernel)

theorem p2799166571021 : Nat.Prime 2799166571021 :=
  certified 2799166571021 2 42 [2, 2, 5, 139958328551]
    ⟨p2, p2, p5, p139958328551⟩ (by decide +kernel)

theorem p2799621664669 : Nat.Prime 2799621664669 :=
  certified 2799621664669 2 42 [2, 2, 3, 3, 3, 3, 29, 297958883]
    ⟨p2, p2, p3, p3, p3, p3, p29, p297958883⟩ (by decide +kernel)

theorem p2800063408699 : Nat.Prime 2800063408699 :=
  certified 2800063408699 3 42 [2, 3, 3, 3, 3, 3, 5761447343]
    ⟨p2, p3, p3, p3, p3, p3, p5761447343⟩ (by decide +kernel)

theorem p2800203971141 : Nat.Prime 2800203971141 :=
  certified 2800203971141 3 42 [2, 2, 5, 140010198557]
    ⟨p2, p2, p5, p140010198557⟩ (by decide +kernel)

theorem p2801027335109 : Nat.Prime 2801027335109 :=
  certified 2801027335109 2 42 [2, 2, 27767, 25219031]
    ⟨p2, p2, p27767, p25219031⟩ (by decide +kernel)

theorem p2801315206147 : Nat.Prime 2801315206147 :=
  certified 2801315206147 2 42 [2, 3, 29, 16099512679]
    ⟨p2, p3, p29, p16099512679⟩ (by decide +kernel)

theorem p2801335290917 : Nat.Prime 2801335290917 :=
  certified 2801335290917 2 42 [2, 2, 700333822729]
    ⟨p2, p2, p700333822729⟩ (by decide +kernel)

theorem p2801636568469 : Nat.Prime 2801636568469 :=
  certified 2801636568469 2 42 [2, 2, 3, 3, 77823238013]
    ⟨p2, p2, p3, p3, p77823238013⟩ (by decide +kernel)

theorem p2802219084227 : Nat.Prime 2802219084227 :=
  certified 2802219084227 2 42 [2, 223, 6283002431]
    ⟨p2, p223, p6283002431⟩ (by decide +kernel)

theorem p2802252564047 : Nat.Prime 2802252564047 :=
  certified 2802252564047 5 42 [2, 13, 23, 2593, 1807189]
    ⟨p2, p13, p23, p2593, p1807189⟩ (by decide +kernel)

theorem p2802453446357 : Nat.Prime 2802453446357 :=
  certified 2802453446357 2 42 [2, 2, 31, 22600431019]
    ⟨p2, p2, p31, p22600431019⟩ (by decide +kernel)

theorem p2802801660629 : Nat.Prime 2802801660629 :=
  certified 2802801660629 2 42 [2, 2, 59, 11876278223]
    ⟨p2, p2, p59, p11876278223⟩ (by decide +kernel)

theorem p2802955685197 : Nat.Prime 2802955685197 :=
  certified 2802955685197 2 42 [2, 2, 3, 17, 71237, 192877]
    ⟨p2, p2, p3, p17, p71237, p192877⟩ (by decide +kernel)

theorem p2803143198893 : Nat.Prime 2803143198893 :=
  certified 2803143198893 2 42 [2, 2, 700785799723]
    ⟨p2, p2, p700785799723⟩ (by decide +kernel)

theorem p2803585220879 : Nat.Prime 2803585220879 :=
  certified 2803585220879 7 42 [2, 13, 13, 421, 19702211]
    ⟨p2, p13, p13, p421, p19702211⟩ (by decide +kernel)

theorem p2803739266873 : Nat.Prime 2803739266873 :=
  certified 2803739266873 7 42 [2, 2, 2, 3, 3, 1949, 19979899]
    ⟨p2, p2, p2, p3, p3, p1949, p19979899⟩ (by decide +kernel)

theorem p2804147844479 : Nat.Prime 2804147844479 :=
  certified 2804147844479 7 42 [2, 1741, 805326779]
    ⟨p2, p1741, p805326779⟩ (by decide +kernel)

theorem p2804328699743 : Nat.Prime 2804328699743 :=
  certified 2804328699743 5 42 [2, 1402164349871]
    ⟨p2, p1402164349871⟩ (by decide +kernel)

theorem p2804362192117 : Nat.Prime 2804362192117 :=
  certified 2804362192117 2 42 [2, 2, 3, 3, 113, 689371237]
    ⟨p2, p2, p3, p3, p113, p689371237⟩ (by decide +kernel)

theorem p2804409081707 : Nat.Prime 2804409081707 :=
  certified 2804409081707 2 42 [2, 61507, 22797479]
    ⟨p2, p61507, p22797479⟩ (by decide +kernel)

theorem p2804730621193 : Nat.Prime 2804730621193 :=
  certified 2804730621193 5 42 [2, 2, 2, 3, 3, 3, 1439, 9023533]
    ⟨p2, p2, p2, p3, p3, p3, p1439, p9023533⟩ (by decide +kernel)

theorem p2805293359357 : Nat.Prime 2805293359357 :=
  certified 2805293359357 2 42 [2, 2, 3, 233774446613]
    ⟨p2, p2, p3, p233774446613⟩ (by decide +kernel)

theorem p2805346956877 : Nat.Prime 2805346956877 :=
  certified 2805346956877 2 42 [2, 2, 3, 17, 571, 2791, 8629]
    ⟨p2, p2, p3, p17, p571, p2791, p8629⟩ (by decide +kernel)

theorem p2805594850057 : Nat.Prime 2805594850057 :=
  certified 2805594850057 7 42 [2, 2, 2, 3, 47, 97, 103, 173, 1439]
    ⟨p2, p2, p2, p3, p47, p97, p103, p173, p1439⟩ (by decide +kernel)

theorem p2805648450029 : Nat.Prime 2805648450029 :=
  certified 2805648450029 2 42 [2, 2, 701412112507]
    ⟨p2, p2, p701412112507⟩ (by decide +kernel)

theorem p2805815953247 : Nat.Prime 2805815953247 :=
  certified 2805815953247 5 42 [2, 4871, 288012313]
    ⟨p2, p4871, p288012313⟩ (by decide +kernel)

theorem p2806070567669 : Nat.Prime 2806070567669 :=
  certified 2806070567669 2 42 [2, 2, 756403, 927439]
    ⟨p2, p2, p756403, p927439⟩ (by decide +kernel)

theorem p2806653544061 : Nat.Prime 2806653544061 :=
  certified 2806653544061 2 42 [2, 2, 5, 140332677203]
    ⟨p2, p2, p5, p140332677203⟩ (by decide +kernel)

theorem p2806700452861 : Nat.Prime 2806700452861 :=
  certified 2806700452861 2 42 [2, 2, 3, 5, 5779, 8094539]
    ⟨p2, p2, p3, p5, p5779, p8094539⟩ (by decide +kernel)

theorem p2808181632167 : Nat.Prime 2808181632167 :=
  certified 2808181632167 5 42 [2, 1404090816083]
    ⟨p2, p1404090816083⟩ (by decide +kernel)

theorem p2808208444271 : Nat.Prime 2808208444271 :=
  certified 2808208444271 19 42 [2, 5, 31, 10337, 876341]
    ⟨p2, p5, p31, p10337, p876341⟩ (by decide +kernel)

theorem p2808262069307 : Nat.Prime 2808262069307 :=
  certified 2808262069307 2 42 [2, 1404131034653]
    ⟨p2, p1404131034653⟩ (by decide +kernel)

theorem p2808463167383 : Nat.Prime 2808463167383 :=
  certified 2808463167383 5 42 [2, 23, 541, 112853137]
    ⟨p2, p23, p541, p112853137⟩ (by decide +kernel)

theorem p2808784939229 : Nat.Prime 2808784939229 :=
  certified 2808784939229 2 42 [2, 2, 17, 41305660871]
    ⟨p2, p2, p17, p41305660871⟩ (by decide +kernel)

theorem p2808945832027 : Nat.Prime 2808945832027 :=
  certified 2808945832027 3 42 [2, 3, 181, 193, 13401587]
    ⟨p2, p3, p181, p193, p13401587⟩ (by decide +kernel)

theorem p2810360546549 : Nat.Prime 2810360546549 :=
  certified 2810360546549 2 42 [2, 2, 1301, 540038537]
    ⟨p2, p2, p1301, p540038537⟩ (by decide +kernel)

theorem p2810642190557 : Nat.Prime 2810642190557 :=
  certified 2810642190557 2 42 [2, 2, 23, 6317, 4836229]
    ⟨p2, p2, p23, p6317, p4836229⟩ (by decide +kernel)

theorem p2810964087647 : Nat.Prime 2810964087647 :=
  certified 2810964087647 5 42 [2, 11, 13, 61, 161123701]
    ⟨p2, p11, p13, p61, p161123701⟩ (by decide +kernel)

theorem p2811057977621 : Nat.Prime 2811057977621 :=
  certified 2811057977621 2 42 [2, 2, 5, 43, 5801, 563467]
    ⟨p2, p2, p5, p43, p5801, p563467⟩ (by decide +kernel)

theorem p2811125042641 : Nat.Prime 2811125042641 :=
  certified 2811125042641 7 42 [2, 2, 2, 2, 3, 3, 3, 3, 5, 47, 9230119]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p5, p47, p9230119⟩ (by decide +kernel)

theorem p2811359777519 : Nat.Prime 2811359777519 :=
  certified 2811359777519 13 42 [2, 3181, 441898739]
    ⟨p2, p3181, p441898739⟩ (by decide +kernel)

theorem p2811366484357 : Nat.Prime 2811366484357 :=
  certified 2811366484357 2 42 [2, 2, 3, 53993, 4339091]
    ⟨p2, p2, p3, p53993, p4339091⟩ (by decide +kernel)

theorem p2811889643149 : Nat.Prime 2811889643149 :=
  certified 2811889643149 2 42 [2, 2, 3, 3, 2239, 34885237]
    ⟨p2, p2, p3, p3, p2239, p34885237⟩ (by decide +kernel)

theorem p2812204903307 : Nat.Prime 2812204903307 :=
  certified 2812204903307 2 42 [2, 307, 4580138279]
    ⟨p2, p307, p4580138279⟩ (by decide +kernel)

theorem p2812305522023 : Nat.Prime 2812305522023 :=
  certified 2812305522023 5 42 [2, 91127, 15430693]
    ⟨p2, p91127, p15430693⟩ (by decide +kernel)

theorem p2812332353923 : Nat.Prime 2812332353923 :=
  certified 2812332353923 7 42 [2, 3, 3, 7, 13, 1716930619]
    ⟨p2, p3, p3, p7, p13, p1716930619⟩ (by decide +kernel)

theorem p2812708014757 : Nat.Prime 2812708014757 :=
  certified 2812708014757 5 42 [2, 2, 3, 234392334563]
    ⟨p2, p2, p3, p234392334563⟩ (by decide +kernel)

theorem p2812889145887 : Nat.Prime 2812889145887 :=
  certified 2812889145887 5 42 [2, 23, 8243, 7418387]
    ⟨p2, p23, p8243, p7418387⟩ (by decide +kernel)

theorem p2812989776783 : Nat.Prime 2812989776783 :=
  certified 2812989776783 5 42 [2, 97, 827, 17533189]
    ⟨p2, p97, p827, p17533189⟩ (by decide +kernel)

theorem p2813170916999 : Nat.Prime 2813170916999 :=
  certified 2813170916999 11 42 [2, 13, 83, 1303600981]
    ⟨p2, p13, p83, p1303600981⟩ (by decide +kernel)

theorem p2813432574053 : Nat.Prime 2813432574053 :=
  certified 2813432574053 2 42 [2, 2, 67, 67, 156684817]
    ⟨p2, p2, p67, p67, p156684817⟩ (by decide +kernel)

theorem p2814076705439 : Nat.Prime 2814076705439 :=
  certified 2814076705439 17 42 [2, 23, 37, 1163, 1421663]
    ⟨p2, p23, p37, p1163, p1421663⟩ (by decide +kernel)

theorem p2815271226457 : Nat.Prime 2815271226457 :=
  certified 2815271226457 10 42 [2, 2, 2, 3, 13, 13, 3359, 206639]
    ⟨p2, p2, p2, p3, p13, p13, p3359, p206639⟩ (by decide +kernel)

theorem p2815304784317 : Nat.Prime 2815304784317 :=
  certified 2815304784317 2 42 [2, 2, 281, 4441, 563999]
    ⟨p2, p2, p281, p4441, p563999⟩ (by decide +kernel)

theorem p2815345054021 : Nat.Prime 2815345054021 :=
  certified 2815345054021 2 42 [2, 2, 3, 5, 59, 359, 2215307]
    ⟨p2, p2, p3, p5, p59, p359, p2215307⟩ (by decide +kernel)

theorem p2815673931769 : Nat.Prime 2815673931769 :=
  certified 2815673931769 7 42 [2, 2, 2, 3, 281, 417507997]
    ⟨p2, p2, p2, p3, p281, p417507997⟩ (by decide +kernel)

theorem p2815727628143 : Nat.Prime 2815727628143 :=
  certified 2815727628143 5 42 [2, 11, 13, 23, 428052239]
    ⟨p2, p11, p13, p23, p428052239⟩ (by decide +kernel)

theorem p2815908856477 : Nat.Prime 2815908856477 :=
  certified 2815908856477 2 42 [2, 2, 3, 234659071373]
    ⟨p2, p2, p3, p234659071373⟩ (by decide +kernel)

theorem p2815915568707 : Nat.Prime 2815915568707 :=
  certified 2815915568707 2 42 [2, 3, 3, 2161, 72392297]
    ⟨p2, p3, p3, p2161, p72392297⟩ (by decide +kernel)

theorem p2815928993233 : Nat.Prime 2815928993233 :=
  certified 2815928993233 10 42 [2, 2, 2, 2, 3, 3, 3, 3, 2172784717]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p2172784717⟩ (by decide +kernel)

theorem p2816519705999 : Nat.Prime 2816519705999 :=
  certified 2816519705999 17 42 [2, 73, 457, 42212759]
    ⟨p2, p73, p457, p42212759⟩ (by decide +kernel)

theorem p2817056771273 : Nat.Prime 2817056771273 :=
  certified 2817056771273 3 42 [2, 2, 2, 419603, 839203]
    ⟨p2, p2, p2, p419603, p839203⟩ (by decide +kernel)

theorem p2817123904963 : Nat.Prime 2817123904963 :=
  certified 2817123904963 2 42 [2, 3, 3, 3, 146309, 356567]
    ⟨p2, p3, p3, p3, p146309, p356567⟩ (by decide +kernel)

theorem p2817238042343 : Nat.Prime 2817238042343 :=
  certified 2817238042343 5 42 [2, 7607, 185174053]
    ⟨p2, p7607, p185174053⟩ (by decide +kernel)

theorem p2817620744927 : Nat.Prime 2817620744927 :=
  certified 2817620744927 5 42 [2, 13, 108370028651]
    ⟨p2, p13, p108370028651⟩ (by decide +kernel)

theorem p2818211634947 : Nat.Prime 2818211634947 :=
  certified 2818211634947 2 42 [2, 271, 5199652463]
    ⟨p2, p271, p5199652463⟩ (by decide +kernel)

theorem p2818225064861 : Nat.Prime 2818225064861 :=
  certified 2818225064861 2 42 [2, 2, 5, 2777, 50742259]
    ⟨p2, p2, p5, p2777, p50742259⟩ (by decide +kernel)

theorem p2818513818427 : Nat.Prime 2818513818427 :=
  certified 2818513818427 3 42 [2, 3, 23, 1567, 13033831]
    ⟨p2, p3, p23, p1567, p13033831⟩ (by decide +kernel)

theorem p2818574257277 : Nat.Prime 2818574257277 :=
  certified 2818574257277 2 42 [2, 2, 704643564319]
    ⟨p2, p2, p704643564319⟩ (by decide +kernel)

theorem p2818876460381 : Nat.Prime 2818876460381 :=
  certified 2818876460381 2 42 [2, 2, 5, 140943823019]
    ⟨p2, p2, p5, p140943823019⟩ (by decide +kernel)

theorem p2819239125403 : Nat.Prime 2819239125403 :=
  certified 2819239125403 2 42 [2, 3, 7, 67124741081]
    ⟨p2, p3, p7, p67124741081⟩ (by decide +kernel)

theorem p2819420466601 : Nat.Prime 2819420466601 :=
  certified 2819420466601 11 42 [2, 2, 2, 3, 5, 5, 29, 193, 839563]
    ⟨p2, p2, p2, p3, p5, p5, p29, p193, p839563⟩ (by decide +kernel)

theorem p2819480915137 : Nat.Prime 2819480915137 :=
  certified 2819480915137 10 42 [2, 2, 2, 2, 2, 2, 3, 17491, 839563]
    ⟨p2, p2, p2, p2, p2, p2, p3, p17491, p839563⟩ (by decide +kernel)

theorem p2819722715189 : Nat.Prime 2819722715189 :=
  certified 2819722715189 2 42 [2, 2, 704930678797]
    ⟨p2, p2, p704930678797⟩ (by decide +kernel)

theorem p2819957808517 : Nat.Prime 2819957808517 :=
  certified 2819957808517 2 42 [2, 2, 3, 234996484043]
    ⟨p2, p2, p3, p234996484043⟩ (by decide +kernel)

theorem p2820004828367 : Nat.Prime 2820004828367 :=
  certified 2820004828367 5 42 [2, 11, 128182037653]
    ⟨p2, p11, p128182037653⟩ (by decide +kernel)

theorem p2820159324863 : Nat.Prime 2820159324863 :=
  certified 2820159324863 11 42 [2, 11, 167, 767599163]
    ⟨p2, p11, p167, p767599163⟩ (by decide +kernel)

theorem p2820327260519 : Nat.Prime 2820327260519 :=
  certified 2820327260519 13 42 [2, 3803, 370802953]
    ⟨p2, p3803, p370802953⟩ (by decide +kernel)

theorem p2821146858949 : Nat.Prime 2821146858949 :=
  certified 2821146858949 2 42 [2, 2, 3, 11, 37, 577630397]
    ⟨p2, p2, p3, p11, p37, p577630397⟩ (by decide +kernel)

theorem p2821254356273 : Nat.Prime 2821254356273 :=
  certified 2821254356273 3 42 [2, 2, 2, 2, 11, 19087, 839831]
    ⟨p2, p2, p2, p2, p11, p19087, p839831⟩ (by decide +kernel)

theorem p2821287949541 : Nat.Prime 2821287949541 :=
  certified 2821287949541 2 42 [2, 2, 5, 5081, 27763117]
    ⟨p2, p2, p5, p5081, p27763117⟩ (by decide +kernel)

theorem p2821469356507 : Nat.Prime 2821469356507 :=
  certified 2821469356507 2 42 [2, 3, 470244892751]
    ⟨p2, p3, p470244892751⟩ (by decide +kernel)

theorem p2821731399589 : Nat.Prime 2821731399589 :=
  certified 2821731399589 6 42 [2, 2, 3, 131, 1794994529]
    ⟨p2, p2, p3, p131, p1794994529⟩ (by decide +kernel)

theorem p2822262241679 : Nat.Prime 2822262241679 :=
  certified 2822262241679 11 42 [2, 11, 23, 71, 78557653]
    ⟨p2, p11, p23, p71, p78557653⟩ (by decide +kernel)

theorem p2822806573021 : Nat.Prime 2822806573021 :=
  certified 2822806573021 11 42 [2, 2, 3, 3, 5, 7, 2240322677]
    ⟨p2, p2, p3, p3, p5, p7, p2240322677⟩ (by decide +kernel)

theorem p2822961147869 : Nat.Prime 2822961147869 :=
  certified 2822961147869 2 42 [2, 2, 1301, 542459867]
    ⟨p2, p2, p1301, p542459867⟩ (by decide +kernel)

theorem p2823041796427 : Nat.Prime 2823041796427 :=
  certified 2823041796427 2 42 [2, 3, 3, 156835655357]
    ⟨p2, p3, p3, p156835655357⟩ (by decide +kernel)

theorem p2823451777891 : Nat.Prime 2823451777891 :=
  certified 2823451777891 2 42 [2, 3, 3, 3, 5, 10457228807]
    ⟨p2, p3, p3, p3, p5, p10457228807⟩ (by decide +kernel)

theorem p2823465220427 : Nat.Prime 2823465220427 :=
  certified 2823465220427 2 42 [2, 19, 74301716327]
    ⟨p2, p19, p74301716327⟩ (by decide +kernel)

theorem p2823485384141 : Nat.Prime 2823485384141 :=
  certified 2823485384141 2 42 [2, 2, 5, 10159, 13896473]
    ⟨p2, p2, p5, p10159, p13896473⟩ (by decide +kernel)

theorem p2823747520739 : Nat.Prime 2823747520739 :=
  certified 2823747520739 2 42 [2, 1411873760369]
    ⟨p2, p1411873760369⟩ (by decide +kernel)

theorem p2824170997651 : Nat.Prime 2824170997651 :=
  certified 2824170997651 2 42 [2, 3, 5, 5, 421, 44721631]
    ⟨p2, p3, p5, p5, p421, p44721631⟩ (by decide +kernel)

theorem p2824177719787 : Nat.Prime 2824177719787 :=
  certified 2824177719787 2 42 [2, 3, 470696286631]
    ⟨p2, p3, p470696286631⟩ (by decide +kernel)

theorem p2824251663421 : Nat.Prime 2824251663421 :=
  certified 2824251663421 7 42 [2, 2, 3, 3, 3, 5, 11, 197, 2413519]
    ⟨p2, p2, p3, p3, p3, p5, p11, p197, p2413519⟩ (by decide +kernel)

theorem p2824897032029 : Nat.Prime 2824897032029 :=
  certified 2824897032029 2 42 [2, 2, 4201, 168108607]
    ⟨p2, p2, p4201, p168108607⟩ (by decide +kernel)

theorem p2825629883519 : Nat.Prime 2825629883519 :=
  certified 2825629883519 7 42 [2, 13, 108678072443]
    ⟨p2, p13, p108678072443⟩ (by decide +kernel)

theorem p2826194714471 : Nat.Prime 2826194714471 :=
  certified 2826194714471 7 42 [2, 5, 17, 59, 281774149]
    ⟨p2, p5, p17, p59, p281774149⟩ (by decide +kernel)

theorem p2827768470239 : Nat.Prime 2827768470239 :=
  certified 2827768470239 11 42 [2, 3361, 420673679]
    ⟨p2, p3361, p420673679⟩ (by decide +kernel)

theorem p2828185521817 : Nat.Prime 2828185521817 :=
  certified 2828185521817 10 42 [2, 2, 2, 3, 140143, 840863]
    ⟨p2, p2, p2, p3, p140143, p840863⟩ (by decide +kernel)

theorem p2828508421469 : Nat.Prime 2828508421469 :=
  certified 2828508421469 2 42 [2, 2, 47, 47, 67, 4777789]
    ⟨p2, p2, p47, p47, p67, p4777789⟩ (by decide +kernel)

theorem p2828629513601 : Nat.Prime 2828629513601 :=
  certified 2828629513601 3 42 [2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 2389, 33637]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p5, p11, p2389, p33637⟩ (by decide +kernel)

theorem p2829282108613 : Nat.Prime 2829282108613 :=
  certified 2829282108613 2 42 [2, 2, 3, 235773509051]
    ⟨p2, p2, p3, p235773509051⟩ (by decide +kernel)

theorem p2829497416301 : Nat.Prime 2829497416301 :=
  certified 2829497416301 2 42 [2, 2, 5, 5, 2083, 13583761]
    ⟨p2, p2, p5, p5, p2083, p13583761⟩ (by decide +kernel)

theorem p2830466394191 : Nat.Prime 2830466394191 :=
  certified 2830466394191 7 42 [2, 5, 317, 892891607]
    ⟨p2, p5, p317, p892891607⟩ (by decide +kernel)

theorem p2830998058241 : Nat.Prime 2830998058241 :=
  certified 2830998058241 3 42 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 239, 841277]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p5, p11, p239, p841277⟩ (by decide +kernel)

theorem p2831381694179 : Nat.Prime 2831381694179 :=
  certified 2831381694179 2 42 [2, 1415690847089]
    ⟨p2, p1415690847089⟩ (by decide +kernel)

theorem p2832714526463 : Nat.Prime 2832714526463 :=
  certified 2832714526463 5 42 [2, 59, 24006055309]
    ⟨p2, p59, p24006055309⟩ (by decide +kernel)

theorem p2832835708513 : Nat.Prime 2832835708513 :=
  certified 2832835708513 5 42 [2, 2, 2, 2, 2, 3, 3, 3, 3, 593, 1843027]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p593, p1843027⟩ (by decide +kernel)

theorem p2832869370757 : Nat.Prime 2832869370757 :=
  certified 2832869370757 2 42 [2, 2, 3, 4637, 50910599]
    ⟨p2, p2, p3, p4637, p50910599⟩ (by decide +kernel)

theorem p2833239667651 : Nat.Prime 2833239667651 :=
  certified 2833239667651 2 42 [2, 3, 5, 5, 7, 211, 12788263]
    ⟨p2, p3, p5, p5, p7, p211, p12788263⟩ (by decide +kernel)

theorem p2834633547743 : Nat.Prime 2834633547743 :=
  certified 2834633547743 5 42 [2, 61, 23234701211]
    ⟨p2, p61, p23234701211⟩ (by decide +kernel)

theorem p2834815383437 : Nat.Prime 2834815383437 :=
  certified 2834815383437 2 42 [2, 2, 708703845859]
    ⟨p2, p2, p708703845859⟩ (by decide +kernel)

theorem p2835475428691 : Nat.Prime 2835475428691 :=
  certified 2835475428691 2 42 [2, 3, 3, 3, 3, 5, 3500586949]
    ⟨p2, p3, p3, p3, p3, p5, p3500586949⟩ (by decide +kernel)

theorem p2836634061341 : Nat.Prime 2836634061341 :=
  certified 2836634061341 2 42 [2, 2, 5, 257, 551874331]
    ⟨p2, p2, p5, p257, p551874331⟩ (by decide +kernel)

theorem p2836687952999 : Nat.Prime 2836687952999 :=
  certified 2836687952999 19 42 [2, 23, 2111, 29212283]
    ⟨p2, p23, p2111, p29212283⟩ (by decide +kernel)

theorem p2836991129543 : Nat.Prime 2836991129543 :=
  certified 2836991129543 5 42 [2, 1418495564771]
    ⟨p2, p1418495564771⟩ (by decide +kernel)

theorem p2837294318317 : Nat.Prime 2837294318317 :=
  certified 2837294318317 2 42 [2, 2, 3, 236441193193]
    ⟨p2, p2, p3, p236441193193⟩ (by decide +kernel)

theorem p2837745762659 : Nat.Prime 2837745762659 :=
  certified 2837745762659 2 42 [2, 1418872881329]
    ⟨p2, p1418872881329⟩ (by decide +kernel)

theorem p2837907482869 : Nat.Prime 2837907482869 :=
  certified 2837907482869 6 42 [2, 2, 3, 3, 78830763413]
    ⟨p2, p2, p3, p3, p78830763413⟩ (by decide +kernel)

theorem p2838102900449 : Nat.Prime 2838102900449 :=
  certified 2838102900449 3 42 [2, 2, 2, 2, 2, 71, 1483, 842323]
    ⟨p2, p2, p2, p2, p2, p71, p1483, p842323⟩ (by decide +kernel)

theorem p2838224197987 : Nat.Prime 2838224197987 :=
  certified 2838224197987 2 42 [2, 3, 53, 4969, 1796183]
    ⟨p2, p3, p53, p4969, p1796183⟩ (by decide +kernel)

theorem p2838325281227 : Nat.Prime 2838325281227 :=
  certified 2838325281227 2 42 [2, 1419162640613]
    ⟨p2, p1419162640613⟩ (by decide +kernel)

theorem p2838830723681 : Nat.Prime 2838830723681 :=
  certified 2838830723681 11 42 [2, 2, 2, 2, 2, 5, 7, 21061, 120349]
    ⟨p2, p2, p2, p2, p2, p5, p7, p21061, p120349⟩ (by decide +kernel)

theorem p2839201409953 : Nat.Prime 2839201409953 :=
  certified 2839201409953 5 42 [2, 2, 2, 2, 2, 3, 3, 3, 3286112743]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3286112743⟩ (by decide +kernel)

theorem p2839626044083 : Nat.Prime 2839626044083 :=
  certified 2839626044083 2 42 [2, 3, 3, 3, 47, 103, 10862563]
    ⟨p2, p3, p3, p3, p47, p103, p10862563⟩ (by decide +kernel)

theorem p2839969818671 : Nat.Prime 2839969818671 :=
  certified 2839969818671 13 42 [2, 5, 15121, 18781627]
    ⟨p2, p5, p15121, p18781627⟩ (by decide +kernel)

theorem p2840596755553 : Nat.Prime 2840596755553 :=
  certified 2840596755553 5 42 [2, 2, 2, 2, 2, 3, 3, 43, 101, 2271053]
    ⟨p2, p2, p2, p2, p2, p3, p3, p43, p101, p2271053⟩ (by decide +kernel)

theorem p2840731589747 : Nat.Prime 2840731589747 :=
  certified 2840731589747 2 42 [2, 19, 74756094467]
    ⟨p2, p19, p74756094467⟩ (by decide +kernel)

theorem p2841156338309 : Nat.Prime 2841156338309 :=
  certified 2841156338309 2 42 [2, 2, 887, 800776871]
    ⟨p2, p2, p887, p800776871⟩ (by decide +kernel)

theorem p2841338383127 : Nat.Prime 2841338383127 :=
  certified 2841338383127 5 42 [2, 1420669191563]
    ⟨p2, p1420669191563⟩ (by decide +kernel)

theorem p2841783406079 : Nat.Prime 2841783406079 :=
  certified 2841783406079 7 42 [2, 59, 59, 408184919]
    ⟨p2, p59, p59, p408184919⟩ (by decide +kernel)

theorem p2841985700699 : Nat.Prime 2841985700699 :=
  certified 2841985700699 2 42 [2, 1093907, 1299007]
    ⟨p2, p1093907, p1299007⟩ (by decide +kernel)

theorem p2842295899909 : Nat.Prime 2842295899909 :=
  certified 2842295899909 2 42 [2, 2, 3, 857, 276380387]
    ⟨p2, p2, p3, p857, p276380387⟩ (by decide +kernel)

theorem p2842518444509 : Nat.Prime 2842518444509 :=
  certified 2842518444509 2 42 [2, 2, 17, 41801741831]
    ⟨p2, p2, p17, p41801741831⟩ (by decide +kernel)

theorem p2842997282159 : Nat.Prime 2842997282159 :=
  certified 2842997282159 11 42 [2, 11, 129227149189]
    ⟨p2, p11, p129227149189⟩ (by decide +kernel)

theorem p2843469415027 : Nat.Prime 2843469415027 :=
  certified 2843469415027 13 42 [2, 3, 3, 3, 14243, 3697033]
    ⟨p2, p3, p3, p3, p14243, p3697033⟩ (by decide +kernel)

theorem p2843833655653 : Nat.Prime 2843833655653 :=
  certified 2843833655653 2 42 [2, 2, 3, 11, 911, 23648951]
    ⟨p2, p2, p3, p11, p911, p23648951⟩ (by decide +kernel)

theorem p2843955078407 : Nat.Prime 2843955078407 :=
  certified 2843955078407 5 42 [2, 13, 109382887631]
    ⟨p2, p13, p109382887631⟩ (by decide +kernel)

theorem p2844110229581 : Nat.Prime 2844110229581 :=
  certified 2844110229581 2 42 [2, 2, 5, 17, 8365030087]
    ⟨p2, p2, p5, p17, p8365030087⟩ (by decide +kernel)

theorem p2844191179667 : Nat.Prime 2844191179667 :=
  certified 2844191179667 2 42 [2, 19, 53, 1412210119]
    ⟨p2, p19, p53, p1412210119⟩ (by decide +kernel)

theorem p2844562215877 : Nat.Prime 2844562215877 :=
  certified 2844562215877 2 42 [2, 2, 3, 103, 211, 10907231]
    ⟨p2, p2, p3, p103, p211, p10907231⟩ (by decide +kernel)

theorem p2845385327927 : Nat.Prime 2845385327927 :=
  certified 2845385327927 5 42 [2, 23, 17317, 3571993]
    ⟨p2, p23, p17317, p3571993⟩ (by decide +kernel)

theorem p2845655226587 : Nat.Prime 2845655226587 :=
  certified 2845655226587 2 42 [2, 1422827613293]
    ⟨p2, p1422827613293⟩ (by decide +kernel)

theorem p2845857658993 : Nat.Prime 2845857658993 :=
  certified 2845857658993 5 42 [2, 2, 2, 2, 3, 491, 120750919]
    ⟨p2, p2, p2, p2, p3, p491, p120750919⟩ (by decide +kernel)

theorem p2845877902507 : Nat.Prime 2845877902507 :=
  certified 2845877902507 2 42 [2, 3, 3, 3, 883, 59684533]
    ⟨p2, p3, p3, p3, p883, p59684533⟩ (by decide +kernel)

theorem p2845999364927 : Nat.Prime 2845999364927 :=
  certified 2845999364927 5 42 [2, 349, 4077362987]
    ⟨p2, p349, p4077362987⟩ (by decide +kernel)

theorem p2846404262579 : Nat.Prime 2846404262579 :=
  certified 2846404262579 6 42 [2, 19, 587, 127607113]
    ⟨p2, p19, p587, p127607113⟩ (by decide +kernel)

theorem p2846438005277 : Nat.Prime 2846438005277 :=
  certified 2846438005277 2 42 [2, 2, 711609501319]
    ⟨p2, p2, p711609501319⟩ (by decide +kernel)

theorem p2847227641127 : Nat.Prime 2847227641127 :=
  certified 2847227641127 5 42 [2, 11, 131, 987934643]
    ⟨p2, p11, p131, p987934643⟩ (by decide +kernel)

theorem p2847389624477 : Nat.Prime 2847389624477 :=
  certified 2847389624477 2 42 [2, 2, 313, 2274272863]
    ⟨p2, p2, p313, p2274272863⟩ (by decide +kernel)

theorem p2847895879861 : Nat.Prime 2847895879861 :=
  certified 2847895879861 2 42 [2, 2, 3, 3, 3, 5, 607, 8688437]
    ⟨p2, p2, p3, p3, p3, p5, p607, p8688437⟩ (by decide +kernel)

theorem p2848186146613 : Nat.Prime 2848186146613 :=
  certified 2848186146613 5 42 [2, 2, 3, 59, 4022861789]
    ⟨p2, p2, p3, p59, p4022861789⟩ (by decide +kernel)

theorem p2848226653549 : Nat.Prime 2848226653549 :=
  certified 2848226653549 2 42 [2, 2, 3, 3, 127, 251, 2481959]
    ⟨p2, p2, p3, p3, p127, p251, p2481959⟩ (by decide +kernel)

theorem p2848429177271 : Nat.Prime 2848429177271 :=
  certified 2848429177271 13 42 [2, 5, 31, 4639, 1980703]
    ⟨p2, p5, p31, p4639, p1980703⟩ (by decide +kernel)

theorem p2848530440461 : Nat.Prime 2848530440461 :=
  certified 2848530440461 2 42 [2, 2, 3, 5, 98473, 482117]
    ⟨p2, p2, p3, p5, p98473, p482117⟩ (by decide +kernel)

theorem p2848611454867 : Nat.Prime 2848611454867 :=
  certified 2848611454867 2 42 [2, 3, 3, 3, 17, 3103062587]
    ⟨p2, p3, p3, p3, p17, p3103062587⟩ (by decide +kernel)

theorem p2848746479233 : Nat.Prime 2848746479233 :=
  certified 2848746479233 10 42 [2, 2, 2, 2, 2, 2, 2, 3, 7418610623]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7418610623⟩ (by decide +kernel)

theorem p2848847748937 : Nat.Prime 2848847748937 :=
  certified 2848847748937 5 42 [2, 2, 2, 3, 7, 57397, 295441]
    ⟨p2, p2, p2, p3, p7, p57397, p295441⟩ (by decide +kernel)

theorem p2849131315729 : Nat.Prime 2849131315729 :=
  certified 2849131315729 11 42 [2, 2, 2, 2, 3, 3, 3, 3, 3623, 606791]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p3623, p606791⟩ (by decide +kernel)

theorem p2849239344883 : Nat.Prime 2849239344883 :=
  certified 2849239344883 5 42 [2, 3, 7, 619, 109594559]
    ⟨p2, p3, p7, p619, p109594559⟩ (by decide +kernel)

theorem p2849684986199 : Nat.Prime 2849684986199 :=
  certified 2849684986199 7 42 [2, 23, 97, 638656429]
    ⟨p2, p23, p97, p638656429⟩ (by decide +kernel)

theorem p2849826788429 : Nat.Prime 2849826788429 :=
  certified 2849826788429 2 42 [2, 2, 13441, 53006227]
    ⟨p2, p2, p13441, p53006227⟩ (by decide +kernel)

theorem p2849928077749 : Nat.Prime 2849928077749 :=
  certified 2849928077749 2 42 [2, 2, 3, 237494006479]
    ⟨p2, p2, p3, p237494006479⟩ (by decide +kernel)

theorem p2850164426861 : Nat.Prime 2850164426861 :=
  certified 2850164426861 2 42 [2, 2, 5, 142508221343]
    ⟨p2, p2, p5, p142508221343⟩ (by decide +kernel)

theorem p2850414292469 : Nat.Prime 2850414292469 :=
  certified 2850414292469 2 42 [2, 2, 43, 59, 280884341]
    ⟨p2, p2, p43, p59, p280884341⟩ (by decide +kernel)

theorem p2850454812239 : Nat.Prime 2850454812239 :=
  certified 2850454812239 11 42 [2, 11, 373, 347362273]
    ⟨p2, p11, p373, p347362273⟩ (by decide +kernel)

theorem p2850650661767 : Nat.Prime 2850650661767 :=
  certified 2850650661767 5 42 [2, 1425325330883]
    ⟨p2, p1425325330883⟩ (by decide +kernel)

theorem p2851177462829 : Nat.Prime 2851177462829 :=
  certified 2851177462829 2 42 [2, 2, 712794365707]
    ⟨p2, p2, p712794365707⟩ (by decide +kernel)

theorem p2851602991541 : Nat.Prime 2851602991541 :=
  certified 2851602991541 2 42 [2, 2, 5, 142580149577]
    ⟨p2, p2, p5, p142580149577⟩ (by decide +kernel)

theorem p2852055572629 : Nat.Prime 2852055572629 :=
  certified 2852055572629 2 42 [2, 2, 3, 37, 359, 17892893]
    ⟨p2, p2, p3, p37, p359, p17892893⟩ (by decide +kernel)

theorem p2852237966269 : Nat.Prime 2852237966269 :=
  certified 2852237966269 2 42 [2, 2, 3, 563, 422178503]
    ⟨p2, p2, p3, p563, p422178503⟩ (by decide +kernel)

theorem p2852251477319 : Nat.Prime 2852251477319 :=
  certified 2852251477319 17 42 [2, 1426125738659]
    ⟨p2, p1426125738659⟩ (by decide +kernel)

theorem p2852616282721 : Nat.Prime 2852616282721 :=
  certified 2852616282721 23 42 [2, 2, 2, 2, 2, 3, 5, 5942950589]
    ⟨p2, p2, p2, p2, p2, p3, p5, p5942950589⟩ (by decide +kernel)

theorem p2853102726767 : Nat.Prime 2853102726767 :=
  certified 2853102726767 5 42 [2, 23, 109, 241, 2361109]
    ⟨p2, p23, p109, p241, p2361109⟩ (by decide +kernel)

theorem p2853454072867 : Nat.Prime 2853454072867 :=
  certified 2853454072867 2 42 [2, 3, 475575678811]
    ⟨p2, p3, p475575678811⟩ (by decide +kernel)

theorem p2853690568273 : Nat.Prime 2853690568273 :=
  certified 2853690568273 5 42 [2, 2, 2, 2, 3, 3, 2267, 8741639]
    ⟨p2, p2, p2, p2, p3, p3, p2267, p8741639⟩ (by decide +kernel)

theorem p2853798683759 : Nat.Prime 2853798683759 :=
  certified 2853798683759 7 42 [2, 11, 129718121989]
    ⟨p2, p11, p129718121989⟩ (by decide +kernel)

theorem p2853960860687 : Nat.Prime 2853960860687 :=
  certified 2853960860687 5 42 [2, 13, 78229, 1403159]
    ⟨p2, p13, p78229, p1403159⟩ (by decide +kernel)

theorem p2854589339783 : Nat.Prime 2854589339783 :=
  certified 2854589339783 5 42 [2, 181, 7885605911]
    ⟨p2, p181, p7885605911⟩ (by decide +kernel)

theorem p2854751539181 : Nat.Prime 2854751539181 :=
  certified 2854751539181 3 42 [2, 2, 5, 81943, 1741913]
    ⟨p2, p2, p5, p81943, p1741913⟩ (by decide +kernel)

theorem p2855150298773 : Nat.Prime 2855150298773 :=
  certified 2855150298773 2 42 [2, 2, 713787574693]
    ⟨p2, p2, p713787574693⟩ (by decide +kernel)

theorem p2855278718597 : Nat.Prime 2855278718597 :=
  certified 2855278718597 2 42 [2, 2, 31, 41, 673, 834503]
    ⟨p2, p2, p31, p41, p673, p834503⟩ (by decide +kernel)

theorem p2855298996107 : Nat.Prime 2855298996107 :=
  certified 2855298996107 2 42 [2, 37, 109, 353991941]
    ⟨p2, p37, p109, p353991941⟩ (by decide +kernel)

theorem p2855657237159 : Nat.Prime 2855657237159 :=
  certified 2855657237159 11 42 [2, 11, 107, 1213108427]
    ⟨p2, p11, p107, p1213108427⟩ (by decide +kernel)

theorem p2856326464393 : Nat.Prime 2856326464393 :=
  certified 2856326464393 7 42 [2, 2, 2, 3, 119013602683]
    ⟨p2, p2, p2, p3, p119013602683⟩ (by decide +kernel)

theorem p2856427869313 : Nat.Prime 2856427869313 :=
  certified 2856427869313 10 42 [2, 2, 2, 2, 2, 2, 2, 3, 3, 2479538081]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p2479538081⟩ (by decide +kernel)

theorem p2856508994639 : Nat.Prime 2856508994639 :=
  certified 2856508994639 11 42 [2, 13, 109865730563]
    ⟨p2, p13, p109865730563⟩ (by decide +kernel)

theorem p2856732094967 : Nat.Prime 2856732094967 :=
  certified 2856732094967 5 42 [2, 1428366047483]
    ⟨p2, p1428366047483⟩ (by decide +kernel)

theorem p2856813224351 : Nat.Prime 2856813224351 :=
  certified 2856813224351 7 42 [2, 5, 5, 57136264487]
    ⟨p2, p5, p5, p57136264487⟩ (by decide +kernel)

theorem p2856840267949 : Nat.Prime 2856840267949 :=
  certified 2856840267949 6 42 [2, 2, 3, 1187, 200564467]
    ⟨p2, p2, p3, p1187, p200564467⟩ (by decide +kernel)

theorem p2856955203913 : Nat.Prime 2856955203913 :=
  certified 2856955203913 5 42 [2, 2, 2, 3, 10993, 10828691]
    ⟨p2, p2, p2, p3, p10993, p10828691⟩ (by decide +kernel)

theorem p2857306779527 : Nat.Prime 2857306779527 :=
  certified 2857306779527 5 42 [2, 895799, 1594837]
    ⟨p2, p895799, p1594837⟩ (by decide +kernel)

theorem p2858158790873 : Nat.Prime 2858158790873 :=
  certified 2858158790873 3 42 [2, 2, 2, 7, 11, 11, 499, 845303]
    ⟨p2, p2, p2, p7, p11, p11, p499, p845303⟩ (by decide +kernel)

theorem p2859146191777 : Nat.Prime 2859146191777 :=
  certified 2859146191777 5 42 [2, 2, 2, 2, 2, 3, 7, 35227, 120779]
    ⟨p2, p2, p2, p2, p2, p3, p7, p35227, p120779⟩ (by decide +kernel)

theorem p2859863178761 : Nat.Prime 2859863178761 :=
  certified 2859863178761 3 42 [2, 2, 2, 5, 7, 60397, 169111]
    ⟨p2, p2, p2, p5, p7, p60397, p169111⟩ (by decide +kernel)

theorem p2860350239597 : Nat.Prime 2860350239597 :=
  certified 2860350239597 2 42 [2, 2, 715087559899]
    ⟨p2, p2, p715087559899⟩ (by decide +kernel)

theorem p2860898233517 : Nat.Prime 2860898233517 :=
  certified 2860898233517 2 42 [2, 2, 715224558379]
    ⟨p2, p2, p715224558379⟩ (by decide +kernel)

theorem p2860911764927 : Nat.Prime 2860911764927 :=
  certified 2860911764927 5 42 [2, 59, 24245014957]
    ⟨p2, p59, p24245014957⟩ (by decide +kernel)

theorem p2861547775297 : Nat.Prime 2861547775297 :=
  certified 2861547775297 5 42 [2, 2, 2, 2, 2, 2, 3, 7, 67, 263, 120829]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p67, p263, p120829⟩ (by decide +kernel)

theorem p2861669572441 : Nat.Prime 2861669572441 :=
  certified 2861669572441 58 42 [2, 2, 2, 3, 5, 7, 41, 2063, 40277]
    ⟨p2, p2, p2, p3, p5, p7, p41, p2063, p40277⟩ (by decide +kernel)

theorem p2861811672719 : Nat.Prime 2861811672719 :=
  certified 2861811672719 19 42 [2, 23, 71, 876243623]
    ⟨p2, p23, p71, p876243623⟩ (by decide +kernel)

theorem p2862258295597 : Nat.Prime 2862258295597 :=
  certified 2862258295597 11 42 [2, 2, 3, 7, 7, 7, 23, 30234697]
    ⟨p2, p2, p3, p7, p7, p7, p23, p30234697⟩ (by decide +kernel)

theorem p2862400410589 : Nat.Prime 2862400410589 :=
  certified 2862400410589 6 42 [2, 2, 3, 238533367549]
    ⟨p2, p2, p3, p238533367549⟩ (by decide +kernel)

theorem p2862921528193 : Nat.Prime 2862921528193 :=
  certified 2862921528193 10 42 [2, 2, 2, 2, 2, 2, 2, 3, 11, 677774983]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p11, p677774983⟩ (by decide +kernel)

theorem p2863334395309 : Nat.Prime 2863334395309 :=
  certified 2863334395309 2 42 [2, 2, 3, 23, 131, 79193893]
    ⟨p2, p2, p3, p23, p131, p79193893⟩ (by decide +kernel)

theorem p2863368238033 : Nat.Prime 2863368238033 :=
  certified 2863368238033 10 42 [2, 2, 2, 2, 3, 3, 43, 4919, 94009]
    ⟨p2, p2, p2, p2, p3, p3, p43, p4919, p94009⟩ (by decide +kernel)

theorem p2863652526277 : Nat.Prime 2863652526277 :=
  certified 2863652526277 2 42 [2, 2, 3, 121229, 1968487]
    ⟨p2, p2, p3, p121229, p1968487⟩ (by decide +kernel)

theorem p2864139910127 : Nat.Prime 2864139910127 :=
  certified 2864139910127 5 42 [2, 11, 1571, 82869623]
    ⟨p2, p11, p1571, p82869623⟩ (by decide +kernel)

theorem p2864552864981 : Nat.Prime 2864552864981 :=
  certified 2864552864981 2 42 [2, 2, 5, 143227643249]
    ⟨p2, p2, p5, p143227643249⟩ (by decide +kernel)

theorem p2864992931639 : Nat.Prime 2864992931639 :=
  certified 2864992931639 11 42 [2, 83449, 17166131]
    ⟨p2, p83449, p17166131⟩ (by decide +kernel)

theorem p2865263758627 : Nat.Prime 2865263758627 :=
  certified 2865263758627 3 42 [2, 3, 17, 28090821163]
    ⟨p2, p3, p17, p28090821163⟩ (by decide +kernel)

theorem p2865541369661 : Nat.Prime 2865541369661 :=
  certified 2865541369661 2 42 [2, 2, 5, 143277068483]
    ⟨p2, p2, p5, p143277068483⟩ (by decide +kernel)

theorem p2865764822387 : Nat.Prime 2865764822387 :=
  certified 2865764822387 2 42 [2, 19, 29, 2600512543]
    ⟨p2, p19, p29, p2600512543⟩ (by decide +kernel)

theorem p2865785136757 : Nat.Prime 2865785136757 :=
  certified 2865785136757 2 42 [2, 2, 3, 23, 10383279481]
    ⟨p2, p2, p3, p23, p10383279481⟩ (by decide +kernel)

theorem p2865967968881 : Nat.Prime 2865967968881 :=
  certified 2865967968881 3 42 [2, 2, 2, 2, 5, 42323, 846457]
    ⟨p2, p2, p2, p2, p5, p42323, p846457⟩ (by decide +kernel)

theorem p2866069544357 : Nat.Prime 2866069544357 :=
  certified 2866069544357 2 42 [2, 2, 10067, 71174867]
    ⟨p2, p2, p10067, p71174867⟩ (by decide +kernel)

theorem p2866191438193 : Nat.Prime 2866191438193 :=
  certified 2866191438193 5 42 [2, 2, 2, 2, 3, 59712321629]
    ⟨p2, p2, p2, p2, p3, p59712321629⟩ (by decide +kernel)

theorem p2866557134279 : Nat.Prime 2866557134279 :=
  certified 2866557134279 11 42 [2, 3733, 383948183]
    ⟨p2, p3733, p383948183⟩ (by decide +kernel)

theorem p2866685810587 : Nat.Prime 2866685810587 :=
  certified 2866685810587 2 42 [2, 3, 13, 36752382187]
    ⟨p2, p3, p13, p36752382187⟩ (by decide +kernel)

theorem p2867173452359 : Nat.Prime 2867173452359 :=
  certified 2867173452359 13 42 [2, 151, 21101, 449929]
    ⟨p2, p151, p21101, p449929⟩ (by decide +kernel)

theorem p2867275049783 : Nat.Prime 2867275049783 :=
  certified 2867275049783 5 42 [2, 11, 13, 10025437237]
    ⟨p2, p11, p13, p10025437237⟩ (by decide +kernel)

theorem p2867376648887 : Nat.Prime 2867376648887 :=
  certified 2867376648887 5 42 [2, 1433688324443]
    ⟨p2, p1433688324443⟩ (by decide +kernel)

theorem p2867979507109 : Nat.Prime 2867979507109 :=
  certified 2867979507109 2 42 [2, 2, 3, 127, 24439, 77003]
    ⟨p2, p2, p3, p127, p24439, p77003⟩ (by decide +kernel)

theorem p2868040473787 : Nat.Prime 2868040473787 :=
  certified 2868040473787 2 42 [2, 3, 3, 159335581877]
    ⟨p2, p3, p3, p159335581877⟩ (by decide +kernel)

theorem p2868121763747 : Nat.Prime 2868121763747 :=
  certified 2868121763747 2 42 [2, 29, 29, 149, 11444197]
    ⟨p2, p29, p29, p149, p11444197⟩ (by decide +kernel)

theorem p2868209829179 : Nat.Prime 2868209829179 :=
  certified 2868209829179 2 42 [2, 19, 75479206031]
    ⟨p2, p19, p75479206031⟩ (by decide +kernel)

theorem p2869016029427 : Nat.Prime 2869016029427 :=
  certified 2869016029427 2 42 [2, 19, 75500421827]
    ⟨p2, p19, p75500421827⟩ (by decide +kernel)

theorem p2869158311693 : Nat.Prime 2869158311693 :=
  certified 2869158311693 2 42 [2, 2, 717289577923]
    ⟨p2, p2, p717289577923⟩ (by decide +kernel)

theorem p2869239617467 : Nat.Prime 2869239617467 :=
  certified 2869239617467 11 42 [2, 3, 29, 431, 38259589]
    ⟨p2, p3, p29, p431, p38259589⟩ (by decide +kernel)

theorem p2869368354071 : Nat.Prime 2869368354071 :=
  certified 2869368354071 7 42 [2, 5, 286936835407]
    ⟨p2, p5, p286936835407⟩ (by decide +kernel)

theorem p2869490317847 : Nat.Prime 2869490317847 :=
  certified 2869490317847 5 42 [2, 23, 62380224301]
    ⟨p2, p23, p62380224301⟩ (by decide +kernel)

theorem p2869591955947 : Nat.Prime 2869591955947 :=
  certified 2869591955947 2 42 [2, 3, 41, 11665007951]
    ⟨p2, p3, p41, p11665007951⟩ (by decide +kernel)

theorem p2869713924359 : Nat.Prime 2869713924359 :=
  certified 2869713924359 7 42 [2, 411473, 3487123]
    ⟨p2, p411473, p3487123⟩ (by decide +kernel)

theorem p2869808790539 : Nat.Prime 2869808790539 :=
  certified 2869808790539 2 42 [2, 14813, 96867913]
    ⟨p2, p14813, p96867913⟩ (by decide +kernel)

theorem p2869937539919 : Nat.Prime 2869937539919 :=
  certified 2869937539919 7 42 [2, 1434968769959]
    ⟨p2, p1434968769959⟩ (by decide +kernel)

theorem p2870073068461 : Nat.Prime 2870073068461 :=
  certified 2870073068461 2 42 [2, 2, 3, 5, 13, 3679580857]
    ⟨p2, p2, p3, p5, p13, p3679580857⟩ (by decide +kernel)

theorem p2870201815967 : Nat.Prime 2870201815967 :=
  certified 2870201815967 5 42 [2, 173, 8295380971]
    ⟨p2, p173, p8295380971⟩ (by decide +kernel)

theorem p2870337358829 : Nat.Prime 2870337358829 :=
  certified 2870337358829 2 42 [2, 2, 13109, 54739823]
    ⟨p2, p2, p13109, p54739823⟩ (by decide +kernel)

theorem p2870445789119 : Nat.Prime 2870445789119 :=
  certified 2870445789119 23 42 [2, 561277, 2557067]
    ⟨p2, p561277, p2557067⟩ (by decide +kernel)

theorem p2870689764643 : Nat.Prime 2870689764643 :=
  certified 2870689764643 3 42 [2, 3, 7, 103, 397, 1671511]
    ⟨p2, p3, p7, p103, p397, p1671511⟩ (by decide +kernel)

theorem p2870743982903 : Nat.Prime 2870743982903 :=
  certified 2870743982903 5 42 [2, 3491, 14519, 28319]
    ⟨p2, p3491, p14519, p28319⟩ (by decide +kernel)

theorem p2871069302903 : Nat.Prime 2871069302903 :=
  certified 2871069302903 5 42 [2, 37, 181, 214354883]
    ⟨p2, p37, p181, p214354883⟩ (by decide +kernel)

theorem p2871137080247 : Nat.Prime 2871137080247 :=
  certified 2871137080247 5 42 [2, 71, 59699, 338687]
    ⟨p2, p71, p59699, p338687⟩ (by decide +kernel)

theorem p2871401419429 : Nat.Prime 2871401419429 :=
  certified 2871401419429 14 42 [2, 2, 3, 43, 20627, 269779]
    ⟨p2, p2, p3, p43, p20627, p269779⟩ (by decide +kernel)

theorem p2871503091557 : Nat.Prime 2871503091557 :=
  certified 2871503091557 2 42 [2, 2, 11, 65261433899]
    ⟨p2, p2, p11, p65261433899⟩ (by decide +kernel)

theorem p2874181106227 : Nat.Prime 2874181106227 :=
  certified 2874181106227 3 42 [2, 3, 479030184371]
    ⟨p2, p3, p479030184371⟩ (by decide +kernel)

theorem p2874425240399 : Nat.Prime 2874425240399 :=
  certified 2874425240399 11 42 [2, 1437212620199]
    ⟨p2, p1437212620199⟩ (by decide +kernel)

theorem p2874493057477 : Nat.Prime 2874493057477 :=
  certified 2874493057477 2 42 [2, 2, 3, 5399, 44367677]
    ⟨p2, p2, p3, p5399, p44367677⟩ (by decide +kernel)

theorem p2874608348063 : Nat.Prime 2874608348063 :=
  certified 2874608348063 7 42 [2, 11, 47, 71, 2269, 17257]
    ⟨p2, p11, p47, p71, p2269, p17257⟩ (by decide +kernel)

theorem p2874757551119 : Nat.Prime 2874757551119 :=
  certified 2874757551119 11 42 [2, 83, 467, 37083119]
    ⟨p2, p83, p467, p37083119⟩ (by decide +kernel)

theorem p2875198400693 : Nat.Prime 2875198400693 :=
  certified 2875198400693 2 42 [2, 2, 18371, 39126863]
    ⟨p2, p2, p18371, p39126863⟩ (by decide +kernel)

theorem p2875815647317 : Nat.Prime 2875815647317 :=
  certified 2875815647317 2 42 [2, 2, 3, 3, 29, 2754612689]
    ⟨p2, p2, p3, p3, p29, p2754612689⟩ (by decide +kernel)

theorem p2876175172979 : Nat.Prime 2876175172979 :=
  certified 2876175172979 2 42 [2, 1438087586489]
    ⟨p2, p1438087586489⟩ (by decide +kernel)

theorem p2876934999221 : Nat.Prime 2876934999221 :=
  certified 2876934999221 2 42 [2, 2, 5, 421, 341678741]
    ⟨p2, p2, p5, p421, p341678741⟩ (by decide +kernel)

theorem p2876989276517 : Nat.Prime 2876989276517 :=
  certified 2876989276517 2 42 [2, 2, 151, 4763227279]
    ⟨p2, p2, p151, p4763227279⟩ (by decide +kernel)

theorem p2877525290903 : Nat.Prime 2877525290903 :=
  certified 2877525290903 5 42 [2, 1438762645451]
    ⟨p2, p1438762645451⟩ (by decide +kernel)

theorem p2879941367467 : Nat.Prime 2879941367467 :=
  certified 2879941367467 2 42 [2, 3, 3, 159996742637]
    ⟨p2, p3, p3, p159996742637⟩ (by decide +kernel)

theorem p2880457290461 : Nat.Prime 2880457290461 :=
  certified 2880457290461 2 42 [2, 2, 5, 251, 573796273]
    ⟨p2, p2, p5, p251, p573796273⟩ (by decide +kernel)

theorem p2880593067283 : Nat.Prime 2880593067283 :=
  certified 2880593067283 2 42 [2, 3, 7, 7, 71, 137999093]
    ⟨p2, p3, p7, p7, p71, p137999093⟩ (by decide +kernel)

theorem p2880898576979 : Nat.Prime 2880898576979 :=
  certified 2880898576979 2 42 [2, 1440449288489]
    ⟨p2, p1440449288489⟩ (by decide +kernel)

theorem p2881020785437 : Nat.Prime 2881020785437 :=
  certified 2881020785437 2 42 [2, 2, 3, 3, 17, 269, 17500187]
    ⟨p2, p2, p3, p3, p17, p269, p17500187⟩ (by decide +kernel)

theorem p2881170154781 : Nat.Prime 2881170154781 :=
  certified 2881170154781 2 42 [2, 2, 5, 17, 5569, 1521643]
    ⟨p2, p2, p5, p17, p5569, p1521643⟩ (by decide +kernel)

theorem p2881428164519 : Nat.Prime 2881428164519 :=
  certified 2881428164519 7 42 [2, 19, 12379, 6125459]
    ⟨p2, p19, p12379, p6125459⟩ (by decide +kernel)

theorem p2881781251507 : Nat.Prime 2881781251507 :=
  certified 2881781251507 2 42 [2, 3, 3, 23, 6960824279]
    ⟨p2, p3, p3, p23, p6960824279⟩ (by decide +kernel)

theorem p2881801622549 : Nat.Prime 2881801622549 :=
  certified 2881801622549 2 42 [2, 2, 757, 951717841]
    ⟨p2, p2, p757, p951717841⟩ (by decide +kernel)

theorem p2881923848509 : Nat.Prime 2881923848509 :=
  certified 2881923848509 7 42 [2, 2, 3, 433, 554642773]
    ⟨p2, p2, p3, p433, p554642773⟩ (by decide +kernel)

theorem p2881937431033 : Nat.Prime 2881937431033 :=
  certified 2881937431033 5 42 [2, 2, 2, 3, 11, 53, 205970371]
    ⟨p2, p2, p2, p3, p11, p53, p205970371⟩ (by decide +kernel)

theorem p2882535026807 : Nat.Prime 2882535026807 :=
  certified 2882535026807 5 42 [2, 1441267513403]
    ⟨p2, p1441267513403⟩ (by decide +kernel)

theorem p2882752349611 : Nat.Prime 2882752349611 :=
  certified 2882752349611 2 42 [2, 3, 5, 7, 13727392141]
    ⟨p2, p3, p5, p7, p13727392141⟩ (by decide +kernel)

theorem p2882759141107 : Nat.Prime 2882759141107 :=
  certified 2882759141107 5 42 [2, 3, 3, 3, 3, 3, 3, 3, 13, 50697463]
    ⟨p2, p3, p3, p3, p3, p3, p3, p3, p13, p50697463⟩ (by decide +kernel)

theorem p2883159852091 : Nat.Prime 2883159852091 :=
  certified 2883159852091 10 42 [2, 3, 5, 7, 13729332629]
    ⟨p2, p3, p5, p7, p13729332629⟩ (by decide +kernel)

theorem p2883207395947 : Nat.Prime 2883207395947 :=
  certified 2883207395947 2 42 [2, 3, 23, 20892807217]
    ⟨p2, p3, p23, p20892807217⟩ (by decide +kernel)

theorem p2883506251859 : Nat.Prime 2883506251859 :=
  certified 2883506251859 2 42 [2, 401, 3595394329]
    ⟨p2, p401, p3595394329⟩ (by decide +kernel)

theorem p2884185527497 : Nat.Prime 2884185527497 :=
  certified 2884185527497 5 42 [2, 2, 2, 3, 7, 13, 131, 463, 21773]
    ⟨p2, p2, p2, p3, p7, p13, p131, p463, p21773⟩ (by decide +kernel)

theorem p2884606716533 : Nat.Prime 2884606716533 :=
  certified 2884606716533 2 42 [2, 2, 107, 6739735319]
    ⟨p2, p2, p107, p6739735319⟩ (by decide +kernel)

theorem p2884892058481 : Nat.Prime 2884892058481 :=
  certified 2884892058481 31 42 [2, 2, 2, 2, 3, 5, 42463, 283079]
    ⟨p2, p2, p2, p2, p3, p5, p42463, p283079⟩ (by decide +kernel)

theorem p2885034734509 : Nat.Prime 2885034734509 :=
  certified 2885034734509 2 42 [2, 2, 3, 107, 139, 16164833]
    ⟨p2, p2, p3, p107, p139, p16164833⟩ (by decide +kernel)

theorem p2885388041447 : Nat.Prime 2885388041447 :=
  certified 2885388041447 5 42 [2, 107, 13483121689]
    ⟨p2, p107, p13483121689⟩ (by decide +kernel)

theorem p2885510345021 : Nat.Prime 2885510345021 :=
  certified 2885510345021 2 42 [2, 2, 5, 167, 863925253]
    ⟨p2, p2, p5, p167, p863925253⟩ (by decide +kernel)

theorem p2885625856357 : Nat.Prime 2885625856357 :=
  certified 2885625856357 2 42 [2, 2, 3, 199, 251, 4814287]
    ⟨p2, p2, p3, p199, p251, p4814287⟩ (by decide +kernel)

theorem p2885911247201 : Nat.Prime 2885911247201 :=
  certified 2885911247201 3 42 [2, 2, 2, 2, 2, 5, 5, 31, 41, 137, 20717]
    ⟨p2, p2, p2, p2, p2, p5, p5, p31, p41, p137, p20717⟩ (by decide +kernel)

theorem p2886747115829 : Nat.Prime 2886747115829 :=
  certified 2886747115829 2 42 [2, 2, 79, 89, 102643547]
    ⟨p2, p2, p79, p89, p102643547⟩ (by decide +kernel)

theorem p2886978190301 : Nat.Prime 2886978190301 :=
  certified 2886978190301 2 42 [2, 2, 5, 5, 28869781903]
    ⟨p2, p2, p5, p5, p28869781903⟩ (by decide +kernel)

theorem p2887358803727 : Nat.Prime 2887358803727 :=
  certified 2887358803727 5 42 [2, 827, 1745682469]
    ⟨p2, p827, p1745682469⟩ (by decide +kernel)

theorem p2887447163981 : Nat.Prime 2887447163981 :=
  certified 2887447163981 2 42 [2, 2, 5, 37, 3461, 1127407]
    ⟨p2, p2, p5, p37, p3461, p1127407⟩ (by decide +kernel)

theorem p2887549119347 : Nat.Prime 2887549119347 :=
  certified 2887549119347 2 42 [2, 1443774559673]
    ⟨p2, p1443774559673⟩ (by decide +kernel)

theorem p2887929770861 : Nat.Prime 2887929770861 :=
  certified 2887929770861 2 42 [2, 2, 5, 109, 1324738427]
    ⟨p2, p2, p5, p109, p1324738427⟩ (by decide +kernel)

theorem p2889112668097 : Nat.Prime 2889112668097 :=
  certified 2889112668097 5 42 [2, 2, 2, 2, 2, 2, 3, 53117, 283289]
    ⟨p2, p2, p2, p2, p2, p2, p3, p53117, p283289⟩ (by decide +kernel)

theorem p2889119467057 : Nat.Prime 2889119467057 :=
  certified 2889119467057 5 42 [2, 2, 2, 2, 3, 23, 109, 113, 212467]
    ⟨p2, p2, p2, p2, p3, p23, p109, p113, p212467⟩ (by decide +kernel)

theorem p2889296242771 : Nat.Prime 2889296242771 :=
  certified 2889296242771 2 42 [2, 3, 5, 7, 331, 41566627]
    ⟨p2, p3, p5, p7, p331, p41566627⟩ (by decide +kernel)

theorem p2889561412453 : Nat.Prime 2889561412453 :=
  certified 2889561412453 2 42 [2, 2, 3, 11, 13, 173, 9733489]
    ⟨p2, p2, p3, p11, p13, p173, p9733489⟩ (by decide +kernel)

theorem p2889731405857 : Nat.Prime 2889731405857 :=
  certified 2889731405857 5 42 [2, 2, 2, 2, 2, 3, 19, 71, 22313839]
    ⟨p2, p2, p2, p2, p2, p3, p19, p71, p22313839⟩ (by decide +kernel)

theorem p2890071400439 : Nat.Prime 2890071400439 :=
  certified 2890071400439 11 42 [2, 13009, 111079691]
    ⟨p2, p13009, p111079691⟩ (by decide +kernel)

theorem p2890159802039 : Nat.Prime 2890159802039 :=
  certified 2890159802039 11 42 [2, 1445079901019]
    ⟨p2, p1445079901019⟩ (by decide +kernel)

theorem p2890588229927 : Nat.Prime 2890588229927 :=
  certified 2890588229927 5 42 [2, 34729, 41616347]
    ⟨p2, p34729, p41616347⟩ (by decide +kernel)

theorem p2890642635701 : Nat.Prime 2890642635701 :=
  certified 2890642635701 2 42 [2, 2, 5, 5, 17, 163, 10431767]
    ⟨p2, p2, p5, p5, p17, p163, p10431767⟩ (by decide +kernel)

theorem p2890975882343 : Nat.Prime 2890975882343 :=
  certified 2890975882343 5 42 [2, 23269, 62120759]
    ⟨p2, p23269, p62120759⟩ (by decide +kernel)

theorem p2891009888029 : Nat.Prime 2891009888029 :=
  certified 2891009888029 6 42 [2, 2, 3, 3, 80305830223]
    ⟨p2, p2, p3, p3, p80305830223⟩ (by decide +kernel)

theorem p2891111906909 : Nat.Prime 2891111906909 :=
  certified 2891111906909 2 42 [2, 2, 79, 9149088313]
    ⟨p2, p2, p79, p9149088313⟩ (by decide +kernel)

theorem p2891152713767 : Nat.Prime 2891152713767 :=
  certified 2891152713767 5 42 [2, 157, 9207492719]
    ⟨p2, p157, p9207492719⟩ (by decide +kernel)

theorem p2892050563531 : Nat.Prime 2892050563531 :=
  certified 2892050563531 2 42 [2, 3, 5, 2221, 43404631]
    ⟨p2, p3, p5, p2221, p43404631⟩ (by decide +kernel)

theorem p2892098180663 : Nat.Prime 2892098180663 :=
  certified 2892098180663 5 42 [2, 1446049090331]
    ⟨p2, p1446049090331⟩ (by decide +kernel)

theorem p2892241034227 : Nat.Prime 2892241034227 :=
  certified 2892241034227 3 42 [2, 3, 3, 160680057457]
    ⟨p2, p3, p3, p160680057457⟩ (by decide +kernel)

theorem p2892547160957 : Nat.Prime 2892547160957 :=
  certified 2892547160957 2 42 [2, 2, 723136790239]
    ⟨p2, p2, p723136790239⟩ (by decide +kernel)

theorem p2892581175901 : Nat.Prime 2892581175901 :=
  certified 2892581175901 2 42 [2, 2, 3, 5, 5, 13, 741687481]
    ⟨p2, p2, p3, p5, p5, p13, p741687481⟩ (by decide +kernel)

theorem p2893118640827 : Nat.Prime 2893118640827 :=
  certified 2893118640827 2 42 [2, 37, 39096197849]
    ⟨p2, p37, p39096197849⟩ (by decide +kernel)

theorem p2894214135067 : Nat.Prime 2894214135067 :=
  certified 2894214135067 2 42 [2, 3, 17, 6121, 4635623]
    ⟨p2, p3, p17, p6121, p4635623⟩ (by decide +kernel)

theorem p2894751751597 : Nat.Prime 2894751751597 :=
  certified 2894751751597 2 42 [2, 2, 3, 347, 695185339]
    ⟨p2, p2, p3, p347, p695185339⟩ (by decide +kernel)

theorem p2895112458983 : Nat.Prime 2895112458983 :=
  certified 2895112458983 5 42 [2, 1447556229491]
    ⟨p2, p1447556229491⟩ (by decide +kernel)

theorem p2895486800149 : Nat.Prime 2895486800149 :=
  certified 2895486800149 2 42 [2, 2, 3, 3, 37, 239, 9095351]
    ⟨p2, p2, p3, p3, p37, p239, p9095351⟩ (by decide +kernel)

theorem p2895500414687 : Nat.Prime 2895500414687 :=
  certified 2895500414687 5 42 [2, 11, 308423, 426731]
    ⟨p2, p11, p308423, p426731⟩ (by decide +kernel)

theorem p2895847554793 : Nat.Prime 2895847554793 :=
  certified 2895847554793 5 42 [2, 2, 2, 3, 141811, 850853]
    ⟨p2, p2, p2, p3, p141811, p850853⟩ (by decide +kernel)

theorem p2895888394757 : Nat.Prime 2895888394757 :=
  certified 2895888394757 2 42 [2, 2, 7, 271, 381640537]
    ⟨p2, p2, p7, p271, p381640537⟩ (by decide +kernel)

theorem p2896385323109 : Nat.Prime 2896385323109 :=
  certified 2896385323109 2 42 [2, 2, 724096330777]
    ⟨p2, p2, p724096330777⟩ (by decide +kernel)

theorem p2896834636061 : Nat.Prime 2896834636061 :=
  certified 2896834636061 2 42 [2, 2, 5, 144841731803]
    ⟨p2, p2, p5, p144841731803⟩ (by decide +kernel)

theorem p2897215898639 : Nat.Prime 2897215898639 :=
  certified 2897215898639 17 42 [2, 131, 9239, 1196891]
    ⟨p2, p131, p9239, p1196891⟩ (by decide +kernel)

theorem p2897631231023 : Nat.Prime 2897631231023 :=
  certified 2897631231023 5 42 [2, 11, 131710510501]
    ⟨p2, p11, p131710510501⟩ (by decide +kernel)

theorem p2898754820251 : Nat.Prime 2898754820251 :=
  certified 2898754820251 2 42 [2, 3, 5, 5, 5, 3865006427]
    ⟨p2, p3, p5, p5, p5, p3865006427⟩ (by decide +kernel)

theorem p2898768440927 : Nat.Prime 2898768440927 :=
  certified 2898768440927 7 42 [2, 37, 39172546499]
    ⟨p2, p37, p39172546499⟩ (by decide +kernel)

theorem p2898938700907 : Nat.Prime 2898938700907 :=
  certified 2898938700907 2 42 [2, 3, 89, 467, 11624677]
    ⟨p2, p3, p89, p467, p11624677⟩ (by decide +kernel)

theorem p2899054480843 : Nat.Prime 2899054480843 :=
  certified 2899054480843 3 42 [2, 3, 3, 13, 9871, 1255103]
    ⟨p2, p3, p3, p13, p9871, p1255103⟩ (by decide +kernel)

theorem p2899606169267 : Nat.Prime 2899606169267 :=
  certified 2899606169267 2 42 [2, 19, 193, 395364899]
    ⟨p2, p19, p193, p395364899⟩ (by decide +kernel)

theorem p2900082979307 : Nat.Prime 2900082979307 :=
  certified 2900082979307 2 42 [2, 1450041489653]
    ⟨p2, p1450041489653⟩ (by decide +kernel)

theorem p2900512141909 : Nat.Prime 2900512141909 :=
  certified 2900512141909 2 42 [2, 2, 3, 12601, 19181759]
    ⟨p2, p2, p3, p12601, p19181759⟩ (by decide +kernel)

theorem p2900593890589 : Nat.Prime 2900593890589 :=
  certified 2900593890589 6 42 [2, 2, 3, 7703, 31379483]
    ⟨p2, p2, p3, p7703, p31379483⟩ (by decide +kernel)

theorem p2901615848473 : Nat.Prime 2901615848473 :=
  certified 2901615848473 5 42 [2, 2, 2, 3, 11, 10990969123]
    ⟨p2, p2, p2, p3, p11, p10990969123⟩ (by decide +kernel)

theorem p2901799820077 : Nat.Prime 2901799820077 :=
  certified 2901799820077 6 42 [2, 2, 3, 571, 423496763]
    ⟨p2, p2, p3, p571, p423496763⟩ (by decide +kernel)

theorem p2902249552357 : Nat.Prime 2902249552357 :=
  certified 2902249552357 2 42 [2, 2, 3, 3, 7, 11, 1046987573]
    ⟨p2, p2, p3, p3, p7, p11, p1046987573⟩ (by decide +kernel)

theorem p2903128676423 : Nat.Prime 2903128676423 :=
  certified 2903128676423 10 42 [2, 13, 111658795247]
    ⟨p2, p13, p111658795247⟩ (by decide +kernel)

theorem p2903271802181 : Nat.Prime 2903271802181 :=
  certified 2903271802181 2 42 [2, 2, 5, 329999, 439891]
    ⟨p2, p2, p5, p329999, p439891⟩ (by decide +kernel)

theorem p2904164713909 : Nat.Prime 2904164713909 :=
  certified 2904164713909 2 42 [2, 2, 3, 3, 467, 172743559]
    ⟨p2, p2, p3, p3, p467, p172743559⟩ (by decide +kernel)

theorem p2904798696389 : Nat.Prime 2904798696389 :=
  certified 2904798696389 2 42 [2, 2, 726199674097]
    ⟨p2, p2, p726199674097⟩ (by decide +kernel)

theorem p2905146393581 : Nat.Prime 2905146393581 :=
  certified 2905146393581 2 42 [2, 2, 5, 145257319679]
    ⟨p2, p2, p5, p145257319679⟩ (by decide +kernel)

theorem p2905275933107 : Nat.Prime 2905275933107 :=
  certified 2905275933107 2 42 [2, 1452637966553]
    ⟨p2, p1452637966553⟩ (by decide +kernel)

theorem p2905623658537 : Nat.Prime 2905623658537 :=
  certified 2905623658537 5 42 [2, 2, 2, 3, 5021, 24112259]
    ⟨p2, p2, p2, p3, p5021, p24112259⟩ (by decide +kernel)

theorem p2905705479673 : Nat.Prime 2905705479673 :=
  certified 2905705479673 7 42 [2, 2, 2, 3, 3, 307, 131456093]
    ⟨p2, p2, p2, p3, p3, p307, p131456093⟩ (by decide +kernel)

theorem p2906503293383 : Nat.Prime 2906503293383 :=
  certified 2906503293383 5 42 [2, 13, 227, 313, 1573357]
    ⟨p2, p13, p227, p313, p1573357⟩ (by decide +kernel)

theorem p2906605585067 : Nat.Prime 2906605585067 :=
  certified 2906605585067 2 42 [2, 31, 149, 7841, 40127]
    ⟨p2, p31, p149, p7841, p40127⟩ (by decide +kernel)

theorem p2907028405991 : Nat.Prime 2907028405991 :=
  certified 2907028405991 13 42 [2, 5, 290702840599]
    ⟨p2, p5, p290702840599⟩ (by decide +kernel)

theorem p2907055690057 : Nat.Prime 2907055690057 :=
  certified 2907055690057 10 42 [2, 2, 2, 3, 3, 7, 7, 8699, 94723]
    ⟨p2, p2, p2, p3, p3, p7, p7, p8699, p94723⟩ (by decide +kernel)

theorem p2907096610261 : Nat.Prime 2907096610261 :=
  certified 2907096610261 6 42 [2, 2, 3, 5, 48451610171]
    ⟨p2, p2, p3, p5, p48451610171⟩ (by decide +kernel)

theorem p2908344819749 : Nat.Prime 2908344819749 :=
  certified 2908344819749 2 42 [2, 2, 17, 42769776761]
    ⟨p2, p2, p17, p42769776761⟩ (by decide +kernel)

theorem p2908378927607 : Nat.Prime 2908378927607 :=
  certified 2908378927607 5 42 [2, 23, 421, 150179641]
    ⟨p2, p23, p421, p150179641⟩ (by decide +kernel)

theorem p2908549469713 : Nat.Prime 2908549469713 :=
  certified 2908549469713 5 42 [2, 2, 2, 2, 3, 811, 74716129]
    ⟨p2, p2, p2, p2, p3, p811, p74716129⟩ (by decide +kernel)

theorem p2909299914217 : Nat.Prime 2909299914217 :=
  certified 2909299914217 5 42 [2, 2, 2, 3, 3, 40406943253]
    ⟨p2, p2, p2, p3, p3, p40406943253⟩ (by decide +kernel)

theorem p2909572827989 : Nat.Prime 2909572827989 :=
  certified 2909572827989 2 42 [2, 2, 727393206997]
    ⟨p2, p2, p727393206997⟩ (by decide +kernel)

theorem p2909606943037 : Nat.Prime 2909606943037 :=
  certified 2909606943037 5 42 [2, 2, 3, 61, 3974872873]
    ⟨p2, p2, p3, p61, p3974872873⟩ (by decide +kernel)

theorem p2910036809677 : Nat.Prime 2910036809677 :=
  certified 2910036809677 2 42 [2, 2, 3, 242503067473]
    ⟨p2, p2, p3, p242503067473⟩ (by decide +kernel)

theorem p2910105044593 : Nat.Prime 2910105044593 :=
  certified 2910105044593 5 42 [2, 2, 2, 2, 3, 60627188429]
    ⟨p2, p2, p2, p2, p3, p60627188429⟩ (by decide +kernel)

theorem p2910241519153 : Nat.Prime 2910241519153 :=
  certified 2910241519153 7 42 [2, 2, 2, 2, 3, 11, 751, 7339309]
    ⟨p2, p2, p2, p2, p3, p11, p751, p7339309⟩ (by decide +kernel)

theorem p2910650959943 : Nat.Prime 2910650959943 :=
  certified 2910650959943 5 42 [2, 11, 443, 298650827]
    ⟨p2, p11, p443, p298650827⟩ (by decide +kernel)

theorem p2911210575433 : Nat.Prime 2911210575433 :=
  certified 2911210575433 5 42 [2, 2, 2, 3, 103, 1177674181]
    ⟨p2, p2, p2, p3, p103, p1177674181⟩ (by decide +kernel)

theorem p2911517701453 : Nat.Prime 2911517701453 :=
  certified 2911517701453 2 42 [2, 2, 3, 3, 80875491707]
    ⟨p2, p2, p3, p3, p80875491707⟩ (by decide +kernel)

theorem p2911756593749 : Nat.Prime 2911756593749 :=
  certified 2911756593749 2 42 [2, 2, 571, 1274849647]
    ⟨p2, p2, p571, p1274849647⟩ (by decide +kernel)

theorem p2912050095719 : Nat.Prime 2912050095719 :=
  certified 2912050095719 7 42 [2, 17, 29, 1733, 1704211]
    ⟨p2, p17, p29, p1733, p1704211⟩ (by decide +kernel)

theorem p2912452841227 : Nat.Prime 2912452841227 :=
  certified 2912452841227 2 42 [2, 3, 15413, 31493467]
    ⟨p2, p3, p15413, p31493467⟩ (by decide +kernel)

theorem p2912657635747 : Nat.Prime 2912657635747 :=
  certified 2912657635747 2 42 [2, 3, 3, 161814313097]
    ⟨p2, p3, p3, p161814313097⟩ (by decide +kernel)

theorem p2912964841037 : Nat.Prime 2912964841037 :=
  certified 2912964841037 2 42 [2, 2, 29, 25111765871]
    ⟨p2, p2, p29, p25111765871⟩ (by decide +kernel)

theorem p2913169653599 : Nat.Prime 2913169653599 :=
  certified 2913169653599 7 42 [2, 1456584826799]
    ⟨p2, p1456584826799⟩ (by decide +kernel)

theorem p2913381300707 : Nat.Prime 2913381300707 :=
  certified 2913381300707 2 42 [2, 1456690650353]
    ⟨p2, p1456690650353⟩ (by decide +kernel)

theorem p2914398679537 : Nat.Prime 2914398679537 :=
  certified 2914398679537 5 42 [2, 2, 2, 2, 3, 3, 20238879719]
    ⟨p2, p2, p2, p2, p3, p3, p20238879719⟩ (by decide +kernel)

theorem p2914876704557 : Nat.Prime 2914876704557 :=
  certified 2914876704557 2 42 [2, 2, 139, 16651, 314851]
    ⟨p2, p2, p139, p16651, p314851⟩ (by decide +kernel)

theorem p2915341108747 : Nat.Prime 2915341108747 :=
  certified 2915341108747 7 42 [2, 3, 11, 353, 125132677]
    ⟨p2, p3, p11, p353, p125132677⟩ (by decide +kernel)

theorem p2915668946063 : Nat.Prime 2915668946063 :=
  certified 2915668946063 5 42 [2, 73, 19970335247]
    ⟨p2, p73, p19970335247⟩ (by decide +kernel)

theorem p2916003631939 : Nat.Prime 2916003631939 :=
  certified 2916003631939 2 42 [2, 3, 23, 257, 82219693]
    ⟨p2, p3, p23, p257, p82219693⟩ (by decide +kernel)

theorem p2916433971037 : Nat.Prime 2916433971037 :=
  certified 2916433971037 2 42 [2, 2, 3, 3, 81012054751]
    ⟨p2, p2, p3, p3, p81012054751⟩ (by decide +kernel)

theorem p2916693555719 : Nat.Prime 2916693555719 :=
  certified 2916693555719 11 42 [2, 1458346777859]
    ⟨p2, p1458346777859⟩ (by decide +kernel)

theorem p2916755038199 : Nat.Prime 2916755038199 :=
  certified 2916755038199 7 42 [2, 47, 31029308917]
    ⟨p2, p47, p31029308917⟩ (by decide +kernel)

theorem p2917069291247 : Nat.Prime 2917069291247 :=
  certified 2917069291247 5 42 [2, 11, 59, 2247356927]
    ⟨p2, p11, p59, p2247356927⟩ (by decide +kernel)

theorem p2917492876469 : Nat.Prime 2917492876469 :=
  certified 2917492876469 2 42 [2, 2, 729373219117]
    ⟨p2, p2, p729373219117⟩ (by decide +kernel)

theorem p2918012151941 : Nat.Prime 2918012151941 :=
  certified 2918012151941 2 42 [2, 2, 5, 9601, 15196397]
    ⟨p2, p2, p5, p9601, p15196397⟩ (by decide +kernel)

theorem p2918360639039 : Nat.Prime 2918360639039 :=
  certified 2918360639039 17 42 [2, 13, 47, 31019, 76991]
    ⟨p2, p13, p47, p31019, p76991⟩ (by decide +kernel)

theorem p2918463139199 : Nat.Prime 2918463139199 :=
  certified 2918463139199 11 42 [2, 1459231569599]
    ⟨p2, p1459231569599⟩ (by decide +kernel)

theorem p2919016671167 : Nat.Prime 2919016671167 :=
  certified 2919016671167 5 42 [2, 73, 19993264871]
    ⟨p2, p73, p19993264871⟩ (by decide +kernel)

theorem p2919112348679 : Nat.Prime 2919112348679 :=
  certified 2919112348679 7 42 [2, 61, 23927150399]
    ⟨p2, p61, p23927150399⟩ (by decide +kernel)

theorem p2919242199197 : Nat.Prime 2919242199197 :=
  certified 2919242199197 2 42 [2, 2, 151, 269, 17967221]
    ⟨p2, p2, p151, p269, p17967221⟩ (by decide +kernel)

theorem p2920199081869 : Nat.Prime 2920199081869 :=
  certified 2920199081869 2 42 [2, 2, 3, 3, 81116641163]
    ⟨p2, p2, p3, p3, p81116641163⟩ (by decide +kernel)

theorem p2920486177069 : Nat.Prime 2920486177069 :=
  certified 2920486177069 2 42 [2, 2, 3, 243373848089]
    ⟨p2, p2, p3, p243373848089⟩ (by decide +kernel)

theorem p2920513520231 : Nat.Prime 2920513520231 :=
  certified 2920513520231 13 42 [2, 5, 292051352023]
    ⟨p2, p5, p292051352023⟩ (by decide +kernel)

theorem p2920616058359 : Nat.Prime 2920616058359 :=
  certified 2920616058359 17 42 [2, 1460308029179]
    ⟨p2, p1460308029179⟩ (by decide +kernel)

theorem p2920711761911 : Nat.Prime 2920711761911 :=
  certified 2920711761911 11 42 [2, 5, 17, 157, 197, 555487]
    ⟨p2, p5, p17, p157, p197, p555487⟩ (by decide +kernel)

theorem p2921477448269 : Nat.Prime 2921477448269 :=
  certified 2921477448269 2 42 [2, 2, 17, 47, 914104333]
    ⟨p2, p2, p17, p47, p914104333⟩ (by decide +kernel)

theorem p2921778281039 : Nat.Prime 2921778281039 :=
  certified 2921778281039 13 42 [2, 23, 63516919153]
    ⟨p2, p23, p63516919153⟩ (by decide +kernel)

theorem p2922352641119 : Nat.Prime 2922352641119 :=
  certified 2922352641119 7 42 [2, 37, 39491251907]
    ⟨p2, p37, p39491251907⟩ (by decide +kernel)

theorem p2922974928233 : Nat.Prime 2922974928233 :=
  certified 2922974928233 3 42 [2, 2, 2, 53, 127, 127, 427417]
    ⟨p2, p2, p2, p53, p127, p127, p427417⟩ (by decide +kernel)

theorem p2923241642989 : Nat.Prime 2923241642989 :=
  certified 2923241642989 6 42 [2, 2, 3, 17, 79, 191, 949673]
    ⟨p2, p2, p3, p17, p79, p191, p949673⟩ (by decide +kernel)

theorem p2923788788279 : Nat.Prime 2923788788279 :=
  certified 2923788788279 7 42 [2, 39901, 36638039]
    ⟨p2, p39901, p36638039⟩ (by decide +kernel)

theorem p2923932422221 : Nat.Prime 2923932422221 :=
  certified 2923932422221 13 42 [2, 2, 3, 5, 48732207037]
    ⟨p2, p2, p3, p5, p48732207037⟩ (by decide +kernel)

theorem p2923993980959 : Nat.Prime 2923993980959 :=
  certified 2923993980959 7 42 [2, 1461996990479]
    ⟨p2, p1461996990479⟩ (by decide +kernel)

theorem p2924548037149 : Nat.Prime 2924548037149 :=
  certified 2924548037149 2 42 [2, 2, 3, 191, 1275980819]
    ⟨p2, p2, p3, p191, p1275980819⟩ (by decide +kernel)

theorem p2924760097187 : Nat.Prime 2924760097187 :=
  certified 2924760097187 2 42 [2, 47, 31114469119]
    ⟨p2, p47, p31114469119⟩ (by decide +kernel)

theorem p2925150033809 : Nat.Prime 2925150033809 :=
  certified 2925150033809 3 42 [2, 2, 2, 2, 213791, 855143]
    ⟨p2, p2, p2, p2, p213791, p855143⟩ (by decide +kernel)

theorem p2925273177647 : Nat.Prime 2925273177647 :=
  certified 2925273177647 5 42 [2, 1462636588823]
    ⟨p2, p1462636588823⟩ (by decide +kernel)

theorem p2925533155483 : Nat.Prime 2925533155483 :=
  certified 2925533155483 2 42 [2, 3, 3, 7, 23218517107]
    ⟨p2, p3, p3, p7, p23218517107⟩ (by decide +kernel)

theorem p2925868407281 : Nat.Prime 2925868407281 :=
  certified 2925868407281 3 42 [2, 2, 2, 2, 5, 7, 13, 41, 149, 65789]
    ⟨p2, p2, p2, p2, p5, p7, p13, p41, p149, p65789⟩ (by decide +kernel)

theorem p2926497911357 : Nat.Prime 2926497911357 :=
  certified 2926497911357 2 42 [2, 2, 61, 89, 134762291]
    ⟨p2, p2, p61, p89, p134762291⟩ (by decide +kernel)

theorem p2926949553877 : Nat.Prime 2926949553877 :=
  certified 2926949553877 2 42 [2, 2, 3, 243912462823]
    ⟨p2, p2, p3, p243912462823⟩ (by decide +kernel)

theorem p2927079578453 : Nat.Prime 2927079578453 :=
  certified 2927079578453 2 42 [2, 2, 323131, 2264623]
    ⟨p2, p2, p323131, p2264623⟩ (by decide +kernel)

theorem p2927832410219 : Nat.Prime 2927832410219 :=
  certified 2927832410219 2 42 [2, 1463916205109]
    ⟨p2, p1463916205109⟩ (by decide +kernel)

theorem p2927839254629 : Nat.Prime 2927839254629 :=
  certified 2927839254629 2 42 [2, 2, 773, 1051, 900959]
    ⟨p2, p2, p773, p1051, p900959⟩ (by decide +kernel)

theorem p2928516886619 : Nat.Prime 2928516886619 :=
  certified 2928516886619 2 42 [2, 1464258443309]
    ⟨p2, p1464258443309⟩ (by decide +kernel)

theorem p2928886537013 : Nat.Prime 2928886537013 :=
  certified 2928886537013 2 42 [2, 2, 732221634253]
    ⟨p2, p2, p732221634253⟩ (by decide +kernel)

theorem p2929132983817 : Nat.Prime 2929132983817 :=
  certified 2929132983817 10 42 [2, 2, 2, 3, 3, 3, 13, 23, 53, 855733]
    ⟨p2, p2, p2, p3, p3, p3, p13, p23, p53, p855733⟩ (by decide +kernel)

theorem p2930132568149 : Nat.Prime 2930132568149 :=
  certified 2930132568149 2 42 [2, 2, 573341, 1277657]
    ⟨p2, p2, p573341, p1277657⟩ (by decide +kernel)

theorem p2930255816221 : Nat.Prime 2930255816221 :=
  certified 2930255816221 2 42 [2, 2, 3, 3, 5, 16279198979]
    ⟨p2, p2, p3, p3, p5, p16279198979⟩ (by decide +kernel)

theorem p2930324288707 : Nat.Prime 2930324288707 :=
  certified 2930324288707 2 42 [2, 3, 3, 102071, 1594927]
    ⟨p2, p3, p3, p102071, p1594927⟩ (by decide +kernel)

theorem p2930810464511 : Nat.Prime 2930810464511 :=
  certified 2930810464511 13 42 [2, 5, 293081046451]
    ⟨p2, p5, p293081046451⟩ (by decide +kernel)

theorem p2931529533221 : Nat.Prime 2931529533221 :=
  certified 2931529533221 2 42 [2, 2, 5, 146576476661]
    ⟨p2, p2, p5, p146576476661⟩ (by decide +kernel)

theorem p2931693903959 : Nat.Prime 2931693903959 :=
  certified 2931693903959 7 42 [2, 23, 63732476173]
    ⟨p2, p23, p63732476173⟩ (by decide +kernel)

theorem p2932337733641 : Nat.Prime 2932337733641 :=
  certified 2932337733641 3 42 [2, 2, 2, 5, 7, 17, 79, 1439, 5419]
    ⟨p2, p2, p2, p5, p7, p17, p79, p1439, p5419⟩ (by decide +kernel)

theorem p2932824077377 : Nat.Prime 2932824077377 :=
  certified 2932824077377 5 42 [2, 2, 2, 2, 2, 2, 3, 17839, 856277]
    ⟨p2, p2, p2, p2, p2, p2, p3, p17839, p856277⟩ (by decide +kernel)

theorem p2932830927547 : Nat.Prime 2932830927547 :=
  certified 2932830927547 2 42 [2, 3, 13, 521, 72169667]
    ⟨p2, p3, p13, p521, p72169667⟩ (by decide +kernel)

theorem p2933502285841 : Nat.Prime 2933502285841 :=
  certified 2933502285841 11 42 [2, 2, 2, 2, 3, 5, 7, 41, 2039, 20887]
    ⟨p2, p2, p2, p2, p3, p5, p7, p41, p2039, p20887⟩ (by decide +kernel)

theorem p2933550243109 : Nat.Prime 2933550243109 :=
  certified 2933550243109 2 42 [2, 2, 3, 3, 3, 3, 9054167417]
    ⟨p2, p2, p3, p3, p3, p3, p9054167417⟩ (by decide +kernel)

theorem p2933584496837 : Nat.Prime 2933584496837 :=
  certified 2933584496837 3 42 [2, 2, 7, 7, 19, 15773, 49943]
    ⟨p2, p2, p7, p7, p19, p15773, p49943⟩ (by decide +kernel)

theorem p2933995577693 : Nat.Prime 2933995577693 :=
  certified 2933995577693 2 42 [2, 2, 733498894423]
    ⟨p2, p2, p733498894423⟩ (by decide +kernel)

theorem p2934084648709 : Nat.Prime 2934084648709 :=
  certified 2934084648709 2 42 [2, 2, 3, 3, 3, 3, 2039, 4441303]
    ⟨p2, p2, p3, p3, p3, p3, p2039, p4441303⟩ (by decide +kernel)

theorem p2934324461353 : Nat.Prime 2934324461353 :=
  certified 2934324461353 10 42 [2, 2, 2, 3, 17, 89, 80808671]
    ⟨p2, p2, p2, p3, p17, p89, p80808671⟩ (by decide +kernel)

theorem p2934989138737 : Nat.Prime 2934989138737 :=
  certified 2934989138737 7 42 [2, 2, 2, 2, 3, 3, 95177, 214147]
    ⟨p2, p2, p2, p2, p3, p3, p95177, p214147⟩ (by decide +kernel)

theorem p2935461995707 : Nat.Prime 2935461995707 :=
  certified 2935461995707 3 42 [2, 3, 19, 23, 1119550723]
    ⟨p2, p3, p19, p23, p1119550723⟩ (by decide +kernel)

theorem p2936277592247 : Nat.Prime 2936277592247 :=
  certified 2936277592247 5 42 [2, 71, 4729, 4372597]
    ⟨p2, p71, p4729, p4372597⟩ (by decide +kernel)

theorem p2936421528613 : Nat.Prime 2936421528613 :=
  certified 2936421528613 5 42 [2, 2, 3, 11, 13, 23, 74400059]
    ⟨p2, p2, p3, p11, p13, p23, p74400059⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
