import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD01S010
import SquareAdjacentStripPrimesD01S011
import SquareAdjacentStripPrimesD01S014
import SquareAdjacentStripPrimesD01S015
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S006
import SquareAdjacentStripPrimesD02S007
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S009
import SquareAdjacentStripPrimesD02S010
import SquareAdjacentStripPrimesD02S011
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S013
import SquareAdjacentStripPrimesD02S014
import SquareAdjacentStripPrimesD02S015
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S017
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S020
import SquareAdjacentStripPrimesD02S021
import SquareAdjacentStripPrimesD02S023
import SquareAdjacentStripPrimesD02S025
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S028
import SquareAdjacentStripPrimesD02S029
import SquareAdjacentStripPrimesD02S030
import SquareAdjacentStripPrimesD02S031
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S033
import SquareAdjacentStripPrimesD02S034
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S036
import SquareAdjacentStripPrimesD02S038
import SquareAdjacentStripPrimesD02S039
import SquareAdjacentStripPrimesD02S040
import SquareAdjacentStripPrimesD02S041
import SquareAdjacentStripPrimesD02S042
import SquareAdjacentStripPrimesD02S043
import SquareAdjacentStripPrimesD02S044
import SquareAdjacentStripPrimesD02S045
import SquareAdjacentStripPrimesD02S046
import SquareAdjacentStripPrimesD02S047
import SquareAdjacentStripPrimesD02S048
import SquareAdjacentStripPrimesD02S049
import SquareAdjacentStripPrimesD02S050
import SquareAdjacentStripPrimesD02S051
import SquareAdjacentStripPrimesD02S053
import SquareAdjacentStripPrimesD02S055
import SquareAdjacentStripPrimesD02S056
import SquareAdjacentStripPrimesD02S057
import SquareAdjacentStripPrimesD02S058
import SquareAdjacentStripPrimesD02S060
import SquareAdjacentStripPrimesD02S061
import SquareAdjacentStripPrimesD02S062
import SquareAdjacentStripPrimesD02S063
import SquareAdjacentStripPrimesD02S064
import SquareAdjacentStripPrimesD02S065
import SquareAdjacentStripPrimesD02S066
import SquareAdjacentStripPrimesD02S067
import SquareAdjacentStripPrimesD02S068
import SquareAdjacentStripPrimesD02S069
import SquareAdjacentStripPrimesD02S070
import SquareAdjacentStripPrimesD02S072
import SquareAdjacentStripPrimesD02S073
import SquareAdjacentStripPrimesD02S074
import SquareAdjacentStripPrimesD02S075
import SquareAdjacentStripPrimesD02S076
import SquareAdjacentStripPrimesD02S077
import SquareAdjacentStripPrimesD02S078
import SquareAdjacentStripPrimesD02S079
import SquareAdjacentStripPrimesD02S080
import SquareAdjacentStripPrimesD02S081
import SquareAdjacentStripPrimesD02S082
import SquareAdjacentStripPrimesD02S083
import SquareAdjacentStripPrimesD02S084
import SquareAdjacentStripPrimesD02S085
import SquareAdjacentStripPrimesD02S086
import SquareAdjacentStripPrimesD02S087
import SquareAdjacentStripPrimesD02S089
import SquareAdjacentStripPrimesD02S090
import SquareAdjacentStripPrimesD02S091
import SquareAdjacentStripPrimesD02S092
import SquareAdjacentStripPrimesD02S093
import SquareAdjacentStripPrimesD02S094
import SquareAdjacentStripPrimesD02S097
import SquareAdjacentStripPrimesD02S098
import SquareAdjacentStripPrimesD02S099
import SquareAdjacentStripPrimesD02S102
import SquareAdjacentStripPrimesD02S103
import SquareAdjacentStripPrimesD02S105
import SquareAdjacentStripPrimesD02S107
import SquareAdjacentStripPrimesD02S110

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p670592296601 : Nat.Prime 670592296601 :=
  certified 670592296601 3 40 [2, 2, 2, 5, 5, 19, 331, 431, 1237]
    ⟨p2, p2, p2, p5, p5, p19, p331, p431, p1237⟩ (by decide +kernel)

theorem p670693843679 : Nat.Prime 670693843679 :=
  certified 670693843679 13 40 [2, 263, 277, 4603189]
    ⟨p2, p263, p277, p4603189⟩ (by decide +kernel)

theorem p670710222781 : Nat.Prime 670710222781 :=
  certified 670710222781 10 40 [2, 2, 3, 5, 13, 67, 79, 162457]
    ⟨p2, p2, p3, p5, p13, p67, p79, p162457⟩ (by decide +kernel)

theorem p670768056473 : Nat.Prime 670768056473 :=
  certified 670768056473 3 40 [2, 2, 2, 47, 32009, 55733]
    ⟨p2, p2, p2, p47, p32009, p55733⟩ (by decide +kernel)

theorem p670788845849 : Nat.Prime 670788845849 :=
  certified 670788845849 3 40 [2, 2, 2, 11, 59, 631, 204749]
    ⟨p2, p2, p2, p11, p59, p631, p204749⟩ (by decide +kernel)

theorem p670804394129 : Nat.Prime 670804394129 :=
  certified 670804394129 3 40 [2, 2, 2, 2, 11, 11, 233, 1487081]
    ⟨p2, p2, p2, p2, p11, p11, p233, p1487081⟩ (by decide +kernel)

theorem p670808502619 : Nat.Prime 670808502619 :=
  certified 670808502619 2 40 [2, 3, 2357, 3517, 13487]
    ⟨p2, p3, p2357, p3517, p13487⟩ (by decide +kernel)

theorem p670849136231 : Nat.Prime 670849136231 :=
  certified 670849136231 21 40 [2, 5, 7, 13, 103, 1741, 4111]
    ⟨p2, p5, p7, p13, p103, p1741, p4111⟩ (by decide +kernel)

theorem p670880579267 : Nat.Prime 670880579267 :=
  certified 670880579267 2 40 [2, 47, 16829, 424091]
    ⟨p2, p47, p16829, p424091⟩ (by decide +kernel)

theorem p670896960793 : Nat.Prime 670896960793 :=
  certified 670896960793 5 40 [2, 2, 2, 3, 27954040033]
    ⟨p2, p2, p2, p3, p27954040033⟩ (by decide +kernel)

theorem p670932537659 : Nat.Prime 670932537659 :=
  certified 670932537659 2 40 [2, 2161, 3391, 45779]
    ⟨p2, p2161, p3391, p45779⟩ (by decide +kernel)

theorem p670946438399 : Nat.Prime 670946438399 :=
  certified 670946438399 19 40 [2, 19, 41, 191, 2254691]
    ⟨p2, p19, p41, p191, p2254691⟩ (by decide +kernel)

theorem p670953388811 : Nat.Prime 670953388811 :=
  certified 670953388811 10 40 [2, 5, 23, 23, 126834289]
    ⟨p2, p5, p23, p23, p126834289⟩ (by decide +kernel)

theorem p671018190553 : Nat.Prime 671018190553 :=
  certified 671018190553 5 40 [2, 2, 2, 3, 3, 3, 3, 14173, 73063]
    ⟨p2, p2, p2, p3, p3, p3, p3, p14173, p73063⟩ (by decide +kernel)

theorem p671067340967 : Nat.Prime 671067340967 :=
  certified 671067340967 5 40 [2, 11, 25703, 1186751]
    ⟨p2, p11, p25703, p1186751⟩ (by decide +kernel)

theorem p671136154421 : Nat.Prime 671136154421 :=
  certified 671136154421 2 40 [2, 2, 5, 101, 332245621]
    ⟨p2, p2, p5, p101, p332245621⟩ (by decide +kernel)

theorem p671152539097 : Nat.Prime 671152539097 :=
  certified 671152539097 7 40 [2, 2, 2, 3, 3, 3, 3, 13, 109, 389, 1879]
    ⟨p2, p2, p2, p3, p3, p3, p3, p13, p109, p389, p1879⟩ (by decide +kernel)

theorem p671191863149 : Nat.Prime 671191863149 :=
  certified 671191863149 2 40 [2, 2, 1097, 1973, 77527]
    ⟨p2, p2, p1097, p1973, p77527⟩ (by decide +kernel)

theorem p671270514713 : Nat.Prime 671270514713 :=
  certified 671270514713 3 40 [2, 2, 2, 7, 29, 1009, 409657]
    ⟨p2, p2, p2, p7, p29, p1009, p409657⟩ (by decide +kernel)

theorem p671398333297 : Nat.Prime 671398333297 :=
  certified 671398333297 5 40 [2, 2, 2, 2, 3, 19, 21563, 34141]
    ⟨p2, p2, p2, p2, p3, p19, p21563, p34141⟩ (by decide +kernel)

theorem p671431109257 : Nat.Prime 671431109257 :=
  certified 671431109257 11 40 [2, 2, 2, 3, 3, 127, 1613, 45523]
    ⟨p2, p2, p2, p3, p3, p127, p1613, p45523⟩ (by decide +kernel)

theorem p671476996873 : Nat.Prime 671476996873 :=
  certified 671476996873 5 40 [2, 2, 2, 3, 3, 11, 3203, 264697]
    ⟨p2, p2, p2, p3, p3, p11, p3203, p264697⟩ (by decide +kernel)

theorem p671535997651 : Nat.Prime 671535997651 :=
  certified 671535997651 2 40 [2, 3, 3, 5, 5, 7, 47, 4535873]
    ⟨p2, p3, p3, p5, p5, p7, p47, p4535873⟩ (by decide +kernel)

theorem p671558943157 : Nat.Prime 671558943157 :=
  certified 671558943157 2 40 [2, 2, 3, 55963245263]
    ⟨p2, p2, p3, p55963245263⟩ (by decide +kernel)

theorem p671568777041 : Nat.Prime 671568777041 :=
  certified 671568777041 6 40 [2, 2, 2, 2, 5, 7, 23, 509, 102437]
    ⟨p2, p2, p2, p2, p5, p7, p23, p509, p102437⟩ (by decide +kernel)

theorem p671585166337 : Nat.Prime 671585166337 :=
  certified 671585166337 5 40 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 29, 1076921]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p7, p29, p1076921⟩ (by decide +kernel)

theorem p671595001073 : Nat.Prime 671595001073 :=
  certified 671595001073 3 40 [2, 2, 2, 2, 89, 1151, 409753]
    ⟨p2, p2, p2, p2, p89, p1151, p409753⟩ (by decide +kernel)

theorem p671617947307 : Nat.Prime 671617947307 :=
  certified 671617947307 2 40 [2, 3, 274177, 408263]
    ⟨p2, p3, p274177, p408263⟩ (by decide +kernel)

theorem p671732685571 : Nat.Prime 671732685571 :=
  certified 671732685571 3 40 [2, 3, 5, 269, 3209, 25939]
    ⟨p2, p3, p5, p269, p3209, p25939⟩ (by decide +kernel)

theorem p671857250483 : Nat.Prime 671857250483 :=
  certified 671857250483 2 40 [2, 11, 79, 1951, 198139]
    ⟨p2, p11, p79, p1951, p198139⟩ (by decide +kernel)

theorem p671968749161 : Nat.Prime 671968749161 :=
  certified 671968749161 3 40 [2, 2, 2, 5, 17, 2411, 409867]
    ⟨p2, p2, p2, p5, p17, p2411, p409867⟩ (by decide +kernel)

theorem p671972027953 : Nat.Prime 671972027953 :=
  certified 671972027953 5 40 [2, 2, 2, 2, 3, 43, 2383, 136621]
    ⟨p2, p2, p2, p2, p3, p43, p2383, p136621⟩ (by decide +kernel)

theorem p672008097109 : Nat.Prime 672008097109 :=
  certified 672008097109 2 40 [2, 2, 3, 1777, 3181, 9907]
    ⟨p2, p2, p3, p1777, p3181, p9907⟩ (by decide +kernel)

theorem p672021213349 : Nat.Prime 672021213349 :=
  certified 672021213349 2 40 [2, 2, 3, 56001767779]
    ⟨p2, p2, p3, p56001767779⟩ (by decide +kernel)

theorem p672027771521 : Nat.Prime 672027771521 :=
  certified 672027771521 3 40 [2, 2, 2, 2, 2, 2, 2, 5, 7, 7, 7, 239, 12809]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7, p7, p7, p239, p12809⟩ (by decide +kernel)

theorem p672031139771 : Nat.Prime 672031139771 :=
  certified 672031139771 2 40 [2, 5, 16879, 3981463]
    ⟨p2, p5, p16879, p3981463⟩ (by decide +kernel)

theorem p672116309903 : Nat.Prime 672116309903 :=
  certified 672116309903 5 40 [2, 109, 3083102339]
    ⟨p2, p109, p3083102339⟩ (by decide +kernel)

theorem p672158941589 : Nat.Prime 672158941589 :=
  certified 672158941589 2 40 [2, 2, 168039735397]
    ⟨p2, p2, p168039735397⟩ (by decide +kernel)

theorem p672234370177 : Nat.Prime 672234370177 :=
  certified 672234370177 5 40 [2, 2, 2, 2, 2, 2, 2, 3, 23, 557, 136649]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p23, p557, p136649⟩ (by decide +kernel)

theorem p672381960101 : Nat.Prime 672381960101 :=
  certified 672381960101 3 40 [2, 2, 5, 5, 163, 2819, 14633]
    ⟨p2, p2, p5, p5, p163, p2819, p14633⟩ (by decide +kernel)

theorem p672509884481 : Nat.Prime 672509884481 :=
  certified 672509884481 6 40 [2, 2, 2, 2, 2, 2, 5, 7, 7, 523, 82007]
    ⟨p2, p2, p2, p2, p2, p2, p5, p7, p7, p523, p82007⟩ (by decide +kernel)

theorem p672591893509 : Nat.Prime 672591893509 :=
  certified 672591893509 2 40 [2, 2, 3, 3, 37, 509, 509, 1949]
    ⟨p2, p2, p3, p3, p37, p509, p509, p1949⟩ (by decide +kernel)

theorem p672611576587 : Nat.Prime 672611576587 :=
  certified 672611576587 3 40 [2, 3, 17, 19, 1049, 330853]
    ⟨p2, p3, p17, p19, p1049, p330853⟩ (by decide +kernel)

theorem p672667346557 : Nat.Prime 672667346557 :=
  certified 672667346557 5 40 [2, 2, 3, 3, 3, 23, 7669, 35311]
    ⟨p2, p2, p3, p3, p3, p23, p7669, p35311⟩ (by decide +kernel)

theorem p672690310801 : Nat.Prime 672690310801 :=
  certified 672690310801 14 40 [2, 2, 2, 2, 3, 5, 5, 19, 113, 191, 1367]
    ⟨p2, p2, p2, p2, p3, p5, p5, p19, p113, p191, p1367⟩ (by decide +kernel)

theorem p672706714517 : Nat.Prime 672706714517 :=
  certified 672706714517 2 40 [2, 2, 887, 189601667]
    ⟨p2, p2, p887, p189601667⟩ (by decide +kernel)

theorem p672749365357 : Nat.Prime 672749365357 :=
  certified 672749365357 2 40 [2, 2, 3, 3, 53, 233, 251, 6029]
    ⟨p2, p2, p3, p3, p53, p233, p251, p6029⟩ (by decide +kernel)

theorem p672778892909 : Nat.Prime 672778892909 :=
  certified 672778892909 2 40 [2, 2, 44017, 3821131]
    ⟨p2, p2, p44017, p3821131⟩ (by decide +kernel)

theorem p672795298069 : Nat.Prime 672795298069 :=
  certified 672795298069 6 40 [2, 2, 3, 17, 17, 107, 907, 1999]
    ⟨p2, p2, p3, p17, p17, p107, p907, p1999⟩ (by decide +kernel)

theorem p672798579041 : Nat.Prime 672798579041 :=
  certified 672798579041 15 40 [2, 2, 2, 2, 2, 5, 7, 41, 1429, 10253]
    ⟨p2, p2, p2, p2, p2, p5, p7, p41, p1429, p10253⟩ (by decide +kernel)

theorem p672857637817 : Nat.Prime 672857637817 :=
  certified 672857637817 5 40 [2, 2, 2, 3, 7, 13, 17, 4021, 4507]
    ⟨p2, p2, p2, p3, p7, p13, p17, p4021, p4507⟩ (by decide +kernel)

theorem p672926543021 : Nat.Prime 672926543021 :=
  certified 672926543021 2 40 [2, 2, 5, 2411, 13955341]
    ⟨p2, p2, p5, p2411, p13955341⟩ (by decide +kernel)

theorem p672942949517 : Nat.Prime 672942949517 :=
  certified 672942949517 2 40 [2, 2, 751, 8669, 25841]
    ⟨p2, p2, p751, p8669, p25841⟩ (by decide +kernel)

theorem p672946230811 : Nat.Prime 672946230811 :=
  certified 672946230811 2 40 [2, 3, 5, 7, 139, 503, 45833]
    ⟨p2, p3, p5, p7, p139, p503, p45833⟩ (by decide +kernel)

theorem p673071747679 : Nat.Prime 673071747679 :=
  certified 673071747679 3 40 [2, 3, 3, 11, 8287, 410203]
    ⟨p2, p3, p3, p11, p8287, p410203⟩ (by decide +kernel)

theorem p673074208913 : Nat.Prime 673074208913 :=
  certified 673074208913 3 40 [2, 2, 2, 2, 7, 58601, 102551]
    ⟨p2, p2, p2, p2, p7, p58601, p102551⟩ (by decide +kernel)

theorem p673103743801 : Nat.Prime 673103743801 :=
  certified 673103743801 7 40 [2, 2, 2, 3, 5, 5, 14519, 77267]
    ⟨p2, p2, p2, p3, p5, p5, p14519, p77267⟩ (by decide +kernel)

theorem p673318619819 : Nat.Prime 673318619819 :=
  certified 673318619819 6 40 [2, 13, 29, 31, 503, 57269]
    ⟨p2, p13, p29, p31, p503, p57269⟩ (by decide +kernel)

theorem p673454933441 : Nat.Prime 673454933441 :=
  certified 673454933441 3 40 [2, 2, 2, 2, 2, 2, 5, 23, 223, 410323]
    ⟨p2, p2, p2, p2, p2, p2, p5, p23, p223, p410323⟩ (by decide +kernel)

theorem p673477910977 : Nat.Prime 673477910977 :=
  certified 673477910977 10 40 [2, 2, 2, 2, 2, 2, 3, 13, 3491, 77291]
    ⟨p2, p2, p2, p2, p2, p2, p3, p13, p3491, p77291⟩ (by decide +kernel)

theorem p673485297577 : Nat.Prime 673485297577 :=
  certified 673485297577 15 40 [2, 2, 2, 3, 7, 13, 13, 607, 39079]
    ⟨p2, p2, p2, p3, p7, p13, p13, p607, p39079⟩ (by decide +kernel)

theorem p673514021039 : Nat.Prime 673514021039 :=
  certified 673514021039 13 40 [2, 23, 47, 59, 1103, 4787]
    ⟨p2, p23, p47, p59, p1103, p4787⟩ (by decide +kernel)

theorem p673533717457 : Nat.Prime 673533717457 :=
  certified 673533717457 7 40 [2, 2, 2, 2, 3, 19, 23, 313, 102587]
    ⟨p2, p2, p2, p2, p3, p19, p23, p313, p102587⟩ (by decide +kernel)

theorem p673566545513 : Nat.Prime 673566545513 :=
  certified 673566545513 3 40 [2, 2, 2, 7, 47, 8731, 29311]
    ⟨p2, p2, p2, p7, p47, p8731, p29311⟩ (by decide +kernel)

theorem p673586242727 : Nat.Prime 673586242727 :=
  certified 673586242727 5 40 [2, 853, 394833671]
    ⟨p2, p853, p394833671⟩ (by decide +kernel)

theorem p673635487001 : Nat.Prime 673635487001 :=
  certified 673635487001 3 40 [2, 2, 2, 5, 5, 5, 7, 7, 31, 67, 6619]
    ⟨p2, p2, p2, p5, p5, p5, p7, p7, p31, p67, p6619⟩ (by decide +kernel)

theorem p673645336079 : Nat.Prime 673645336079 :=
  certified 673645336079 7 40 [2, 11, 13, 4019, 586067]
    ⟨p2, p11, p13, p4019, p586067⟩ (by decide +kernel)

theorem p673832482117 : Nat.Prime 673832482117 :=
  certified 673832482117 6 40 [2, 2, 3, 6959, 8069077]
    ⟨p2, p2, p3, p6959, p8069077⟩ (by decide +kernel)

theorem p673888302629 : Nat.Prime 673888302629 :=
  certified 673888302629 2 40 [2, 2, 109, 26921, 57413]
    ⟨p2, p2, p109, p26921, p57413⟩ (by decide +kernel)

theorem p673891586113 : Nat.Prime 673891586113 :=
  certified 673891586113 5 40 [2, 2, 2, 2, 2, 2, 3, 17, 503, 410461]
    ⟨p2, p2, p2, p2, p2, p2, p3, p17, p503, p410461⟩ (by decide +kernel)

theorem p673945403123 : Nat.Prime 673945403123 :=
  certified 673945403123 2 40 [2, 83, 179, 22681073]
    ⟨p2, p83, p179, p22681073⟩ (by decide +kernel)

theorem p673968626993 : Nat.Prime 673968626993 :=
  certified 673968626993 3 40 [2, 2, 2, 2, 75539, 557633]
    ⟨p2, p2, p2, p2, p75539, p557633⟩ (by decide +kernel)

theorem p673970395837 : Nat.Prime 673970395837 :=
  certified 673970395837 5 40 [2, 2, 3, 56164199653]
    ⟨p2, p2, p3, p56164199653⟩ (by decide +kernel)

theorem p674045925829 : Nat.Prime 674045925829 :=
  certified 674045925829 2 40 [2, 2, 3, 11, 5106408529]
    ⟨p2, p2, p3, p11, p5106408529⟩ (by decide +kernel)

theorem p674085334651 : Nat.Prime 674085334651 :=
  certified 674085334651 2 40 [2, 3, 5, 5, 7, 13, 883, 55927]
    ⟨p2, p3, p5, p5, p7, p13, p883, p55927⟩ (by decide +kernel)

theorem p674128028801 : Nat.Prime 674128028801 :=
  certified 674128028801 3 40 [2, 2, 2, 2, 2, 2, 2, 5, 5, 12829, 16421]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p5, p12829, p16421⟩ (by decide +kernel)

theorem p674203567789 : Nat.Prime 674203567789 :=
  certified 674203567789 2 40 [2, 2, 3, 3, 18727876883]
    ⟨p2, p2, p3, p3, p18727876883⟩ (by decide +kernel)

theorem p674206851529 : Nat.Prime 674206851529 :=
  certified 674206851529 11 40 [2, 2, 2, 3, 3, 7, 2411, 554837]
    ⟨p2, p2, p2, p3, p3, p7, p2411, p554837⟩ (by decide +kernel)

theorem p674472907237 : Nat.Prime 674472907237 :=
  certified 674472907237 2 40 [2, 2, 3, 31, 47, 271, 283, 503]
    ⟨p2, p2, p3, p31, p47, p271, p283, p503⟩ (by decide +kernel)

theorem p674518906657 : Nat.Prime 674518906657 :=
  certified 674518906657 5 40 [2, 2, 2, 2, 2, 3, 3, 3, 7, 67, 227, 7333]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p7, p67, p227, p7333⟩ (by decide +kernel)

theorem p674660176109 : Nat.Prime 674660176109 :=
  certified 674660176109 2 40 [2, 2, 168665044027]
    ⟨p2, p2, p168665044027⟩ (by decide +kernel)

theorem p674670032681 : Nat.Prime 674670032681 :=
  certified 674670032681 11 40 [2, 2, 2, 5, 7, 43, 5867, 9551]
    ⟨p2, p2, p2, p5, p7, p43, p5867, p9551⟩ (by decide +kernel)

theorem p674778459557 : Nat.Prime 674778459557 :=
  certified 674778459557 2 40 [2, 2, 191, 3061, 288539]
    ⟨p2, p2, p191, p3061, p288539⟩ (by decide +kernel)

theorem p674794888657 : Nat.Prime 674794888657 :=
  certified 674794888657 10 40 [2, 2, 2, 2, 3, 7, 29, 4721, 14669]
    ⟨p2, p2, p2, p2, p3, p7, p29, p4721, p14669⟩ (by decide +kernel)

theorem p674798174513 : Nat.Prime 674798174513 :=
  certified 674798174513 3 40 [2, 2, 2, 2, 7, 11, 14669, 37339]
    ⟨p2, p2, p2, p2, p7, p11, p14669, p37339⟩ (by decide +kernel)

theorem p674808032011 : Nat.Prime 674808032011 :=
  certified 674808032011 10 40 [2, 3, 5, 7, 7, 459053083]
    ⟨p2, p3, p5, p7, p7, p459053083⟩ (by decide +kernel)

theorem p674827747421 : Nat.Prime 674827747421 :=
  certified 674827747421 3 40 [2, 2, 5, 227, 2767, 53719]
    ⟨p2, p2, p5, p227, p2767, p53719⟩ (by decide +kernel)

theorem p674893467139 : Nat.Prime 674893467139 :=
  certified 674893467139 2 40 [2, 3, 11, 17, 29, 733, 28297]
    ⟨p2, p3, p11, p17, p29, p733, p28297⟩ (by decide +kernel)

theorem p674946045581 : Nat.Prime 674946045581 :=
  certified 674946045581 3 40 [2, 2, 5, 1381, 2053, 11903]
    ⟨p2, p2, p5, p1381, p2053, p11903⟩ (by decide +kernel)

theorem p675031489597 : Nat.Prime 675031489597 :=
  certified 675031489597 2 40 [2, 2, 3, 3, 157, 2903, 41141]
    ⟨p2, p2, p3, p3, p157, p2903, p41141⟩ (by decide +kernel)

theorem p675110365789 : Nat.Prime 675110365789 :=
  certified 675110365789 6 40 [2, 2, 3, 29129, 1931381]
    ⟨p2, p2, p3, p29129, p1931381⟩ (by decide +kernel)

theorem p675130085561 : Nat.Prime 675130085561 :=
  certified 675130085561 6 40 [2, 2, 2, 5, 7, 5869, 410833]
    ⟨p2, p2, p2, p5, p7, p5869, p410833⟩ (by decide +kernel)

theorem p675153092321 : Nat.Prime 675153092321 :=
  certified 675153092321 3 40 [2, 2, 2, 2, 2, 5, 7, 19, 3089, 10271]
    ⟨p2, p2, p2, p2, p2, p5, p7, p19, p3089, p10271⟩ (by decide +kernel)

theorem p675277993001 : Nat.Prime 675277993001 :=
  certified 675277993001 3 40 [2, 2, 2, 5, 5, 5, 13, 19, 173, 15803]
    ⟨p2, p2, p2, p5, p5, p5, p13, p19, p173, p15803⟩ (by decide +kernel)

theorem p675287854079 : Nat.Prime 675287854079 :=
  certified 675287854079 11 40 [2, 383, 673, 1309921]
    ⟨p2, p383, p673, p1309921⟩ (by decide +kernel)

theorem p675307576417 : Nat.Prime 675307576417 :=
  certified 675307576417 10 40 [2, 2, 2, 2, 2, 3, 11, 12451, 51361]
    ⟨p2, p2, p2, p2, p2, p3, p11, p12451, p51361⟩ (by decide +kernel)

theorem p675356883547 : Nat.Prime 675356883547 :=
  certified 675356883547 2 40 [2, 3, 19, 33247, 178187]
    ⟨p2, p3, p19, p33247, p178187⟩ (by decide +kernel)

theorem p675386468737 : Nat.Prime 675386468737 :=
  certified 675386468737 5 40 [2, 2, 2, 2, 2, 2, 2, 3, 7, 17, 1151, 12841]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7, p17, p1151, p12841⟩ (by decide +kernel)

theorem p675439066193 : Nat.Prime 675439066193 :=
  certified 675439066193 5 40 [2, 2, 2, 2, 11, 17, 6043, 37357]
    ⟨p2, p2, p2, p2, p11, p17, p6043, p37357⟩ (by decide +kernel)

theorem p675448928437 : Nat.Prime 675448928437 :=
  certified 675448928437 5 40 [2, 2, 3, 17, 17, 17, 503, 22777]
    ⟨p2, p2, p3, p17, p17, p17, p503, p22777⟩ (by decide +kernel)

theorem p675455503277 : Nat.Prime 675455503277 :=
  certified 675455503277 2 40 [2, 2, 211, 3331, 240259]
    ⟨p2, p2, p211, p3331, p240259⟩ (by decide +kernel)

theorem p675514678607 : Nat.Prime 675514678607 :=
  certified 675514678607 5 40 [2, 191, 743, 2380031]
    ⟨p2, p191, p743, p2380031⟩ (by decide +kernel)

theorem p675583719697 : Nat.Prime 675583719697 :=
  certified 675583719697 5 40 [2, 2, 2, 2, 3, 3, 3, 31, 127, 491, 809]
    ⟨p2, p2, p2, p2, p3, p3, p3, p31, p127, p491, p809⟩ (by decide +kernel)

theorem p675705364247 : Nat.Prime 675705364247 :=
  certified 675705364247 5 40 [2, 11, 29, 431, 2457307]
    ⟨p2, p11, p29, p431, p2457307⟩ (by decide +kernel)

theorem p675744829349 : Nat.Prime 675744829349 :=
  certified 675744829349 2 40 [2, 2, 17, 89, 173, 541, 1193]
    ⟨p2, p2, p17, p89, p173, p541, p1193⟩ (by decide +kernel)

theorem p675764558377 : Nat.Prime 675764558377 :=
  certified 675764558377 5 40 [2, 2, 2, 3, 19, 151, 1361, 7211]
    ⟨p2, p2, p2, p3, p19, p151, p1361, p7211⟩ (by decide +kernel)

theorem p675813882239 : Nat.Prime 675813882239 :=
  certified 675813882239 11 40 [2, 11, 167, 349, 527063]
    ⟨p2, p11, p167, p349, p527063⟩ (by decide +kernel)

theorem p675899381149 : Nat.Prime 675899381149 :=
  certified 675899381149 10 40 [2, 2, 3, 29, 1942239601]
    ⟨p2, p2, p3, p29, p1942239601⟩ (by decide +kernel)

theorem p675961864549 : Nat.Prime 675961864549 :=
  certified 675961864549 2 40 [2, 2, 3, 29, 1942419151]
    ⟨p2, p2, p3, p29, p1942419151⟩ (by decide +kernel)

theorem p676007905799 : Nat.Prime 676007905799 :=
  certified 676007905799 7 40 [2, 269, 1256520271]
    ⟨p2, p269, p1256520271⟩ (by decide +kernel)

theorem p676047372779 : Nat.Prime 676047372779 :=
  certified 676047372779 2 40 [2, 103, 367, 541, 16529]
    ⟨p2, p103, p367, p541, p16529⟩ (by decide +kernel)

theorem p676060528439 : Nat.Prime 676060528439 :=
  certified 676060528439 7 40 [2, 37, 37, 246917651]
    ⟨p2, p37, p37, p246917651⟩ (by decide +kernel)

theorem p676067106101 : Nat.Prime 676067106101 :=
  certified 676067106101 2 40 [2, 2, 5, 5, 17, 499, 796967]
    ⟨p2, p2, p5, p5, p17, p499, p796967⟩ (by decide +kernel)

theorem p676224984073 : Nat.Prime 676224984073 :=
  certified 676224984073 5 40 [2, 2, 2, 3, 11, 11, 23, 59, 101, 1699]
    ⟨p2, p2, p2, p3, p11, p11, p23, p59, p101, p1699⟩ (by decide +kernel)

theorem p676248009641 : Nat.Prime 676248009641 :=
  certified 676248009641 3 40 [2, 2, 2, 5, 7, 151, 389, 41117]
    ⟨p2, p2, p2, p5, p7, p151, p389, p41117⟩ (by decide +kernel)

theorem p676254588241 : Nat.Prime 676254588241 :=
  certified 676254588241 26 40 [2, 2, 2, 2, 3, 5, 7, 11, 89, 411167]
    ⟨p2, p2, p2, p2, p3, p5, p7, p11, p89, p411167⟩ (by decide +kernel)

theorem p676323667153 : Nat.Prime 676323667153 :=
  certified 676323667153 5 40 [2, 2, 2, 2, 3, 3, 7, 61, 107, 102797]
    ⟨p2, p2, p2, p2, p3, p3, p7, p61, p107, p102797⟩ (by decide +kernel)

theorem p676396039481 : Nat.Prime 676396039481 :=
  certified 676396039481 3 40 [2, 2, 2, 5, 7, 31, 37, 379, 5557]
    ⟨p2, p2, p2, p5, p7, p31, p37, p379, p5557⟩ (by decide +kernel)

theorem p676570406443 : Nat.Prime 676570406443 :=
  certified 676570406443 3 40 [2, 3, 7, 16108819201]
    ⟨p2, p3, p7, p16108819201⟩ (by decide +kernel)

theorem p676593437797 : Nat.Prime 676593437797 :=
  certified 676593437797 2 40 [2, 2, 3, 3, 17, 17, 1039, 62591]
    ⟨p2, p2, p3, p3, p17, p17, p1039, p62591⟩ (by decide +kernel)

theorem p676639498537 : Nat.Prime 676639498537 :=
  certified 676639498537 5 40 [2, 2, 2, 3, 3, 3, 3, 23, 2539, 17881]
    ⟨p2, p2, p2, p3, p3, p3, p3, p23, p2539, p17881⟩ (by decide +kernel)

theorem p676669114757 : Nat.Prime 676669114757 :=
  certified 676669114757 2 40 [2, 2, 229, 738721741]
    ⟨p2, p2, p229, p738721741⟩ (by decide +kernel)

theorem p676688857319 : Nat.Prime 676688857319 :=
  certified 676688857319 13 40 [2, 23, 937, 15699709]
    ⟨p2, p23, p937, p15699709⟩ (by decide +kernel)

theorem p676780992887 : Nat.Prime 676780992887 :=
  certified 676780992887 5 40 [2, 97, 409, 983, 8677]
    ⟨p2, p97, p409, p983, p8677⟩ (by decide +kernel)

theorem p676787573797 : Nat.Prime 676787573797 :=
  certified 676787573797 2 40 [2, 2, 3, 56398964483]
    ⟨p2, p2, p3, p56398964483⟩ (by decide +kernel)

theorem p676906034533 : Nat.Prime 676906034533 :=
  certified 676906034533 2 40 [2, 2, 3, 7, 7, 13, 191, 463633]
    ⟨p2, p2, p3, p7, p7, p13, p191, p463633⟩ (by decide +kernel)

theorem p676935663109 : Nat.Prime 676935663109 :=
  certified 676935663109 6 40 [2, 2, 3, 56411305259]
    ⟨p2, p2, p3, p56411305259⟩ (by decide +kernel)

theorem p676938954073 : Nat.Prime 676938954073 :=
  certified 676938954073 15 40 [2, 2, 2, 3, 269, 104854237]
    ⟨p2, p2, p2, p3, p269, p104854237⟩ (by decide +kernel)

theorem p676967751169 : Nat.Prime 676967751169 :=
  certified 676967751169 11 40 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1607, 274259]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p1607, p274259⟩ (by decide +kernel)

theorem p677152889437 : Nat.Prime 677152889437 :=
  certified 677152889437 2 40 [2, 2, 3, 17, 53, 62629753]
    ⟨p2, p2, p3, p17, p53, p62629753⟩ (by decide +kernel)

theorem p677245056581 : Nat.Prime 677245056581 :=
  certified 677245056581 2 40 [2, 2, 5, 10667, 3174487]
    ⟨p2, p2, p5, p10667, p3174487⟩ (by decide +kernel)

theorem p677383319087 : Nat.Prime 677383319087 :=
  certified 677383319087 5 40 [2, 6529, 51874967]
    ⟨p2, p6529, p51874967⟩ (by decide +kernel)

theorem p677521595627 : Nat.Prime 677521595627 :=
  certified 677521595627 2 40 [2, 277, 1222963169]
    ⟨p2, p277, p1222963169⟩ (by decide +kernel)

theorem p677607202507 : Nat.Prime 677607202507 :=
  certified 677607202507 2 40 [2, 3, 13, 13, 19, 35171141]
    ⟨p2, p3, p13, p13, p19, p35171141⟩ (by decide +kernel)

theorem p677659886399 : Nat.Prime 677659886399 :=
  certified 677659886399 11 40 [2, 11, 88657, 347437]
    ⟨p2, p11, p88657, p347437⟩ (by decide +kernel)

theorem p677689521781 : Nat.Prime 677689521781 :=
  certified 677689521781 2 40 [2, 2, 3, 5, 347, 2593, 12553]
    ⟨p2, p2, p3, p5, p347, p2593, p12553⟩ (by decide +kernel)

theorem p677700611513 : Nat.Prime 677700611513 :=
  certified 677700611513 3 40 [2, 2, 2, 36241, 2337479]
    ⟨p2, p2, p2, p36241, p2337479⟩ (by decide +kernel)

theorem p677709279337 : Nat.Prime 677709279337 :=
  certified 677709279337 7 40 [2, 2, 2, 3, 31, 2213, 411613]
    ⟨p2, p2, p2, p3, p31, p2213, p411613⟩ (by decide +kernel)

theorem p677758674119 : Nat.Prime 677758674119 :=
  certified 677758674119 7 40 [2, 13907, 24367537]
    ⟨p2, p13907, p24367537⟩ (by decide +kernel)

theorem p677850059167 : Nat.Prime 677850059167 :=
  certified 677850059167 3 40 [2, 3, 7, 117617, 137219]
    ⟨p2, p3, p7, p117617, p137219⟩ (by decide +kernel)

theorem p677943096949 : Nat.Prime 677943096949 :=
  certified 677943096949 2 40 [2, 2, 3, 3, 13, 37, 4721, 8293]
    ⟨p2, p2, p3, p3, p13, p37, p4721, p8293⟩ (by decide +kernel)

theorem p677985913181 : Nat.Prime 677985913181 :=
  certified 677985913181 3 40 [2, 2, 5, 43, 211, 3736283]
    ⟨p2, p2, p5, p43, p211, p3736283⟩ (by decide +kernel)

theorem p678022143229 : Nat.Prime 678022143229 :=
  certified 678022143229 2 40 [2, 2, 3, 3, 17, 1107879319]
    ⟨p2, p2, p3, p3, p17, p1107879319⟩ (by decide +kernel)

theorem p678124251281 : Nat.Prime 678124251281 :=
  certified 678124251281 3 40 [2, 2, 2, 2, 5, 7, 17, 173, 411743]
    ⟨p2, p2, p2, p2, p5, p7, p17, p173, p411743⟩ (by decide +kernel)

theorem p678134133109 : Nat.Prime 678134133109 :=
  certified 678134133109 2 40 [2, 2, 3, 3, 3, 17, 11779, 31357]
    ⟨p2, p2, p3, p3, p3, p17, p11779, p31357⟩ (by decide +kernel)

theorem p678150602999 : Nat.Prime 678150602999 :=
  certified 678150602999 11 40 [2, 11, 11, 23, 47, 769, 3371]
    ⟨p2, p11, p11, p23, p47, p769, p3371⟩ (by decide +kernel)

theorem p678272486321 : Nat.Prime 678272486321 :=
  certified 678272486321 6 40 [2, 2, 2, 2, 5, 11, 13, 7487, 7919]
    ⟨p2, p2, p2, p2, p5, p11, p13, p7487, p7919⟩ (by decide +kernel)

theorem p678302135257 : Nat.Prime 678302135257 :=
  certified 678302135257 10 40 [2, 2, 2, 3, 73, 5641, 68633]
    ⟨p2, p2, p2, p3, p73, p5641, p68633⟩ (by decide +kernel)

theorem p678318607123 : Nat.Prime 678318607123 :=
  certified 678318607123 2 40 [2, 3, 13, 73, 119128663]
    ⟨p2, p3, p13, p73, p119128663⟩ (by decide +kernel)

theorem p678351551201 : Nat.Prime 678351551201 :=
  certified 678351551201 3 40 [2, 2, 2, 2, 2, 5, 5, 29, 71, 411821]
    ⟨p2, p2, p2, p2, p2, p5, p5, p29, p71, p411821⟩ (by decide +kernel)

theorem p678387791437 : Nat.Prime 678387791437 :=
  certified 678387791437 6 40 [2, 2, 3, 165983, 340591]
    ⟨p2, p2, p3, p165983, p340591⟩ (by decide +kernel)

theorem p678509695417 : Nat.Prime 678509695417 :=
  certified 678509695417 10 40 [2, 2, 2, 3, 7, 1367, 2954461]
    ⟨p2, p2, p2, p3, p7, p1367, p2954461⟩ (by decide +kernel)

theorem p678549235057 : Nat.Prime 678549235057 :=
  certified 678549235057 10 40 [2, 2, 2, 2, 3, 7, 11, 1783, 102967]
    ⟨p2, p2, p2, p2, p3, p7, p11, p1783, p102967⟩ (by decide +kernel)

theorem p678559116973 : Nat.Prime 678559116973 :=
  certified 678559116973 2 40 [2, 2, 3, 11, 571, 9002801]
    ⟨p2, p2, p3, p11, p571, p9002801⟩ (by decide +kernel)

theorem p678608545721 : Nat.Prime 678608545721 :=
  certified 678608545721 6 40 [2, 2, 2, 5, 7, 29, 2029, 41189]
    ⟨p2, p2, p2, p5, p7, p29, p2029, p41189⟩ (by decide +kernel)

theorem p678628316501 : Nat.Prime 678628316501 :=
  certified 678628316501 2 40 [2, 2, 5, 5, 5, 383, 3543751]
    ⟨p2, p2, p5, p5, p5, p383, p3543751⟩ (by decide +kernel)

theorem p678677744699 : Nat.Prime 678677744699 :=
  certified 678677744699 2 40 [2, 53, 59, 108518987]
    ⟨p2, p53, p59, p108518987⟩ (by decide +kernel)

theorem p678697516517 : Nat.Prime 678697516517 :=
  certified 678697516517 2 40 [2, 2, 79, 181, 199, 59629]
    ⟨p2, p2, p79, p181, p199, p59629⟩ (by decide +kernel)

theorem p678713992841 : Nat.Prime 678713992841 :=
  certified 678713992841 3 40 [2, 2, 2, 5, 13, 17, 2423, 31687]
    ⟨p2, p2, p2, p5, p13, p17, p2423, p31687⟩ (by decide +kernel)

theorem p678944688341 : Nat.Prime 678944688341 :=
  certified 678944688341 2 40 [2, 2, 5, 2411, 14080147]
    ⟨p2, p2, p5, p2411, p14080147⟩ (by decide +kernel)

theorem p678964463063 : Nat.Prime 678964463063 :=
  certified 678964463063 5 40 [2, 43, 283, 27897299]
    ⟨p2, p43, p283, p27897299⟩ (by decide +kernel)

theorem p679040273341 : Nat.Prime 679040273341 :=
  certified 679040273341 7 40 [2, 2, 3, 3, 5, 11, 13, 37, 263, 2711]
    ⟨p2, p2, p3, p3, p5, p11, p13, p37, p263, p2711⟩ (by decide +kernel)

theorem p679089716749 : Nat.Prime 679089716749 :=
  certified 679089716749 2 40 [2, 2, 3, 3, 127, 347, 428047]
    ⟨p2, p2, p3, p3, p127, p347, p428047⟩ (by decide +kernel)

theorem p679102901833 : Nat.Prime 679102901833 :=
  certified 679102901833 5 40 [2, 2, 2, 3, 2741, 10323223]
    ⟨p2, p2, p2, p3, p2741, p10323223⟩ (by decide +kernel)

theorem p679109494121 : Nat.Prime 679109494121 :=
  certified 679109494121 3 40 [2, 2, 2, 5, 41203, 412051]
    ⟨p2, p2, p2, p5, p41203, p412051⟩ (by decide +kernel)

theorem p679139161777 : Nat.Prime 679139161777 :=
  certified 679139161777 5 40 [2, 2, 2, 2, 3, 3, 3, 3, 31, 3323, 5087]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p31, p3323, p5087⟩ (by decide +kernel)

theorem p679178719127 : Nat.Prime 679178719127 :=
  certified 679178719127 5 40 [2, 37, 59, 10513, 14797]
    ⟨p2, p37, p59, p10513, p14797⟩ (by decide +kernel)

theorem p679201794599 : Nat.Prime 679201794599 :=
  certified 679201794599 11 40 [2, 16871, 20129269]
    ⟨p2, p16871, p20129269⟩ (by decide +kernel)

theorem p679218277601 : Nat.Prime 679218277601 :=
  certified 679218277601 3 40 [2, 2, 2, 2, 2, 5, 5, 19, 53, 311, 2711]
    ⟨p2, p2, p2, p2, p2, p5, p5, p19, p53, p311, p2711⟩ (by decide +kernel)

theorem p679287507677 : Nat.Prime 679287507677 :=
  certified 679287507677 2 40 [2, 2, 601, 282565519]
    ⟨p2, p2, p601, p282565519⟩ (by decide +kernel)

theorem p679291864931 : Nat.Prime 679291864931 :=
  certified 679291864931 2 40 [2, 5, 7, 23, 1009, 418157]
    ⟨p2, p5, p7, p23, p1009, p418157⟩ (by decide +kernel)

theorem p679350147517 : Nat.Prime 679350147517 :=
  certified 679350147517 2 40 [2, 2, 3, 3, 257, 647, 113489]
    ⟨p2, p2, p3, p3, p257, p647, p113489⟩ (by decide +kernel)

theorem p679419384341 : Nat.Prime 679419384341 :=
  certified 679419384341 2 40 [2, 2, 5, 20899, 1625483]
    ⟨p2, p2, p5, p20899, p1625483⟩ (by decide +kernel)

theorem p679534786753 : Nat.Prime 679534786753 :=
  certified 679534786753 5 40 [2, 2, 2, 2, 2, 2, 3, 31, 277, 641, 643]
    ⟨p2, p2, p2, p2, p2, p2, p3, p31, p277, p641, p643⟩ (by decide +kernel)

theorem p679623818353 : Nat.Prime 679623818353 :=
  certified 679623818353 11 40 [2, 2, 2, 2, 3, 6779, 2088631]
    ⟨p2, p2, p2, p2, p3, p6779, p2088631⟩ (by decide +kernel)

theorem p679633711181 : Nat.Prime 679633711181 :=
  certified 679633711181 2 40 [2, 2, 5, 41, 12391, 66889]
    ⟨p2, p2, p5, p41, p12391, p66889⟩ (by decide +kernel)

theorem p679637008723 : Nat.Prime 679637008723 :=
  certified 679637008723 2 40 [2, 3, 7, 16181833541]
    ⟨p2, p3, p7, p16181833541⟩ (by decide +kernel)

theorem p679656794543 : Nat.Prime 679656794543 :=
  certified 679656794543 5 40 [2, 11, 11, 2808499151]
    ⟨p2, p11, p11, p2808499151⟩ (by decide +kernel)

theorem p679696366949 : Nat.Prime 679696366949 :=
  certified 679696366949 2 40 [2, 2, 43201, 3933337]
    ⟨p2, p2, p43201, p3933337⟩ (by decide +kernel)

theorem p679706260241 : Nat.Prime 679706260241 :=
  certified 679706260241 3 40 [2, 2, 2, 2, 5, 7, 20611, 58889]
    ⟨p2, p2, p2, p2, p5, p7, p20611, p58889⟩ (by decide +kernel)

theorem p679732642679 : Nat.Prime 679732642679 :=
  certified 679732642679 19 40 [2, 251, 1667, 812267]
    ⟨p2, p251, p1667, p812267⟩ (by decide +kernel)

theorem p679733467139 : Nat.Prime 679733467139 :=
  certified 679733467139 2 40 [2, 11, 23, 241, 311, 17923]
    ⟨p2, p11, p23, p241, p311, p17923⟩ (by decide +kernel)

theorem p679762322543 : Nat.Prime 679762322543 :=
  certified 679762322543 5 40 [2, 339881161271]
    ⟨p2, p339881161271⟩ (by decide +kernel)

theorem p679795302931 : Nat.Prime 679795302931 :=
  certified 679795302931 10 40 [2, 3, 5, 36017, 629143]
    ⟨p2, p3, p5, p36017, p629143⟩ (by decide +kernel)

theorem p679864562519 : Nat.Prime 679864562519 :=
  certified 679864562519 7 40 [2, 431, 788705989]
    ⟨p2, p431, p788705989⟩ (by decide +kernel)

theorem p680049271621 : Nat.Prime 680049271621 :=
  certified 680049271621 2 40 [2, 2, 3, 3, 3, 3, 5, 43, 1979, 4933]
    ⟨p2, p2, p3, p3, p3, p3, p5, p43, p1979, p4933⟩ (by decide +kernel)

theorem p680078959517 : Nat.Prime 680078959517 :=
  certified 680078959517 2 40 [2, 2, 11, 29, 1931, 276011]
    ⟨p2, p2, p11, p29, p1931, p276011⟩ (by decide +kernel)

theorem p680082258239 : Nat.Prime 680082258239 :=
  certified 680082258239 13 40 [2, 37, 577, 15927731]
    ⟨p2, p37, p577, p15927731⟩ (by decide +kernel)

theorem p680128440557 : Nat.Prime 680128440557 :=
  certified 680128440557 2 40 [2, 2, 101, 859, 1959821]
    ⟨p2, p2, p101, p859, p1959821⟩ (by decide +kernel)

theorem p680131739323 : Nat.Prime 680131739323 :=
  certified 680131739323 3 40 [2, 3, 3, 7, 7, 4813, 160217]
    ⟨p2, p3, p3, p7, p7, p4813, p160217⟩ (by decide +kernel)

theorem p680217511007 : Nat.Prime 680217511007 :=
  certified 680217511007 10 40 [2, 11, 30918977773]
    ⟨p2, p11, p30918977773⟩ (by decide +kernel)

theorem p680250501521 : Nat.Prime 680250501521 :=
  certified 680250501521 7 40 [2, 2, 2, 2, 5, 67, 131, 787, 1231]
    ⟨p2, p2, p2, p2, p5, p67, p131, p787, p1231⟩ (by decide +kernel)

theorem p680329682029 : Nat.Prime 680329682029 :=
  certified 680329682029 2 40 [2, 2, 3, 3, 191, 8363, 11831]
    ⟨p2, p2, p3, p3, p191, p8363, p11831⟩ (by decide +kernel)

theorem p680349477887 : Nat.Prime 680349477887 :=
  certified 680349477887 5 40 [2, 13, 23, 1137708157]
    ⟨p2, p13, p23, p1137708157⟩ (by decide +kernel)

theorem p680365974641 : Nat.Prime 680365974641 :=
  certified 680365974641 3 40 [2, 2, 2, 2, 5, 11, 17, 1213, 37493]
    ⟨p2, p2, p2, p2, p5, p11, p17, p1213, p37493⟩ (by decide +kernel)

theorem p680395669309 : Nat.Prime 680395669309 :=
  certified 680395669309 2 40 [2, 2, 3, 3, 3, 69991, 90011]
    ⟨p2, p2, p3, p3, p3, p69991, p90011⟩ (by decide +kernel)

theorem p680478157867 : Nat.Prime 680478157867 :=
  certified 680478157867 2 40 [2, 3, 13, 47, 919, 201979]
    ⟨p2, p3, p13, p47, p919, p201979⟩ (by decide +kernel)

theorem p680485582129 : Nat.Prime 680485582129 :=
  certified 680485582129 29 40 [2, 2, 2, 2, 3, 11, 43, 109, 274973]
    ⟨p2, p2, p2, p2, p3, p11, p43, p109, p274973⟩ (by decide +kernel)

theorem p680494656073 : Nat.Prime 680494656073 :=
  certified 680494656073 10 40 [2, 2, 2, 3, 7, 11, 17, 29, 431, 1733]
    ⟨p2, p2, p2, p3, p7, p11, p17, p29, p431, p1733⟩ (by decide +kernel)

theorem p680537552731 : Nat.Prime 680537552731 :=
  certified 680537552731 7 40 [2, 3, 5, 7, 7393, 438341]
    ⟨p2, p3, p5, p7, p7393, p438341⟩ (by decide +kernel)

theorem p680636550047 : Nat.Prime 680636550047 :=
  certified 680636550047 5 40 [2, 83, 13633, 300757]
    ⟨p2, p83, p13633, p300757⟩ (by decide +kernel)

theorem p680672850817 : Nat.Prime 680672850817 :=
  certified 680672850817 13 40 [2, 2, 2, 2, 2, 2, 2, 3, 7, 31, 1901, 4297]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7, p31, p1901, p4297⟩ (by decide +kernel)

theorem p680702552207 : Nat.Prime 680702552207 :=
  certified 680702552207 5 40 [2, 647, 526045249]
    ⟨p2, p647, p526045249⟩ (by decide +kernel)

theorem p680705852179 : Nat.Prime 680705852179 :=
  certified 680705852179 2 40 [2, 3, 11, 311, 5381, 6163]
    ⟨p2, p3, p11, p311, p5381, p6163⟩ (by decide +kernel)

theorem p680735554319 : Nat.Prime 680735554319 :=
  certified 680735554319 7 40 [2, 67, 229, 2731, 8123]
    ⟨p2, p67, p229, p2731, p8123⟩ (by decide +kernel)

theorem p680745455267 : Nat.Prime 680745455267 :=
  certified 680745455267 2 40 [2, 37, 1223, 2467, 3049]
    ⟨p2, p37, p1223, p2467, p3049⟩ (by decide +kernel)

theorem p680890675919 : Nat.Prime 680890675919 :=
  certified 680890675919 11 40 [2, 239, 7523, 189347]
    ⟨p2, p239, p7523, p189347⟩ (by decide +kernel)

theorem p680953389421 : Nat.Prime 680953389421 :=
  certified 680953389421 11 40 [2, 2, 3, 5, 37, 1699, 180539]
    ⟨p2, p2, p3, p5, p37, p1699, p180539⟩ (by decide +kernel)

theorem p681002902439 : Nat.Prime 681002902439 :=
  certified 681002902439 13 40 [2, 2857, 119181467]
    ⟨p2, p2857, p119181467⟩ (by decide +kernel)

theorem p681022708019 : Nat.Prime 681022708019 :=
  certified 681022708019 2 40 [2, 19, 6133, 2922167]
    ⟨p2, p19, p6133, p2922167⟩ (by decide +kernel)

theorem p681082126057 : Nat.Prime 681082126057 :=
  certified 681082126057 5 40 [2, 2, 2, 3, 3, 3, 53, 151, 393997]
    ⟨p2, p2, p2, p3, p3, p3, p53, p151, p393997⟩ (by decide +kernel)

theorem p681092030063 : Nat.Prime 681092030063 :=
  certified 681092030063 5 40 [2, 131, 2599587901]
    ⟨p2, p131, p2599587901⟩ (by decide +kernel)

theorem p681267001277 : Nat.Prime 681267001277 :=
  certified 681267001277 2 40 [2, 2, 170316750319]
    ⟨p2, p2, p170316750319⟩ (by decide +kernel)

theorem p681319824217 : Nat.Prime 681319824217 :=
  certified 681319824217 5 40 [2, 2, 2, 3, 151, 911, 206369]
    ⟨p2, p2, p2, p3, p151, p911, p206369⟩ (by decide +kernel)

theorem p681349542553 : Nat.Prime 681349542553 :=
  certified 681349542553 10 40 [2, 2, 2, 3, 3, 7, 17, 61, 199, 6551]
    ⟨p2, p2, p2, p3, p3, p7, p17, p61, p199, p6551⟩ (by decide +kernel)

theorem p681356146241 : Nat.Prime 681356146241 :=
  certified 681356146241 3 40 [2, 2, 2, 2, 2, 2, 5, 7, 11, 67, 71, 5813]
    ⟨p2, p2, p2, p2, p2, p2, p5, p7, p11, p67, p71, p5813⟩ (by decide +kernel)

theorem p681415579387 : Nat.Prime 681415579387 :=
  certified 681415579387 2 40 [2, 3, 3, 1151, 4049, 8123]
    ⟨p2, p3, p3, p1151, p4049, p8123⟩ (by decide +kernel)

theorem p681504734081 : Nat.Prime 681504734081 :=
  certified 681504734081 7 40 [2, 2, 2, 2, 2, 2, 2, 5, 31, 2663, 12899]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p31, p2663, p12899⟩ (by decide +kernel)

theorem p681510512827 : Nat.Prime 681510512827 :=
  certified 681510512827 2 40 [2, 3, 3, 11, 13, 23, 251, 45863]
    ⟨p2, p3, p3, p11, p13, p23, p251, p45863⟩ (by decide +kernel)

theorem p681692968081 : Nat.Prime 681692968081 :=
  certified 681692968081 7 40 [2, 2, 2, 2, 3, 3, 5, 11467, 82567]
    ⟨p2, p2, p2, p2, p3, p3, p5, p11467, p82567⟩ (by decide +kernel)

theorem p681782141323 : Nat.Prime 681782141323 :=
  certified 681782141323 2 40 [2, 3, 3, 89, 181, 2351281]
    ⟨p2, p3, p3, p89, p181, p2351281⟩ (by decide +kernel)

theorem p681834987287 : Nat.Prime 681834987287 :=
  certified 681834987287 5 40 [2, 234743, 1452301]
    ⟨p2, p234743, p1452301⟩ (by decide +kernel)

theorem p681930775441 : Nat.Prime 681930775441 :=
  certified 681930775441 7 40 [2, 2, 2, 2, 3, 3, 5, 61, 193, 80449]
    ⟨p2, p2, p2, p2, p3, p3, p5, p61, p193, p80449⟩ (by decide +kernel)

theorem p681980323979 : Nat.Prime 681980323979 :=
  certified 681980323979 2 40 [2, 19, 59, 113, 2691893]
    ⟨p2, p19, p59, p113, p2691893⟩ (by decide +kernel)

theorem p681993537061 : Nat.Prime 681993537061 :=
  certified 681993537061 2 40 [2, 2, 3, 5, 11, 73, 14155117]
    ⟨p2, p2, p3, p5, p11, p73, p14155117⟩ (by decide +kernel)

theorem p682080464363 : Nat.Prime 682080464363 :=
  certified 682080464363 2 40 [2, 11, 131, 236669141]
    ⟨p2, p11, p131, p236669141⟩ (by decide +kernel)

theorem p682092640277 : Nat.Prime 682092640277 :=
  certified 682092640277 2 40 [2, 2, 31, 5500747099]
    ⟨p2, p2, p31, p5500747099⟩ (by decide +kernel)

theorem p682188446629 : Nat.Prime 682188446629 :=
  certified 682188446629 2 40 [2, 2, 3, 3, 3, 3, 13, 43, 307, 12269]
    ⟨p2, p2, p3, p3, p3, p3, p13, p43, p307, p12269⟩ (by decide +kernel)

theorem p682211573501 : Nat.Prime 682211573501 :=
  certified 682211573501 2 40 [2, 2, 5, 5, 5, 173, 1091, 7229]
    ⟨p2, p2, p5, p5, p5, p173, p1091, p7229⟩ (by decide +kernel)

theorem p682228092829 : Nat.Prime 682228092829 :=
  certified 682228092829 2 40 [2, 2, 3, 17, 503, 991, 6709]
    ⟨p2, p2, p3, p17, p503, p991, p6709⟩ (by decide +kernel)

theorem p682247916193 : Nat.Prime 682247916193 :=
  certified 682247916193 5 40 [2, 2, 2, 2, 2, 3, 3001, 2368127]
    ⟨p2, p2, p2, p2, p2, p3, p3001, p2368127⟩ (by decide +kernel)

theorem p682337125367 : Nat.Prime 682337125367 :=
  certified 682337125367 5 40 [2, 13, 47, 558377353]
    ⟨p2, p13, p47, p558377353⟩ (by decide +kernel)

theorem p682419731557 : Nat.Prime 682419731557 :=
  certified 682419731557 2 40 [2, 2, 3, 101399, 560837]
    ⟨p2, p2, p3, p101399, p560837⟩ (by decide +kernel)

theorem p682525474793 : Nat.Prime 682525474793 :=
  certified 682525474793 5 40 [2, 2, 2, 7, 241, 857, 59011]
    ⟨p2, p2, p2, p7, p241, p857, p59011⟩ (by decide +kernel)

theorem p682558521187 : Nat.Prime 682558521187 :=
  certified 682558521187 7 40 [2, 3, 19, 19, 6619, 47609]
    ⟨p2, p3, p19, p19, p6619, p47609⟩ (by decide +kernel)

theorem p682723765439 : Nat.Prime 682723765439 :=
  certified 682723765439 7 40 [2, 11, 13, 2387146033]
    ⟨p2, p11, p13, p2387146033⟩ (by decide +kernel)

theorem p682793173747 : Nat.Prime 682793173747 :=
  certified 682793173747 2 40 [2, 3, 3, 17, 2231350241]
    ⟨p2, p3, p3, p17, p2231350241⟩ (by decide +kernel)

theorem p682826226827 : Nat.Prime 682826226827 :=
  certified 682826226827 2 40 [2, 125803, 2713871]
    ⟨p2, p125803, p2713871⟩ (by decide +kernel)

theorem p682836142913 : Nat.Prime 682836142913 :=
  certified 682836142913 5 40 [2, 2, 2, 2, 2, 2, 7, 7, 11, 17, 31, 37561]
    ⟨p2, p2, p2, p2, p2, p2, p7, p7, p11, p17, p31, p37561⟩ (by decide +kernel)

theorem p682875807673 : Nat.Prime 682875807673 :=
  certified 682875807673 5 40 [2, 2, 2, 3, 1153, 24677501]
    ⟨p2, p2, p2, p3, p1153, p24677501⟩ (by decide +kernel)

theorem p682902251617 : Nat.Prime 682902251617 :=
  certified 682902251617 7 40 [2, 2, 2, 2, 2, 3, 13, 29, 43, 137, 3203]
    ⟨p2, p2, p2, p2, p2, p3, p13, p29, p43, p137, p3203⟩ (by decide +kernel)

theorem p682955140741 : Nat.Prime 682955140741 :=
  certified 682955140741 2 40 [2, 2, 3, 5, 59, 137, 587, 2399]
    ⟨p2, p2, p3, p5, p59, p137, p587, p2399⟩ (by decide +kernel)

theorem p683024561201 : Nat.Prime 683024561201 :=
  certified 683024561201 3 40 [2, 2, 2, 2, 5, 5, 16529, 103307]
    ⟨p2, p2, p2, p2, p5, p5, p16529, p103307⟩ (by decide +kernel)

theorem p683090678869 : Nat.Prime 683090678869 :=
  certified 683090678869 10 40 [2, 2, 3, 13, 3301, 1326503]
    ⟨p2, p2, p3, p13, p3301, p1326503⟩ (by decide +kernel)

theorem p683100596821 : Nat.Prime 683100596821 :=
  certified 683100596821 2 40 [2, 2, 3, 5, 1049, 10853203]
    ⟨p2, p2, p3, p5, p1049, p10853203⟩ (by decide +kernel)

theorem p683139058319 : Nat.Prime 683139058319 :=
  certified 683139058319 7 40 [2, 3779, 9241, 9781]
    ⟨p2, p3779, p9241, p9781⟩ (by decide +kernel)

theorem p683183248873 : Nat.Prime 683183248873 :=
  certified 683183248873 5 40 [2, 2, 2, 3, 68881, 413263]
    ⟨p2, p2, p2, p3, p68881, p413263⟩ (by decide +kernel)

theorem p683199780311 : Nat.Prime 683199780311 :=
  certified 683199780311 11 40 [2, 5, 198841, 343591]
    ⟨p2, p5, p198841, p343591⟩ (by decide +kernel)

theorem p683289042253 : Nat.Prime 683289042253 :=
  certified 683289042253 5 40 [2, 2, 3, 3271, 17407751]
    ⟨p2, p2, p3, p3271, p17407751⟩ (by decide +kernel)

theorem p683378328881 : Nat.Prime 683378328881 :=
  certified 683378328881 3 40 [2, 2, 2, 2, 5, 13, 6359, 103333]
    ⟨p2, p2, p2, p2, p5, p13, p6359, p103333⟩ (by decide +kernel)

theorem p683381634889 : Nat.Prime 683381634889 :=
  certified 683381634889 11 40 [2, 2, 2, 3, 677, 5573, 7547]
    ⟨p2, p2, p2, p3, p677, p5573, p7547⟩ (by decide +kernel)

theorem p683388248927 : Nat.Prime 683388248927 :=
  certified 683388248927 5 40 [2, 23, 73, 383, 531359]
    ⟨p2, p23, p73, p383, p531359⟩ (by decide +kernel)

theorem p683401475717 : Nat.Prime 683401475717 :=
  certified 683401475717 2 40 [2, 2, 41, 29179, 142811]
    ⟨p2, p2, p41, p29179, p142811⟩ (by decide +kernel)

theorem p683431236581 : Nat.Prime 683431236581 :=
  certified 683431236581 2 40 [2, 2, 5, 47, 8677, 83791]
    ⟨p2, p2, p5, p47, p8677, p83791⟩ (by decide +kernel)

theorem p683470918703 : Nat.Prime 683470918703 :=
  certified 683470918703 10 40 [2, 11, 13, 23087, 103511]
    ⟨p2, p11, p13, p23087, p103511⟩ (by decide +kernel)

theorem p683480839439 : Nat.Prime 683480839439 :=
  certified 683480839439 13 40 [2, 252443, 1353733]
    ⟨p2, p252443, p1353733⟩ (by decide +kernel)

theorem p683607334829 : Nat.Prime 683607334829 :=
  certified 683607334829 2 40 [2, 2, 11, 19, 23, 43, 826807]
    ⟨p2, p2, p11, p19, p23, p43, p826807⟩ (by decide +kernel)

theorem p683616429709 : Nat.Prime 683616429709 :=
  certified 683616429709 2 40 [2, 2, 3, 911, 62533519]
    ⟨p2, p2, p3, p911, p62533519⟩ (by decide +kernel)

theorem p683735495501 : Nat.Prime 683735495501 :=
  certified 683735495501 3 40 [2, 2, 5, 5, 5, 41, 3323, 10037]
    ⟨p2, p2, p5, p5, p5, p41, p3323, p10037⟩ (by decide +kernel)

theorem p683775186641 : Nat.Prime 683775186641 :=
  certified 683775186641 3 40 [2, 2, 2, 2, 5, 7, 13, 7951, 11813]
    ⟨p2, p2, p2, p2, p5, p7, p13, p7951, p11813⟩ (by decide +kernel)

theorem p683808263251 : Nat.Prime 683808263251 :=
  certified 683808263251 2 40 [2, 3, 5, 5, 5, 7, 43, 3029051]
    ⟨p2, p3, p5, p5, p5, p7, p43, p3029051⟩ (by decide +kernel)

theorem p683874418273 : Nat.Prime 683874418273 :=
  certified 683874418273 13 40 [2, 2, 2, 2, 2, 3, 7123691857]
    ⟨p2, p2, p2, p2, p2, p3, p7123691857⟩ (by decide +kernel)

theorem p683993507299 : Nat.Prime 683993507299 :=
  certified 683993507299 2 40 [2, 3, 17, 79, 84883781]
    ⟨p2, p3, p17, p79, p84883781⟩ (by decide +kernel)

theorem p683996815669 : Nat.Prime 683996815669 :=
  certified 683996815669 2 40 [2, 2, 3, 17, 29, 115618123]
    ⟨p2, p2, p3, p17, p29, p115618123⟩ (by decide +kernel)

theorem p684165542387 : Nat.Prime 684165542387 :=
  certified 684165542387 2 40 [2, 31, 83, 113, 1176557]
    ⟨p2, p31, p83, p113, p1176557⟩ (by decide +kernel)

theorem p684281347147 : Nat.Prime 684281347147 :=
  certified 684281347147 3 40 [2, 3, 3, 3, 3, 3, 2917, 482683]
    ⟨p2, p3, p3, p3, p3, p3, p2917, p482683⟩ (by decide +kernel)

theorem p684311126909 : Nat.Prime 684311126909 :=
  certified 684311126909 2 40 [2, 2, 2131, 80280517]
    ⟨p2, p2, p2131, p80280517⟩ (by decide +kernel)

theorem p684413707847 : Nat.Prime 684413707847 :=
  certified 684413707847 5 40 [2, 11, 3541, 8785573]
    ⟨p2, p11, p3541, p8785573⟩ (by decide +kernel)

theorem p684430253807 : Nat.Prime 684430253807 :=
  certified 684430253807 5 40 [2, 13, 23, 97, 131, 90071]
    ⟨p2, p13, p23, p97, p131, p90071⟩ (by decide +kernel)

theorem p684572557297 : Nat.Prime 684572557297 :=
  certified 684572557297 5 40 [2, 2, 2, 2, 3, 37, 3727, 103423]
    ⟨p2, p2, p2, p2, p3, p37, p3727, p103423⟩ (by decide +kernel)

theorem p684638750017 : Nat.Prime 684638750017 :=
  certified 684638750017 10 40 [2, 2, 2, 2, 2, 2, 3, 3, 13, 13, 17, 71, 5827]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p13, p13, p17, p71, p5827⟩ (by decide +kernel)

theorem p684668537783 : Nat.Prime 684668537783 :=
  certified 684668537783 5 40 [2, 71, 21191, 227531]
    ⟨p2, p71, p21191, p227531⟩ (by decide +kernel)

theorem p684976382669 : Nat.Prime 684976382669 :=
  certified 684976382669 2 40 [2, 2, 46327, 3696421]
    ⟨p2, p2, p46327, p3696421⟩ (by decide +kernel)

theorem p684986314297 : Nat.Prime 684986314297 :=
  certified 684986314297 7 40 [2, 2, 2, 3, 271, 509, 206911]
    ⟨p2, p2, p2, p3, p271, p509, p206911⟩ (by decide +kernel)

theorem p685049216251 : Nat.Prime 685049216251 :=
  certified 685049216251 3 40 [2, 3, 5, 5, 5, 5, 7, 7, 211, 17669]
    ⟨p2, p3, p5, p5, p5, p5, p7, p7, p211, p17669⟩ (by decide +kernel)

theorem p685055837707 : Nat.Prime 685055837707 :=
  certified 685055837707 3 40 [2, 3, 17, 23, 292010161]
    ⟨p2, p3, p17, p23, p292010161⟩ (by decide +kernel)

theorem p685085634593 : Nat.Prime 685085634593 :=
  certified 685085634593 3 40 [2, 2, 2, 2, 2, 17, 17, 179, 557, 743]
    ⟨p2, p2, p2, p2, p2, p17, p17, p179, p557, p743⟩ (by decide +kernel)

theorem p685148541149 : Nat.Prime 685148541149 :=
  certified 685148541149 2 40 [2, 2, 41, 8719, 479153]
    ⟨p2, p2, p41, p8719, p479153⟩ (by decide +kernel)

theorem p685155163037 : Nat.Prime 685155163037 :=
  certified 685155163037 2 40 [2, 2, 2749, 62309491]
    ⟨p2, p2, p2749, p62309491⟩ (by decide +kernel)

theorem p685218072389 : Nat.Prime 685218072389 :=
  certified 685218072389 2 40 [2, 2, 115903, 1477999]
    ⟨p2, p2, p115903, p1477999⟩ (by decide +kernel)

theorem p685287608021 : Nat.Prime 685287608021 :=
  certified 685287608021 3 40 [2, 2, 5, 1487, 1931, 11933]
    ⟨p2, p2, p5, p1487, p1931, p11933⟩ (by decide +kernel)

theorem p685307475877 : Nat.Prime 685307475877 :=
  certified 685307475877 5 40 [2, 2, 3, 23, 2482998101]
    ⟨p2, p2, p3, p23, p2482998101⟩ (by decide +kernel)

theorem p685314098549 : Nat.Prime 685314098549 :=
  certified 685314098549 2 40 [2, 2, 2713, 6053, 10433]
    ⟨p2, p2, p2713, p6053, p10433⟩ (by decide +kernel)

theorem p685337278193 : Nat.Prime 685337278193 :=
  certified 685337278193 3 40 [2, 2, 2, 2, 7, 359, 1153, 14783]
    ⟨p2, p2, p2, p2, p7, p359, p1153, p14783⟩ (by decide +kernel)

theorem p685363769677 : Nat.Prime 685363769677 :=
  certified 685363769677 2 40 [2, 2, 3, 3, 19037882491]
    ⟨p2, p2, p3, p3, p19037882491⟩ (by decide +kernel)

theorem p685373704109 : Nat.Prime 685373704109 :=
  certified 685373704109 2 40 [2, 2, 1721, 4493, 22159]
    ⟨p2, p2, p1721, p4493, p22159⟩ (by decide +kernel)

theorem p685423377389 : Nat.Prime 685423377389 :=
  certified 685423377389 2 40 [2, 2, 227, 22091, 34171]
    ⟨p2, p2, p227, p22091, p34171⟩ (by decide +kernel)

theorem p685466429017 : Nat.Prime 685466429017 :=
  certified 685466429017 5 40 [2, 2, 2, 3, 17, 263, 787, 8117]
    ⟨p2, p2, p2, p3, p17, p263, p787, p8117⟩ (by decide +kernel)

theorem p685595592037 : Nat.Prime 685595592037 :=
  certified 685595592037 2 40 [2, 2, 3, 3, 19044322001]
    ⟨p2, p2, p3, p3, p19044322001⟩ (by decide +kernel)

theorem p685694956487 : Nat.Prime 685694956487 :=
  certified 685694956487 5 40 [2, 61, 5620450463]
    ⟨p2, p61, p5620450463⟩ (by decide +kernel)

theorem p685751266181 : Nat.Prime 685751266181 :=
  certified 685751266181 2 40 [2, 2, 5, 109, 277, 1135613]
    ⟨p2, p2, p5, p109, p277, p1135613⟩ (by decide +kernel)

theorem p685781078149 : Nat.Prime 685781078149 :=
  certified 685781078149 2 40 [2, 2, 3, 3, 42649, 446657]
    ⟨p2, p2, p3, p3, p42649, p446657⟩ (by decide +kernel)

theorem p685804265677 : Nat.Prime 685804265677 :=
  certified 685804265677 2 40 [2, 2, 3, 3, 3, 127, 50000311]
    ⟨p2, p2, p3, p3, p3, p127, p50000311⟩ (by decide +kernel)

theorem p685913583539 : Nat.Prime 685913583539 :=
  certified 685913583539 2 40 [2, 1879, 5683, 32117]
    ⟨p2, p1879, p5683, p32117⟩ (by decide +kernel)

theorem p685930147627 : Nat.Prime 685930147627 :=
  certified 685930147627 3 40 [2, 3, 811, 140963861]
    ⟨p2, p3, p811, p140963861⟩ (by decide +kernel)

theorem p685950024833 : Nat.Prime 685950024833 :=
  certified 685950024833 3 40 [2, 2, 2, 2, 2, 2, 2, 12941, 414109]
    ⟨p2, p2, p2, p2, p2, p2, p2, p12941, p414109⟩ (by decide +kernel)

theorem p685979840681 : Nat.Prime 685979840681 :=
  certified 685979840681 3 40 [2, 2, 2, 5, 41413, 414109]
    ⟨p2, p2, p2, p5, p41413, p414109⟩ (by decide +kernel)

theorem p686240098889 : Nat.Prime 686240098889 :=
  certified 686240098889 3 40 [2, 2, 2, 85780012361]
    ⟨p2, p2, p2, p85780012361⟩ (by decide +kernel)

theorem p686258157647 : Nat.Prime 686258157647 :=
  certified 686258157647 5 40 [2, 23, 1297, 11502433]
    ⟨p2, p23, p1297, p11502433⟩ (by decide +kernel)

theorem p686327745599 : Nat.Prime 686327745599 :=
  certified 686327745599 11 40 [2, 11, 61, 109, 1237, 3793]
    ⟨p2, p11, p61, p109, p1237, p3793⟩ (by decide +kernel)

theorem p686440419193 : Nat.Prime 686440419193 :=
  certified 686440419193 5 40 [2, 2, 2, 3, 3, 11, 866717701]
    ⟨p2, p2, p2, p3, p3, p11, p866717701⟩ (by decide +kernel)

theorem p686490131113 : Nat.Prime 686490131113 :=
  certified 686490131113 5 40 [2, 2, 2, 3, 15101, 1894163]
    ⟨p2, p2, p2, p3, p15101, p1894163⟩ (by decide +kernel)

theorem p686556416561 : Nat.Prime 686556416561 :=
  certified 686556416561 3 40 [2, 2, 2, 2, 5, 7, 7, 19, 89, 103573]
    ⟨p2, p2, p2, p2, p5, p7, p7, p19, p89, p103573⟩ (by decide +kernel)

theorem p686558791799 : Nat.Prime 686558791799 :=
  certified 686558791799 11 40 [2, 11, 71, 1499, 293221]
    ⟨p2, p11, p71, p1499, p293221⟩ (by decide +kernel)

theorem p686639277757 : Nat.Prime 686639277757 :=
  certified 686639277757 5 40 [2, 2, 3, 3, 19073313271]
    ⟨p2, p2, p3, p3, p19073313271⟩ (by decide +kernel)

theorem p686742860899 : Nat.Prime 686742860899 :=
  certified 686742860899 2 40 [2, 3, 3, 3, 991, 12832957]
    ⟨p2, p3, p3, p3, p991, p12832957⟩ (by decide +kernel)

theorem p686778495763 : Nat.Prime 686778495763 :=
  certified 686778495763 2 40 [2, 3, 617, 185515531]
    ⟨p2, p3, p617, p185515531⟩ (by decide +kernel)

theorem p686924358473 : Nat.Prime 686924358473 :=
  certified 686924358473 3 40 [2, 2, 2, 11, 101, 373, 383, 541]
    ⟨p2, p2, p2, p11, p101, p373, p383, p541⟩ (by decide +kernel)

theorem p687043712083 : Nat.Prime 687043712083 :=
  certified 687043712083 2 40 [2, 3, 7, 13, 1258321817]
    ⟨p2, p3, p7, p13, p1258321817⟩ (by decide +kernel)

theorem p687143181437 : Nat.Prime 687143181437 :=
  certified 687143181437 2 40 [2, 2, 101, 509, 761, 4391]
    ⟨p2, p2, p101, p509, p761, p4391⟩ (by decide +kernel)

theorem p687202866517 : Nat.Prime 687202866517 :=
  certified 687202866517 6 40 [2, 2, 3, 43, 1331788501]
    ⟨p2, p2, p3, p43, p1331788501⟩ (by decide +kernel)

theorem p687262554157 : Nat.Prime 687262554157 :=
  certified 687262554157 2 40 [2, 2, 3, 17, 29, 116170141]
    ⟨p2, p2, p3, p17, p29, p116170141⟩ (by decide +kernel)

theorem p687335509241 : Nat.Prime 687335509241 :=
  certified 687335509241 3 40 [2, 2, 2, 5, 109, 3803, 41453]
    ⟨p2, p2, p2, p5, p109, p3803, p41453⟩ (by decide +kernel)

theorem p687345457961 : Nat.Prime 687345457961 :=
  certified 687345457961 6 40 [2, 2, 2, 5, 7, 41453, 59219]
    ⟨p2, p2, p2, p5, p7, p41453, p59219⟩ (by decide +kernel)

theorem p687355406753 : Nat.Prime 687355406753 :=
  certified 687355406753 3 40 [2, 2, 2, 2, 2, 7, 51817, 59219]
    ⟨p2, p2, p2, p2, p2, p7, p51817, p59219⟩ (by decide +kernel)

theorem p687401835401 : Nat.Prime 687401835401 :=
  certified 687401835401 6 40 [2, 2, 2, 5, 5, 7, 8291, 59221]
    ⟨p2, p2, p2, p5, p5, p7, p8291, p59221⟩ (by decide +kernel)

theorem p687425050309 : Nat.Prime 687425050309 :=
  certified 687425050309 2 40 [2, 2, 3, 131, 659, 663571]
    ⟨p2, p2, p3, p131, p659, p663571⟩ (by decide +kernel)

theorem p687444947509 : Nat.Prime 687444947509 :=
  certified 687444947509 13 40 [2, 2, 3, 11, 31, 263, 397, 1609]
    ⟨p2, p2, p3, p11, p31, p263, p397, p1609⟩ (by decide +kernel)

theorem p687482260159 : Nat.Prime 687482260159 :=
  certified 687482260159 3 40 [2, 3, 479, 577, 414571]
    ⟨p2, p3, p479, p577, p414571⟩ (by decide +kernel)

theorem p687504647273 : Nat.Prime 687504647273 :=
  certified 687504647273 3 40 [2, 2, 2, 97, 607, 683, 2137]
    ⟨p2, p2, p2, p97, p607, p683, p2137⟩ (by decide +kernel)

theorem p687561030809 : Nat.Prime 687561030809 :=
  certified 687561030809 3 40 [2, 2, 2, 207293, 414607]
    ⟨p2, p2, p2, p207293, p414607⟩ (by decide +kernel)

theorem p687634002091 : Nat.Prime 687634002091 :=
  certified 687634002091 2 40 [2, 3, 3, 5, 7, 569, 1918247]
    ⟨p2, p3, p3, p5, p7, p569, p1918247⟩ (by decide +kernel)

theorem p687653074747 : Nat.Prime 687653074747 :=
  certified 687653074747 7 40 [2, 3, 3, 3, 11, 30713, 37693]
    ⟨p2, p3, p3, p3, p11, p30713, p37693⟩ (by decide +kernel)

theorem p687653903957 : Nat.Prime 687653903957 :=
  certified 687653903957 2 40 [2, 2, 439, 491, 797561]
    ⟨p2, p2, p439, p491, p797561⟩ (by decide +kernel)

theorem p688088499113 : Nat.Prime 688088499113 :=
  certified 688088499113 3 40 [2, 2, 2, 7, 193, 307, 207377]
    ⟨p2, p2, p2, p7, p193, p307, p207377⟩ (by decide +kernel)

theorem p688101771341 : Nat.Prime 688101771341 :=
  certified 688101771341 3 40 [2, 2, 5, 47, 10273, 71257]
    ⟨p2, p2, p5, p47, p10273, p71257⟩ (by decide +kernel)

theorem p688131634349 : Nat.Prime 688131634349 :=
  certified 688131634349 2 40 [2, 2, 26947, 6384121]
    ⟨p2, p2, p26947, p6384121⟩ (by decide +kernel)

theorem p688148225183 : Nat.Prime 688148225183 :=
  certified 688148225183 5 40 [2, 11, 409, 76477909]
    ⟨p2, p11, p409, p76477909⟩ (by decide +kernel)

theorem p688167443933 : Nat.Prime 688167443933 :=
  certified 688167443933 2 40 [2, 2, 197, 353, 2473963]
    ⟨p2, p2, p197, p353, p2473963⟩ (by decide +kernel)

theorem p688257729673 : Nat.Prime 688257729673 :=
  certified 688257729673 5 40 [2, 2, 2, 3, 44909, 638567]
    ⟨p2, p2, p2, p3, p44909, p638567⟩ (by decide +kernel)

theorem p688280958907 : Nat.Prime 688280958907 :=
  certified 688280958907 2 40 [2, 3, 4549, 25217299]
    ⟨p2, p3, p4549, p25217299⟩ (by decide +kernel)

theorem p688436937833 : Nat.Prime 688436937833 :=
  certified 688436937833 3 40 [2, 2, 2, 7, 73, 5683, 29633]
    ⟨p2, p2, p2, p7, p73, p5683, p29633⟩ (by decide +kernel)

theorem p688446894089 : Nat.Prime 688446894089 :=
  certified 688446894089 7 40 [2, 2, 2, 23, 29, 71, 311, 5843]
    ⟨p2, p2, p2, p23, p29, p71, p311, p5843⟩ (by decide +kernel)

theorem p688450213439 : Nat.Prime 688450213439 :=
  certified 688450213439 7 40 [2, 13, 13, 34583, 58897]
    ⟨p2, p13, p13, p34583, p58897⟩ (by decide +kernel)

theorem p688456851211 : Nat.Prime 688456851211 :=
  certified 688456851211 2 40 [2, 3, 3, 5, 59, 73, 1776067]
    ⟨p2, p3, p3, p5, p59, p73, p1776067⟩ (by decide +kernel)

theorem p688599572753 : Nat.Prime 688599572753 :=
  certified 688599572753 3 40 [2, 2, 2, 2, 7, 13, 79, 101, 59273]
    ⟨p2, p2, p2, p2, p7, p13, p79, p101, p59273⟩ (by decide +kernel)

theorem p688619488517 : Nat.Prime 688619488517 :=
  certified 688619488517 2 40 [2, 2, 29, 241, 1279, 19259]
    ⟨p2, p2, p29, p241, p1279, p19259⟩ (by decide +kernel)

theorem p688649362781 : Nat.Prime 688649362781 :=
  certified 688649362781 2 40 [2, 2, 5, 37, 43, 43, 503303]
    ⟨p2, p2, p5, p37, p43, p43, p503303⟩ (by decide +kernel)

theorem p688666789693 : Nat.Prime 688666789693 :=
  certified 688666789693 5 40 [2, 2, 3, 3, 3, 3, 7, 31, 853, 11483]
    ⟨p2, p2, p3, p3, p3, p3, p7, p31, p853, p11483⟩ (by decide +kernel)

theorem p688815342599 : Nat.Prime 688815342599 :=
  certified 688815342599 13 40 [2, 1607, 214317157]
    ⟨p2, p1607, p214317157⟩ (by decide +kernel)

theorem p688845221069 : Nat.Prime 688845221069 :=
  certified 688845221069 2 40 [2, 2, 172211305267]
    ⟨p2, p2, p172211305267⟩ (by decide +kernel)

theorem p688878420143 : Nat.Prime 688878420143 :=
  certified 688878420143 5 40 [2, 11, 31312655461]
    ⟨p2, p11, p31312655461⟩ (by decide +kernel)

theorem p688980512347 : Nat.Prime 688980512347 :=
  certified 688980512347 2 40 [2, 3, 7, 19763, 830051]
    ⟨p2, p3, p7, p19763, p830051⟩ (by decide +kernel)

theorem p689064349793 : Nat.Prime 689064349793 :=
  certified 689064349793 3 40 [2, 2, 2, 2, 2, 7, 13, 29, 1789, 4561]
    ⟨p2, p2, p2, p2, p2, p7, p13, p29, p1789, p4561⟩ (by decide +kernel)

theorem p689084272309 : Nat.Prime 689084272309 :=
  certified 689084272309 6 40 [2, 2, 3, 38671, 1484929]
    ⟨p2, p2, p3, p38671, p1484929⟩ (by decide +kernel)

theorem p689154003407 : Nat.Prime 689154003407 :=
  certified 689154003407 5 40 [2, 11, 83, 239, 661, 2389]
    ⟨p2, p11, p83, p239, p661, p2389⟩ (by decide +kernel)

theorem p689217096313 : Nat.Prime 689217096313 :=
  certified 689217096313 5 40 [2, 2, 2, 3, 3, 17, 2713, 207551]
    ⟨p2, p2, p2, p3, p3, p17, p2713, p207551⟩ (by decide +kernel)

theorem p689343291269 : Nat.Prime 689343291269 :=
  certified 689343291269 2 40 [2, 2, 37, 4657724941]
    ⟨p2, p2, p37, p4657724941⟩ (by decide +kernel)

theorem p689363217839 : Nat.Prime 689363217839 :=
  certified 689363217839 7 40 [2, 61, 661, 1319, 6481]
    ⟨p2, p61, p661, p1319, p6481⟩ (by decide +kernel)

theorem p689386465837 : Nat.Prime 689386465837 :=
  certified 689386465837 5 40 [2, 2, 3, 3, 3, 6383208017]
    ⟨p2, p2, p3, p3, p3, p6383208017⟩ (by decide +kernel)

theorem p689413035461 : Nat.Prime 689413035461 :=
  certified 689413035461 2 40 [2, 2, 5, 593, 881, 65981]
    ⟨p2, p2, p5, p593, p881, p65981⟩ (by decide +kernel)

theorem p689416356709 : Nat.Prime 689416356709 :=
  certified 689416356709 2 40 [2, 2, 3, 3, 86389, 221677]
    ⟨p2, p2, p3, p3, p86389, p221677⟩ (by decide +kernel)

theorem p689428008491 : Nat.Prime 689428008491 :=
  certified 689428008491 2 40 [2, 5, 13, 62723, 84551]
    ⟨p2, p5, p13, p62723, p84551⟩ (by decide +kernel)

theorem p689462854877 : Nat.Prime 689462854877 :=
  certified 689462854877 2 40 [2, 2, 10501, 16414219]
    ⟨p2, p2, p10501, p16414219⟩ (by decide +kernel)

theorem p689496068869 : Nat.Prime 689496068869 :=
  certified 689496068869 2 40 [2, 2, 3, 233, 246600883]
    ⟨p2, p2, p3, p233, p246600883⟩ (by decide +kernel)

theorem p689535926669 : Nat.Prime 689535926669 :=
  certified 689535926669 2 40 [2, 2, 131, 1315908257]
    ⟨p2, p2, p131, p1315908257⟩ (by decide +kernel)

theorem p689542569757 : Nat.Prime 689542569757 :=
  certified 689542569757 2 40 [2, 2, 3, 3, 101, 419, 439, 1031]
    ⟨p2, p2, p3, p3, p101, p419, p439, p1031⟩ (by decide +kernel)

theorem p689582428877 : Nat.Prime 689582428877 :=
  certified 689582428877 2 40 [2, 2, 11, 29, 281, 1923221]
    ⟨p2, p2, p11, p29, p281, p1923221⟩ (by decide +kernel)

theorem p689585750389 : Nat.Prime 689585750389 :=
  certified 689585750389 6 40 [2, 2, 3, 3, 43, 445468831]
    ⟨p2, p2, p3, p3, p43, p445468831⟩ (by decide +kernel)

theorem p689645541593 : Nat.Prime 689645541593 :=
  certified 689645541593 5 40 [2, 2, 2, 7, 7, 19, 223, 277, 1499]
    ⟨p2, p2, p2, p7, p7, p19, p223, p277, p1499⟩ (by decide +kernel)

theorem p689814963589 : Nat.Prime 689814963589 :=
  certified 689814963589 2 40 [2, 2, 3, 191, 4549, 66161]
    ⟨p2, p2, p3, p191, p4549, p66161⟩ (by decide +kernel)

theorem p689831574643 : Nat.Prime 689831574643 :=
  certified 689831574643 17 40 [2, 3, 3, 7, 5474853767]
    ⟨p2, p3, p3, p7, p5474853767⟩ (by decide +kernel)

theorem p689881408837 : Nat.Prime 689881408837 :=
  certified 689881408837 2 40 [2, 2, 3, 57490117403]
    ⟨p2, p2, p3, p57490117403⟩ (by decide +kernel)

theorem p689924600611 : Nat.Prime 689924600611 :=
  certified 689924600611 2 40 [2, 3, 5, 7, 7, 6229, 75347]
    ⟨p2, p3, p5, p7, p7, p6229, p75347⟩ (by decide +kernel)

theorem p689961148301 : Nat.Prime 689961148301 :=
  certified 689961148301 7 40 [2, 2, 5, 5, 17, 43, 9438593]
    ⟨p2, p2, p5, p5, p17, p43, p9438593⟩ (by decide +kernel)

theorem p690024278161 : Nat.Prime 690024278161 :=
  certified 690024278161 37 40 [2, 2, 2, 2, 3, 3, 5, 7, 83, 139, 11867]
    ⟨p2, p2, p2, p2, p3, p3, p5, p7, p83, p139, p11867⟩ (by decide +kernel)

theorem p690110671429 : Nat.Prime 690110671429 :=
  certified 690110671429 2 40 [2, 2, 3, 3, 19169740873]
    ⟨p2, p2, p3, p3, p19169740873⟩ (by decide +kernel)

theorem p690190423667 : Nat.Prime 690190423667 :=
  certified 690190423667 2 40 [2, 59, 3923, 1490969]
    ⟨p2, p59, p3923, p1490969⟩ (by decide +kernel)

theorem p690210362509 : Nat.Prime 690210362509 :=
  certified 690210362509 2 40 [2, 2, 3, 23, 439, 5696497]
    ⟨p2, p2, p3, p23, p439, p5696497⟩ (by decide +kernel)

theorem p690230301547 : Nat.Prime 690230301547 :=
  certified 690230301547 3 40 [2, 3, 1399, 5923, 13883]
    ⟨p2, p3, p1399, p5923, p13883⟩ (by decide +kernel)

theorem p690252733363 : Nat.Prime 690252733363 :=
  certified 690252733363 2 40 [2, 3, 156139, 736793]
    ⟨p2, p3, p156139, p736793⟩ (by decide +kernel)

theorem p690330001301 : Nat.Prime 690330001301 :=
  certified 690330001301 2 40 [2, 2, 5, 5, 70229, 98297]
    ⟨p2, p2, p5, p5, p70229, p98297⟩ (by decide +kernel)

theorem p690413089859 : Nat.Prime 690413089859 :=
  certified 690413089859 2 40 [2, 317, 26003, 41879]
    ⟨p2, p317, p26003, p41879⟩ (by decide +kernel)

theorem p690433031909 : Nat.Prime 690433031909 :=
  certified 690433031909 2 40 [2, 2, 419, 11677, 35279]
    ⟨p2, p2, p419, p11677, p35279⟩ (by decide +kernel)

theorem p690599226349 : Nat.Prime 690599226349 :=
  certified 690599226349 2 40 [2, 2, 3, 3, 3, 28111, 227471]
    ⟨p2, p2, p3, p3, p3, p28111, p227471⟩ (by decide +kernel)

theorem p690612518341 : Nat.Prime 690612518341 :=
  certified 690612518341 2 40 [2, 2, 3, 3, 3, 5, 25943, 49297]
    ⟨p2, p2, p3, p3, p3, p5, p25943, p49297⟩ (by decide +kernel)

theorem p690622495273 : Nat.Prime 690622495273 :=
  certified 690622495273 5 40 [2, 2, 2, 3, 3, 3, 7639, 418553]
    ⟨p2, p2, p2, p3, p3, p3, p7639, p418553⟩ (by decide +kernel)

theorem p690712250279 : Nat.Prime 690712250279 :=
  certified 690712250279 7 40 [2, 64453, 5358263]
    ⟨p2, p64453, p5358263⟩ (by decide +kernel)

theorem p690828607699 : Nat.Prime 690828607699 :=
  certified 690828607699 14 40 [2, 3, 115138101283]
    ⟨p2, p3, p115138101283⟩ (by decide +kernel)

theorem p690921700561 : Nat.Prime 690921700561 :=
  certified 690921700561 17 40 [2, 2, 2, 2, 3, 3, 5, 7, 13, 2309, 4567]
    ⟨p2, p2, p2, p2, p3, p3, p5, p7, p13, p2309, p4567⟩ (by decide +kernel)

theorem p690925857179 : Nat.Prime 690925857179 :=
  certified 690925857179 2 40 [2, 415609, 831221]
    ⟨p2, p415609, p831221⟩ (by decide +kernel)

theorem p690981549931 : Nat.Prime 690981549931 :=
  certified 690981549931 2 40 [2, 3, 3, 5, 7, 859, 1276829]
    ⟨p2, p3, p3, p5, p7, p859, p1276829⟩ (by decide +kernel)

theorem p691061352593 : Nat.Prime 691061352593 :=
  certified 691061352593 5 40 [2, 2, 2, 2, 13, 31973, 103913]
    ⟨p2, p2, p2, p2, p13, p31973, p103913⟩ (by decide +kernel)

theorem p691097929877 : Nat.Prime 691097929877 :=
  certified 691097929877 2 40 [2, 2, 1109, 155793041]
    ⟨p2, p2, p1109, p155793041⟩ (by decide +kernel)

theorem p691162286333 : Nat.Prime 691162286333 :=
  certified 691162286333 3 40 [2, 2, 7, 24684367369]
    ⟨p2, p2, p7, p24684367369⟩ (by decide +kernel)

theorem p691177739563 : Nat.Prime 691177739563 :=
  certified 691177739563 2 40 [2, 3, 3, 127, 9137, 33091]
    ⟨p2, p3, p3, p127, p9137, p33091⟩ (by decide +kernel)

theorem p691237599469 : Nat.Prime 691237599469 :=
  certified 691237599469 2 40 [2, 2, 3, 13, 29, 2309, 66173]
    ⟨p2, p2, p3, p13, p29, p2309, p66173⟩ (by decide +kernel)

theorem p691268104991 : Nat.Prime 691268104991 :=
  certified 691268104991 14 40 [2, 5, 167, 773, 535489]
    ⟨p2, p5, p167, p773, p535489⟩ (by decide +kernel)

theorem p691277507741 : Nat.Prime 691277507741 :=
  certified 691277507741 2 40 [2, 2, 5, 131, 151, 1747327]
    ⟨p2, p2, p5, p131, p151, p1747327⟩ (by decide +kernel)

theorem p691327394501 : Nat.Prime 691327394501 :=
  certified 691327394501 2 40 [2, 2, 5, 5, 5, 47, 1193, 24659]
    ⟨p2, p2, p5, p5, p5, p47, p1193, p24659⟩ (by decide +kernel)

theorem p691460434673 : Nat.Prime 691460434673 :=
  certified 691460434673 3 40 [2, 2, 2, 2, 7, 17, 31, 37, 479, 661]
    ⟨p2, p2, p2, p2, p7, p17, p31, p37, p479, p661⟩ (by decide +kernel)

theorem p691480391807 : Nat.Prime 691480391807 :=
  certified 691480391807 5 40 [2, 37, 5113, 1827563]
    ⟨p2, p37, p5113, p1827563⟩ (by decide +kernel)

theorem p691530285869 : Nat.Prime 691530285869 :=
  certified 691530285869 2 40 [2, 2, 89, 193, 1511, 6661]
    ⟨p2, p2, p89, p193, p1511, p6661⟩ (by decide +kernel)

theorem p691586834669 : Nat.Prime 691586834669 :=
  certified 691586834669 2 40 [2, 2, 181813, 950959]
    ⟨p2, p2, p181813, p950959⟩ (by decide +kernel)

theorem p691610120153 : Nat.Prime 691610120153 :=
  certified 691610120153 3 40 [2, 2, 2, 7, 7, 23, 101, 179, 4243]
    ⟨p2, p2, p2, p7, p7, p23, p101, p179, p4243⟩ (by decide +kernel)

theorem p691636728421 : Nat.Prime 691636728421 :=
  certified 691636728421 6 40 [2, 2, 3, 3, 5, 11, 11, 31755589]
    ⟨p2, p2, p3, p3, p5, p11, p11, p31755589⟩ (by decide +kernel)

theorem p691646712331 : Nat.Prime 691646712331 :=
  certified 691646712331 3 40 [2, 3, 5, 7, 3293555773]
    ⟨p2, p3, p5, p7, p3293555773⟩ (by decide +kernel)

theorem p691660018741 : Nat.Prime 691660018741 :=
  certified 691660018741 6 40 [2, 2, 3, 5, 37, 16987, 18341]
    ⟨p2, p2, p3, p5, p37, p16987, p18341⟩ (by decide +kernel)

theorem p691719899137 : Nat.Prime 691719899137 :=
  certified 691719899137 5 40 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 16083517]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p7, p16083517⟩ (by decide +kernel)

theorem p691809725993 : Nat.Prime 691809725993 :=
  certified 691809725993 3 40 [2, 2, 2, 7, 11, 11, 269, 491, 773]
    ⟨p2, p2, p2, p7, p11, p11, p269, p491, p773⟩ (by decide +kernel)

theorem p691839664741 : Nat.Prime 691839664741 :=
  certified 691839664741 6 40 [2, 2, 3, 3, 5, 7, 31, 53, 179, 1867]
    ⟨p2, p2, p3, p3, p5, p7, p31, p53, p179, p1867⟩ (by decide +kernel)

theorem p691847155297 : Nat.Prime 691847155297 :=
  certified 691847155297 10 40 [2, 2, 2, 2, 2, 3, 3, 11, 17, 139, 92419]
    ⟨p2, p2, p2, p2, p2, p3, p3, p11, p17, p139, p92419⟩ (by decide +kernel)

theorem p691889576393 : Nat.Prime 691889576393 :=
  certified 691889576393 3 40 [2, 2, 2, 7, 61, 487, 415901]
    ⟨p2, p2, p2, p7, p61, p487, p415901⟩ (by decide +kernel)

theorem p691939485233 : Nat.Prime 691939485233 :=
  certified 691939485233 3 40 [2, 2, 2, 2, 83, 5011, 103979]
    ⟨p2, p2, p2, p2, p83, p5011, p103979⟩ (by decide +kernel)

theorem p691969431397 : Nat.Prime 691969431397 :=
  certified 691969431397 5 40 [2, 2, 3, 23, 7237, 346433]
    ⟨p2, p2, p3, p23, p7237, p346433⟩ (by decide +kernel)

theorem p691976086013 : Nat.Prime 691976086013 :=
  certified 691976086013 2 40 [2, 2, 311, 1033, 538481]
    ⟨p2, p2, p311, p1033, p538481⟩ (by decide +kernel)

theorem p692039305277 : Nat.Prime 692039305277 :=
  certified 692039305277 2 40 [2, 2, 11, 17, 43, 127, 191, 887]
    ⟨p2, p2, p11, p17, p43, p127, p191, p887⟩ (by decide +kernel)

theorem p692055945961 : Nat.Prime 692055945961 :=
  certified 692055945961 22 40 [2, 2, 2, 3, 5, 151, 191, 359, 557]
    ⟨p2, p2, p2, p3, p5, p151, p191, p359, p557⟩ (by decide +kernel)

theorem p692079239567 : Nat.Prime 692079239567 :=
  certified 692079239567 5 40 [2, 11, 13, 2419857481]
    ⟨p2, p11, p13, p2419857481⟩ (by decide +kernel)

theorem p692228991983 : Nat.Prime 692228991983 :=
  certified 692228991983 5 40 [2, 11, 61, 827, 623723]
    ⟨p2, p11, p61, p827, p623723⟩ (by decide +kernel)

theorem p692358790549 : Nat.Prime 692358790549 :=
  certified 692358790549 2 40 [2, 2, 3, 57696565879]
    ⟨p2, p2, p3, p57696565879⟩ (by decide +kernel)

theorem p692395401937 : Nat.Prime 692395401937 :=
  certified 692395401937 5 40 [2, 2, 2, 2, 3, 7, 7253, 284117]
    ⟨p2, p2, p2, p2, p3, p7, p7253, p284117⟩ (by decide +kernel)

theorem p692405387873 : Nat.Prime 692405387873 :=
  certified 692405387873 3 40 [2, 2, 2, 2, 2, 11, 109, 131, 347, 397]
    ⟨p2, p2, p2, p2, p2, p11, p109, p131, p347, p397⟩ (by decide +kernel)

theorem p692438672461 : Nat.Prime 692438672461 :=
  certified 692438672461 17 40 [2, 2, 3, 5, 15149, 761809]
    ⟨p2, p2, p3, p5, p15149, p761809⟩ (by decide +kernel)

theorem p692458643873 : Nat.Prime 692458643873 :=
  certified 692458643873 3 40 [2, 2, 2, 2, 2, 137, 3037, 52009]
    ⟨p2, p2, p2, p2, p2, p137, p3037, p52009⟩ (by decide +kernel)

theorem p692485272571 : Nat.Prime 692485272571 :=
  certified 692485272571 2 40 [2, 3, 5, 7, 13, 253657609]
    ⟨p2, p3, p5, p7, p13, p253657609⟩ (by decide +kernel)

theorem p692538531337 : Nat.Prime 692538531337 :=
  certified 692538531337 5 40 [2, 2, 2, 3, 3, 97, 157, 631597]
    ⟨p2, p2, p2, p3, p3, p97, p157, p631597⟩ (by decide +kernel)

theorem p692585134993 : Nat.Prime 692585134993 :=
  certified 692585134993 5 40 [2, 2, 2, 2, 3, 3, 3, 47, 61, 461, 1213]
    ⟨p2, p2, p2, p2, p3, p3, p3, p47, p61, p461, p1213⟩ (by decide +kernel)

theorem p692718296197 : Nat.Prime 692718296197 :=
  certified 692718296197 13 40 [2, 2, 3, 53, 27847, 39113]
    ⟨p2, p2, p3, p53, p27847, p39113⟩ (by decide +kernel)

theorem p692738271457 : Nat.Prime 692738271457 :=
  certified 692738271457 10 40 [2, 2, 2, 2, 2, 3, 7, 7, 11, 19, 149, 4729]
    ⟨p2, p2, p2, p2, p2, p3, p7, p7, p11, p19, p149, p4729⟩ (by decide +kernel)

theorem p692788210859 : Nat.Prime 692788210859 :=
  certified 692788210859 2 40 [2, 421, 3391, 242639]
    ⟨p2, p421, p3391, p242639⟩ (by decide +kernel)

theorem p692834822677 : Nat.Prime 692834822677 :=
  certified 692834822677 2 40 [2, 2, 3, 3, 3, 1663, 3857569]
    ⟨p2, p2, p3, p3, p3, p1663, p3857569⟩ (by decide +kernel)

theorem p692844811117 : Nat.Prime 692844811117 :=
  certified 692844811117 2 40 [2, 2, 3, 139, 415374587]
    ⟨p2, p2, p3, p139, p415374587⟩ (by decide +kernel)

theorem p692908072877 : Nat.Prime 692908072877 :=
  certified 692908072877 2 40 [2, 2, 211, 7541, 108869]
    ⟨p2, p2, p211, p7541, p108869⟩ (by decide +kernel)

theorem p692984656829 : Nat.Prime 692984656829 :=
  certified 692984656829 2 40 [2, 2, 1051, 164839357]
    ⟨p2, p2, p1051, p164839357⟩ (by decide +kernel)

theorem p693044595041 : Nat.Prime 693044595041 :=
  certified 693044595041 12 40 [2, 2, 2, 2, 2, 5, 7, 17, 59, 83, 7433]
    ⟨p2, p2, p2, p2, p2, p5, p7, p17, p59, p83, p7433⟩ (by decide +kernel)

theorem p693107033419 : Nat.Prime 693107033419 :=
  certified 693107033419 3 40 [2, 3, 3, 547, 761, 92503]
    ⟨p2, p3, p3, p547, p761, p92503⟩ (by decide +kernel)

theorem p693194451877 : Nat.Prime 693194451877 :=
  certified 693194451877 2 40 [2, 2, 3, 3, 3, 3, 17, 23, 467, 11717]
    ⟨p2, p2, p3, p3, p3, p3, p17, p23, p467, p11717⟩ (by decide +kernel)

theorem p693207768661 : Nat.Prime 693207768661 :=
  certified 693207768661 2 40 [2, 2, 3, 5, 11, 1050314801]
    ⟨p2, p2, p3, p5, p11, p1050314801⟩ (by decide +kernel)

theorem p693217764313 : Nat.Prime 693217764313 :=
  certified 693217764313 5 40 [2, 2, 2, 3, 389, 74252117]
    ⟨p2, p2, p2, p3, p389, p74252117⟩ (by decide +kernel)

theorem p693267721121 : Nat.Prime 693267721121 :=
  certified 693267721121 3 40 [2, 2, 2, 2, 2, 5, 13, 53, 1571, 4003]
    ⟨p2, p2, p2, p2, p2, p5, p13, p53, p1571, p4003⟩ (by decide +kernel)

theorem p693281875859 : Nat.Prime 693281875859 :=
  certified 693281875859 2 40 [2, 11, 13, 19, 3371, 37847]
    ⟨p2, p11, p13, p19, p3371, p37847⟩ (by decide +kernel)

theorem p693357647707 : Nat.Prime 693357647707 :=
  certified 693357647707 2 40 [2, 3, 3, 3, 19, 14033, 48157]
    ⟨p2, p3, p3, p3, p19, p14033, p48157⟩ (by decide +kernel)

theorem p693394286029 : Nat.Prime 693394286029 :=
  certified 693394286029 10 40 [2, 2, 3, 17971, 3215339]
    ⟨p2, p2, p3, p17971, p3215339⟩ (by decide +kernel)

theorem p693466733149 : Nat.Prime 693466733149 :=
  certified 693466733149 2 40 [2, 2, 3, 7, 1259, 6557233]
    ⟨p2, p2, p3, p7, p1259, p6557233⟩ (by decide +kernel)

theorem p693467565913 : Nat.Prime 693467565913 :=
  certified 693467565913 10 40 [2, 2, 2, 3, 3, 11, 875590361]
    ⟨p2, p2, p2, p3, p3, p11, p875590361⟩ (by decide +kernel)

theorem p693484221047 : Nat.Prime 693484221047 :=
  certified 693484221047 5 40 [2, 346742110523]
    ⟨p2, p346742110523⟩ (by decide +kernel)

theorem p693494213717 : Nat.Prime 693494213717 :=
  certified 693494213717 2 40 [2, 2, 43, 4031943103]
    ⟨p2, p2, p43, p4031943103⟩ (by decide +kernel)

theorem p693507538271 : Nat.Prime 693507538271 :=
  certified 693507538271 7 40 [2, 5, 101, 101, 353, 19259]
    ⟨p2, p5, p101, p101, p353, p19259⟩ (by decide +kernel)

theorem p693624131257 : Nat.Prime 693624131257 :=
  certified 693624131257 13 40 [2, 2, 2, 3, 7, 19, 31, 101, 69403]
    ⟨p2, p2, p2, p3, p7, p19, p31, p101, p69403⟩ (by decide +kernel)

theorem p693657445133 : Nat.Prime 693657445133 :=
  certified 693657445133 2 40 [2, 2, 67, 167, 1427, 10861]
    ⟨p2, p2, p67, p167, p1427, p10861⟩ (by decide +kernel)

theorem p693694091687 : Nat.Prime 693694091687 :=
  certified 693694091687 5 40 [2, 23, 311, 48489731]
    ⟨p2, p23, p311, p48489731⟩ (by decide +kernel)

theorem p693704086259 : Nat.Prime 693704086259 :=
  certified 693704086259 2 40 [2, 19, 1823, 10013917]
    ⟨p2, p19, p1823, p10013917⟩ (by decide +kernel)

theorem p693744898481 : Nat.Prime 693744898481 :=
  certified 693744898481 3 40 [2, 2, 2, 2, 5, 17, 41, 239, 52057]
    ⟨p2, p2, p2, p2, p5, p17, p41, p239, p52057⟩ (by decide +kernel)

theorem p693777381503 : Nat.Prime 693777381503 :=
  certified 693777381503 5 40 [2, 17, 163, 587, 213263]
    ⟨p2, p17, p163, p587, p213263⟩ (by decide +kernel)

theorem p693794038213 : Nat.Prime 693794038213 :=
  certified 693794038213 2 40 [2, 2, 3, 3, 11, 27701, 63247]
    ⟨p2, p2, p3, p3, p11, p27701, p63247⟩ (by decide +kernel)

theorem p693827359349 : Nat.Prime 693827359349 :=
  certified 693827359349 2 40 [2, 2, 8647, 20059771]
    ⟨p2, p2, p8647, p20059771⟩ (by decide +kernel)

theorem p693844018709 : Nat.Prime 693844018709 :=
  certified 693844018709 2 40 [2, 2, 673, 3533, 72953]
    ⟨p2, p2, p673, p3533, p72953⟩ (by decide +kernel)

theorem p693903993859 : Nat.Prime 693903993859 :=
  certified 693903993859 2 40 [2, 3, 3, 53, 11833, 61469]
    ⟨p2, p3, p3, p53, p11833, p61469⟩ (by decide +kernel)

theorem p693943979081 : Nat.Prime 693943979081 :=
  certified 693943979081 6 40 [2, 2, 2, 5, 11, 19, 97, 113, 7573]
    ⟨p2, p2, p2, p5, p11, p19, p97, p113, p7573⟩ (by decide +kernel)

theorem p693983965237 : Nat.Prime 693983965237 :=
  certified 693983965237 2 40 [2, 2, 3, 91183, 634241]
    ⟨p2, p2, p3, p91183, p634241⟩ (by decide +kernel)

theorem p694092936671 : Nat.Prime 694092936671 :=
  certified 694092936671 7 40 [2, 5, 7, 647, 1327, 11549]
    ⟨p2, p5, p7, p647, p1327, p11549⟩ (by decide +kernel)

theorem p694106430019 : Nat.Prime 694106430019 :=
  certified 694106430019 2 40 [2, 3, 79, 331, 839, 5273]
    ⟨p2, p3, p79, p331, p839, p5273⟩ (by decide +kernel)

theorem p694173915217 : Nat.Prime 694173915217 :=
  certified 694173915217 5 40 [2, 2, 2, 2, 3, 3, 3, 3, 37, 139, 104147]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p37, p139, p104147⟩ (by decide +kernel)

theorem p694253901917 : Nat.Prime 694253901917 :=
  certified 694253901917 2 40 [2, 2, 173563475479]
    ⟨p2, p2, p173563475479⟩ (by decide +kernel)

theorem p694307228833 : Nat.Prime 694307228833 :=
  certified 694307228833 5 40 [2, 2, 2, 2, 2, 3, 3, 7, 17, 19, 389, 2741]
    ⟨p2, p2, p2, p2, p2, p3, p3, p7, p17, p19, p389, p2741⟩ (by decide +kernel)

theorem p694324727377 : Nat.Prime 694324727377 :=
  certified 694324727377 5 40 [2, 2, 2, 2, 3, 7, 19, 2741, 39679]
    ⟨p2, p2, p2, p2, p3, p7, p19, p2741, p39679⟩ (by decide +kernel)

theorem p694337226307 : Nat.Prime 694337226307 :=
  certified 694337226307 5 40 [2, 3, 79, 32363, 45263]
    ⟨p2, p3, p79, p32363, p45263⟩ (by decide +kernel)

theorem p694357224793 : Nat.Prime 694357224793 :=
  certified 694357224793 5 40 [2, 2, 2, 3, 7, 7, 11, 773, 69439]
    ⟨p2, p2, p2, p3, p7, p7, p11, p773, p69439⟩ (by decide +kernel)

theorem p694387223357 : Nat.Prime 694387223357 :=
  certified 694387223357 2 40 [2, 2, 2341, 74154979]
    ⟨p2, p2, p2341, p74154979⟩ (by decide +kernel)

theorem p694467221957 : Nat.Prime 694467221957 :=
  certified 694467221957 2 40 [2, 2, 173616805489]
    ⟨p2, p2, p173616805489⟩ (by decide +kernel)

theorem p694537225309 : Nat.Prime 694537225309 :=
  certified 694537225309 2 40 [2, 2, 3, 3, 277, 69648739]
    ⟨p2, p2, p3, p3, p277, p69648739⟩ (by decide +kernel)

theorem p694561393807 : Nat.Prime 694561393807 :=
  certified 694561393807 3 40 [2, 3, 7, 337, 2473, 19843]
    ⟨p2, p3, p7, p337, p2473, p19843⟩ (by decide +kernel)

theorem p694603898039 : Nat.Prime 694603898039 :=
  certified 694603898039 7 40 [2, 467, 479, 1552583]
    ⟨p2, p467, p479, p1552583⟩ (by decide +kernel)

theorem p694657238281 : Nat.Prime 694657238281 :=
  certified 694657238281 7 40 [2, 2, 2, 3, 5, 47, 1039, 118543]
    ⟨p2, p2, p2, p3, p5, p47, p1039, p118543⟩ (by decide +kernel)

theorem p694667239919 : Nat.Prime 694667239919 :=
  certified 694667239919 7 40 [2, 3947, 87999397]
    ⟨p2, p3947, p87999397⟩ (by decide +kernel)

theorem p694683909289 : Nat.Prime 694683909289 :=
  certified 694683909289 7 40 [2, 2, 2, 3, 3, 61, 107, 181, 8167]
    ⟨p2, p2, p2, p3, p3, p61, p107, p181, p8167⟩ (by decide +kernel)

theorem p694737253073 : Nat.Prime 694737253073 :=
  certified 694737253073 3 40 [2, 2, 2, 2, 43, 149, 2423, 2797]
    ⟨p2, p2, p2, p2, p43, p149, p2423, p2797⟩ (by decide +kernel)

theorem p694827274961 : Nat.Prime 694827274961 :=
  certified 694827274961 3 40 [2, 2, 2, 2, 5, 7, 13, 23, 229, 18121]
    ⟨p2, p2, p2, p2, p5, p7, p13, p23, p229, p18121⟩ (by decide +kernel)

theorem p694835409293 : Nat.Prime 694835409293 :=
  certified 694835409293 2 40 [2, 2, 967, 179636869]
    ⟨p2, p2, p967, p179636869⟩ (by decide +kernel)

theorem p694883958401 : Nat.Prime 694883958401 :=
  certified 694883958401 3 40 [2, 2, 2, 2, 2, 2, 2, 5, 5, 521, 416797]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p5, p521, p416797⟩ (by decide +kernel)

theorem p694917302627 : Nat.Prime 694917302627 :=
  certified 694917302627 2 40 [2, 83, 4186248811]
    ⟨p2, p83, p4186248811⟩ (by decide +kernel)

theorem p694943978681 : Nat.Prime 694943978681 :=
  certified 694943978681 3 40 [2, 2, 2, 5, 7, 11909, 208409]
    ⟨p2, p2, p2, p5, p7, p11909, p208409⟩ (by decide +kernel)

theorem p694998098603 : Nat.Prime 694998098603 :=
  certified 694998098603 2 40 [2, 281, 10723, 115327]
    ⟨p2, p281, p10723, p115327⟩ (by decide +kernel)

theorem p695074865227 : Nat.Prime 695074865227 :=
  certified 695074865227 2 40 [2, 3, 7, 17, 31, 113, 277903]
    ⟨p2, p3, p7, p17, p31, p113, p277903⟩ (by decide +kernel)

theorem p695084036027 : Nat.Prime 695084036027 :=
  certified 695084036027 2 40 [2, 439, 791667467]
    ⟨p2, p439, p791667467⟩ (by decide +kernel)

theorem p695117385143 : Nat.Prime 695117385143 :=
  certified 695117385143 5 40 [2, 1787, 194492833]
    ⟨p2, p1787, p194492833⟩ (by decide +kernel)

theorem p695154070057 : Nat.Prime 695154070057 :=
  certified 695154070057 5 40 [2, 2, 2, 3, 138959, 208441]
    ⟨p2, p2, p2, p3, p138959, p208441⟩ (by decide +kernel)

theorem p695224107593 : Nat.Prime 695224107593 :=
  certified 695224107593 3 40 [2, 2, 2, 7, 149, 1399, 59557]
    ⟨p2, p2, p2, p7, p149, p1399, p59557⟩ (by decide +kernel)

theorem p695344180121 : Nat.Prime 695344180121 :=
  certified 695344180121 3 40 [2, 2, 2, 5, 61, 1367, 208469]
    ⟨p2, p2, p2, p5, p61, p1367, p208469⟩ (by decide +kernel)

theorem p695384206607 : Nat.Prime 695384206607 :=
  certified 695384206607 5 40 [2, 373, 443, 2104177]
    ⟨p2, p373, p443, p2104177⟩ (by decide +kernel)

theorem p695746999063 : Nat.Prime 695746999063 :=
  certified 695746999063 6 40 [2, 3, 3, 59, 317, 2066653]
    ⟨p2, p3, p3, p59, p317, p2066653⟩ (by decide +kernel)

theorem p695784534761 : Nat.Prime 695784534761 :=
  certified 695784534761 3 40 [2, 2, 2, 5, 7, 179, 233, 59581]
    ⟨p2, p2, p2, p5, p7, p179, p233, p59581⟩ (by decide +kernel)

theorem p695794544429 : Nat.Prime 695794544429 :=
  certified 695794544429 2 40 [2, 2, 167413, 1039039]
    ⟨p2, p2, p167413, p1039039⟩ (by decide +kernel)

theorem p695804554177 : Nat.Prime 695804554177 :=
  certified 695804554177 5 40 [2, 2, 2, 2, 2, 2, 3, 569, 733, 8689]
    ⟨p2, p2, p2, p2, p2, p2, p3, p569, p733, p8689⟩ (by decide +kernel)

theorem p695857940233 : Nat.Prime 695857940233 :=
  certified 695857940233 10 40 [2, 2, 2, 3, 7, 13, 9931, 32083]
    ⟨p2, p2, p2, p3, p7, p13, p9931, p32083⟩ (by decide +kernel)

theorem p695924676833 : Nat.Prime 695924676833 :=
  certified 695924676833 3 40 [2, 2, 2, 2, 2, 7, 11, 17, 3067, 5417]
    ⟨p2, p2, p2, p2, p2, p7, p11, p17, p3067, p5417⟩ (by decide +kernel)

theorem p695988079027 : Nat.Prime 695988079027 :=
  certified 695988079027 2 40 [2, 3, 23, 1123, 4490999]
    ⟨p2, p3, p23, p1123, p4490999⟩ (by decide +kernel)

theorem p696010032929 : Nat.Prime 696010032929 :=
  certified 696010032929 3 40 [2, 2, 2, 2, 2, 7, 3107187647]
    ⟨p2, p2, p2, p2, p2, p7, p3107187647⟩ (by decide +kernel)

theorem p696054821389 : Nat.Prime 696054821389 :=
  certified 696054821389 2 40 [2, 2, 3, 181, 3389, 94561]
    ⟨p2, p2, p3, p181, p3389, p94561⟩ (by decide +kernel)

theorem p696250895467 : Nat.Prime 696250895467 :=
  certified 696250895467 2 40 [2, 3, 7, 61, 13679, 19867]
    ⟨p2, p3, p7, p61, p13679, p19867⟩ (by decide +kernel)

theorem p696267261611 : Nat.Prime 696267261611 :=
  certified 696267261611 2 40 [2, 5, 139, 500911699]
    ⟨p2, p5, p139, p500911699⟩ (by decide +kernel)

theorem p696286142663 : Nat.Prime 696286142663 :=
  certified 696286142663 5 40 [2, 11, 1871, 16915751]
    ⟨p2, p11, p1871, p16915751⟩ (by decide +kernel)

theorem p696297623579 : Nat.Prime 696297623579 :=
  certified 696297623579 2 40 [2, 29, 827, 1009, 14387]
    ⟨p2, p29, p827, p1009, p14387⟩ (by decide +kernel)

theorem p696428637077 : Nat.Prime 696428637077 :=
  certified 696428637077 2 40 [2, 2, 88003, 1978423]
    ⟨p2, p2, p88003, p1978423⟩ (by decide +kernel)

theorem p696505415737 : Nat.Prime 696505415737 :=
  certified 696505415737 11 40 [2, 2, 2, 3, 13, 17, 4091, 32099]
    ⟨p2, p2, p2, p3, p13, p17, p4091, p32099⟩ (by decide +kernel)

theorem p696508753819 : Nat.Prime 696508753819 :=
  certified 696508753819 2 40 [2, 3, 37, 1571, 1997089]
    ⟨p2, p3, p37, p1571, p1997089⟩ (by decide +kernel)

theorem p696555490781 : Nat.Prime 696555490781 :=
  certified 696555490781 2 40 [2, 2, 5, 37967, 917317]
    ⟨p2, p2, p5, p37967, p917317⟩ (by decide +kernel)

theorem p696575521319 : Nat.Prime 696575521319 :=
  certified 696575521319 13 40 [2, 1571, 221698129]
    ⟨p2, p1571, p221698129⟩ (by decide +kernel)

theorem p696605567629 : Nat.Prime 696605567629 :=
  certified 696605567629 2 40 [2, 2, 3, 53, 101, 10844473]
    ⟨p2, p2, p3, p53, p101, p10844473⟩ (by decide +kernel)

theorem p696628937353 : Nat.Prime 696628937353 :=
  certified 696628937353 5 40 [2, 2, 2, 3, 1213, 3571, 6701]
    ⟨p2, p2, p2, p3, p1213, p3571, p6701⟩ (by decide +kernel)

theorem p696739114679 : Nat.Prime 696739114679 :=
  certified 696739114679 11 40 [2, 23, 503, 30112331]
    ⟨p2, p23, p503, p30112331⟩ (by decide +kernel)

theorem p696825927043 : Nat.Prime 696825927043 :=
  certified 696825927043 26 40 [2, 3, 7, 16591093501]
    ⟨p2, p3, p7, p16591093501⟩ (by decide +kernel)

theorem p696845961527 : Nat.Prime 696845961527 :=
  certified 696845961527 7 40 [2, 11, 13, 433, 5627077]
    ⟨p2, p11, p13, p433, p5627077⟩ (by decide +kernel)

theorem p696906066419 : Nat.Prime 696906066419 :=
  certified 696906066419 2 40 [2, 33037, 10547357]
    ⟨p2, p33037, p10547357⟩ (by decide +kernel)

theorem p696909405553 : Nat.Prime 696909405553 :=
  certified 696909405553 15 40 [2, 2, 2, 2, 3, 241, 433, 139133]
    ⟨p2, p2, p2, p2, p3, p241, p433, p139133⟩ (by decide +kernel)

theorem p696986210447 : Nat.Prime 696986210447 :=
  certified 696986210447 5 40 [2, 35053, 9941891]
    ⟨p2, p35053, p9941891⟩ (by decide +kernel)

theorem p697156531679 : Nat.Prime 697156531679 :=
  certified 697156531679 11 40 [2, 2267, 153761917]
    ⟨p2, p2267, p153761917⟩ (by decide +kernel)

theorem p697209970073 : Nat.Prime 697209970073 :=
  certified 697209970073 5 40 [2, 2, 2, 7, 11, 131, 2711, 3187]
    ⟨p2, p2, p2, p7, p11, p131, p2711, p3187⟩ (by decide +kernel)

theorem p697226669977 : Nat.Prime 697226669977 :=
  certified 697226669977 5 40 [2, 2, 2, 3, 17, 41, 149, 467, 599]
    ⟨p2, p2, p2, p3, p17, p41, p149, p467, p599⟩ (by decide +kernel)

theorem p697256729207 : Nat.Prime 697256729207 :=
  certified 697256729207 5 40 [2, 17, 20507550859]
    ⟨p2, p17, p20507550859⟩ (by decide +kernel)

theorem p697280110993 : Nat.Prime 697280110993 :=
  certified 697280110993 10 40 [2, 2, 2, 2, 3, 3, 3, 3, 313, 1718929]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p313, p1718929⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
