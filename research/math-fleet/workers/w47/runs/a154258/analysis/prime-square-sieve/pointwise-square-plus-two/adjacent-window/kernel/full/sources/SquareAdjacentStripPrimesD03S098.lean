import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S011
import SquareAdjacentStripPrimesD01S013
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
import SquareAdjacentStripPrimesD02S020
import SquareAdjacentStripPrimesD02S021
import SquareAdjacentStripPrimesD02S022
import SquareAdjacentStripPrimesD02S024
import SquareAdjacentStripPrimesD02S025
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S028
import SquareAdjacentStripPrimesD02S031
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S033
import SquareAdjacentStripPrimesD02S034
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S036
import SquareAdjacentStripPrimesD02S037
import SquareAdjacentStripPrimesD02S038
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
import SquareAdjacentStripPrimesD02S051
import SquareAdjacentStripPrimesD02S052
import SquareAdjacentStripPrimesD02S053
import SquareAdjacentStripPrimesD02S054
import SquareAdjacentStripPrimesD02S055
import SquareAdjacentStripPrimesD02S056
import SquareAdjacentStripPrimesD02S057
import SquareAdjacentStripPrimesD02S058
import SquareAdjacentStripPrimesD02S059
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
import SquareAdjacentStripPrimesD02S071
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
import SquareAdjacentStripPrimesD02S084
import SquareAdjacentStripPrimesD02S085
import SquareAdjacentStripPrimesD02S086
import SquareAdjacentStripPrimesD02S087
import SquareAdjacentStripPrimesD02S088
import SquareAdjacentStripPrimesD02S089
import SquareAdjacentStripPrimesD02S093
import SquareAdjacentStripPrimesD02S096

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p24379387313 : Nat.Prime 24379387313 :=
  certified 24379387313 3 35 [2, 2, 2, 2, 7, 19, 29, 587, 673]
    ⟨p2, p2, p2, p2, p7, p19, p29, p587, p673⟩ (by decide +kernel)

theorem p24391749827 : Nat.Prime 24391749827 :=
  certified 24391749827 2 35 [2, 23, 530255431]
    ⟨p2, p23, p530255431⟩ (by decide +kernel)

theorem p24403751011 : Nat.Prime 24403751011 :=
  certified 24403751011 12 35 [2, 3, 3, 3, 5, 90384263]
    ⟨p2, p3, p3, p3, p5, p90384263⟩ (by decide +kernel)

theorem p24407500421 : Nat.Prime 24407500421 :=
  certified 24407500421 2 35 [2, 2, 5, 101, 12082921]
    ⟨p2, p2, p5, p101, p12082921⟩ (by decide +kernel)

theorem p24411319663 : Nat.Prime 24411319663 :=
  certified 24411319663 3 35 [2, 3, 19, 173, 641, 1931]
    ⟨p2, p3, p19, p173, p641, p1931⟩ (by decide +kernel)

theorem p24416875069 : Nat.Prime 24416875069 :=
  certified 24416875069 7 35 [2, 2, 3, 53, 1933, 19861]
    ⟨p2, p2, p3, p53, p1933, p19861⟩ (by decide +kernel)

theorem p24421862851 : Nat.Prime 24421862851 :=
  certified 24421862851 7 35 [2, 3, 5, 5, 7, 11, 877, 2411]
    ⟨p2, p3, p5, p5, p7, p11, p877, p2411⟩ (by decide +kernel)

theorem p24422824813 : Nat.Prime 24422824813 :=
  certified 24422824813 2 35 [2, 2, 3, 73, 103, 270679]
    ⟨p2, p2, p3, p73, p103, p270679⟩ (by decide +kernel)

theorem p24437644489 : Nat.Prime 24437644489 :=
  certified 24437644489 13 35 [2, 2, 2, 3, 3, 3, 79, 139, 10303]
    ⟨p2, p2, p2, p3, p3, p3, p79, p139, p10303⟩ (by decide +kernel)

theorem p24438756197 : Nat.Prime 24438756197 :=
  certified 24438756197 2 35 [2, 2, 1259, 4852811]
    ⟨p2, p2, p1259, p4852811⟩ (by decide +kernel)

theorem p24441057323 : Nat.Prime 24441057323 :=
  certified 24441057323 2 35 [2, 11, 19, 58471429]
    ⟨p2, p11, p19, p58471429⟩ (by decide +kernel)

theorem p24444384397 : Nat.Prime 24444384397 :=
  certified 24444384397 2 35 [2, 2, 3, 2037032033]
    ⟨p2, p2, p3, p2037032033⟩ (by decide +kernel)

theorem p24448762319 : Nat.Prime 24448762319 :=
  certified 24448762319 7 35 [2, 23, 23, 59, 359, 1091]
    ⟨p2, p23, p23, p59, p359, p1091⟩ (by decide +kernel)

theorem p24462844097 : Nat.Prime 24462844097 :=
  certified 24462844097 3 35 [2, 2, 2, 2, 2, 2, 1427, 267857]
    ⟨p2, p2, p2, p2, p2, p2, p1427, p267857⟩ (by decide +kernel)

theorem p24465308113 : Nat.Prime 24465308113 :=
  certified 24465308113 5 35 [2, 2, 2, 2, 3, 3, 7, 41, 109, 5431]
    ⟨p2, p2, p2, p2, p3, p3, p7, p41, p109, p5431⟩ (by decide +kernel)

theorem p24466444273 : Nat.Prime 24466444273 :=
  certified 24466444273 5 35 [2, 2, 2, 2, 3, 3, 53, 229, 13999]
    ⟨p2, p2, p2, p2, p3, p3, p53, p229, p13999⟩ (by decide +kernel)

theorem p24466903033 : Nat.Prime 24466903033 :=
  certified 24466903033 7 35 [2, 2, 2, 3, 11, 13, 547, 13033]
    ⟨p2, p2, p2, p3, p11, p13, p547, p13033⟩ (by decide +kernel)

theorem p24472534153 : Nat.Prime 24472534153 :=
  certified 24472534153 5 35 [2, 2, 2, 3, 11, 23, 29, 47, 2957]
    ⟨p2, p2, p2, p3, p11, p23, p29, p47, p2957⟩ (by decide +kernel)

theorem p24488181161 : Nat.Prime 24488181161 :=
  certified 24488181161 3 35 [2, 2, 2, 5, 19, 29, 71, 15649]
    ⟨p2, p2, p2, p5, p19, p29, p71, p15649⟩ (by decide +kernel)

theorem p24495693113 : Nat.Prime 24495693113 :=
  certified 24495693113 3 35 [2, 2, 2, 11, 139, 563, 3557]
    ⟨p2, p2, p2, p11, p139, p563, p3557⟩ (by decide +kernel)

theorem p24504454049 : Nat.Prime 24504454049 :=
  certified 24504454049 3 35 [2, 2, 2, 2, 2, 2749, 278561]
    ⟨p2, p2, p2, p2, p2, p2749, p278561⟩ (by decide +kernel)

theorem p24504458519 : Nat.Prime 24504458519 :=
  certified 24504458519 7 35 [2, 57251, 214009]
    ⟨p2, p57251, p214009⟩ (by decide +kernel)

theorem p24516356927 : Nat.Prime 24516356927 :=
  certified 24516356927 5 35 [2, 23, 532964281]
    ⟨p2, p23, p532964281⟩ (by decide +kernel)

theorem p24520114741 : Nat.Prime 24520114741 :=
  certified 24520114741 17 35 [2, 2, 3, 5, 11, 37151689]
    ⟨p2, p2, p3, p5, p11, p37151689⟩ (by decide +kernel)

theorem p24521367553 : Nat.Prime 24521367553 :=
  certified 24521367553 13 35 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 61, 1487]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p11, p61, p1487⟩ (by decide +kernel)

theorem p24523873189 : Nat.Prime 24523873189 :=
  certified 24523873189 2 35 [2, 2, 3, 23, 61, 1456633]
    ⟨p2, p2, p3, p23, p61, p1456633⟩ (by decide +kernel)

theorem p24524816803 : Nat.Prime 24524816803 :=
  certified 24524816803 7 35 [2, 3, 29, 131, 263, 4091]
    ⟨p2, p3, p29, p131, p263, p4091⟩ (by decide +kernel)

theorem p24529511137 : Nat.Prime 24529511137 :=
  certified 24529511137 7 35 [2, 2, 2, 2, 2, 3, 13, 251, 78307]
    ⟨p2, p2, p2, p2, p2, p3, p13, p251, p78307⟩ (by decide +kernel)

theorem p24530711921 : Nat.Prime 24530711921 :=
  certified 24530711921 6 35 [2, 2, 2, 2, 5, 11, 13, 251, 8543]
    ⟨p2, p2, p2, p2, p5, p11, p13, p251, p8543⟩ (by decide +kernel)

theorem p24547682317 : Nat.Prime 24547682317 :=
  certified 24547682317 2 35 [2, 2, 3, 29, 70539317]
    ⟨p2, p2, p3, p29, p70539317⟩ (by decide +kernel)

theorem p24548309029 : Nat.Prime 24548309029 :=
  certified 24548309029 2 35 [2, 2, 3, 3, 251, 823, 3301]
    ⟨p2, p2, p3, p3, p251, p823, p3301⟩ (by decide +kernel)

theorem p24549558301 : Nat.Prime 24549558301 :=
  certified 24549558301 2 35 [2, 2, 3, 3, 3, 5, 5, 23, 395323]
    ⟨p2, p2, p3, p3, p3, p5, p5, p23, p395323⟩ (by decide +kernel)

theorem p24552069473 : Nat.Prime 24552069473 :=
  certified 24552069473 5 35 [2, 2, 2, 2, 2, 7, 1399, 78347]
    ⟨p2, p2, p2, p2, p2, p7, p1399, p78347⟩ (by decide +kernel)

theorem p24557766971 : Nat.Prime 24557766971 :=
  certified 24557766971 2 35 [2, 5, 11, 131, 1704217]
    ⟨p2, p5, p11, p131, p1704217⟩ (by decide +kernel)

theorem p24560844941 : Nat.Prime 24560844941 :=
  certified 24560844941 2 35 [2, 2, 5, 37, 1601, 20731]
    ⟨p2, p2, p5, p37, p1601, p20731⟩ (by decide +kernel)

theorem p24565026203 : Nat.Prime 24565026203 :=
  certified 24565026203 2 35 [2, 11311, 1085891]
    ⟨p2, p11311, p1085891⟩ (by decide +kernel)

theorem p24565233263 : Nat.Prime 24565233263 :=
  certified 24565233263 5 35 [2, 61, 1187, 169633]
    ⟨p2, p61, p1187, p169633⟩ (by decide +kernel)

theorem p24569559293 : Nat.Prime 24569559293 :=
  certified 24569559293 2 35 [2, 2, 467, 13152869]
    ⟨p2, p2, p467, p13152869⟩ (by decide +kernel)

theorem p24570338797 : Nat.Prime 24570338797 :=
  certified 24570338797 2 35 [2, 2, 3, 3, 3, 3, 41, 251, 7369]
    ⟨p2, p2, p3, p3, p3, p3, p41, p251, p7369⟩ (by decide +kernel)

theorem p24580281937 : Nat.Prime 24580281937 :=
  certified 24580281937 10 35 [2, 2, 2, 2, 3, 7, 3733, 19597]
    ⟨p2, p2, p2, p2, p3, p7, p3733, p19597⟩ (by decide +kernel)

theorem p24591568411 : Nat.Prime 24591568411 :=
  certified 24591568411 10 35 [2, 3, 3, 3, 3, 3, 3, 3, 5, 1124443]
    ⟨p2, p3, p3, p3, p3, p3, p3, p3, p5, p1124443⟩ (by decide +kernel)

theorem p24596589877 : Nat.Prime 24596589877 :=
  certified 24596589877 2 35 [2, 2, 3, 17, 139, 211, 4111]
    ⟨p2, p2, p3, p17, p139, p211, p4111⟩ (by decide +kernel)

theorem p24609163171 : Nat.Prime 24609163171 :=
  certified 24609163171 2 35 [2, 3, 5, 197, 4163987]
    ⟨p2, p3, p5, p197, p4163987⟩ (by decide +kernel)

theorem p24611473027 : Nat.Prime 24611473027 :=
  certified 24611473027 2 35 [2, 3, 3, 3, 3, 3, 3, 7, 2411471]
    ⟨p2, p3, p3, p3, p3, p3, p3, p7, p2411471⟩ (by decide +kernel)

theorem p24616795607 : Nat.Prime 24616795607 :=
  certified 24616795607 5 35 [2, 13, 97, 1399, 6977]
    ⟨p2, p13, p97, p1399, p6977⟩ (by decide +kernel)

theorem p24617325097 : Nat.Prime 24617325097 :=
  certified 24617325097 10 35 [2, 2, 2, 3, 3, 7, 13, 53, 70891]
    ⟨p2, p2, p2, p3, p3, p7, p13, p53, p70891⟩ (by decide +kernel)

theorem p24621689549 : Nat.Prime 24621689549 :=
  certified 24621689549 2 35 [2, 2, 59, 104329193]
    ⟨p2, p2, p59, p104329193⟩ (by decide +kernel)

theorem p24631105241 : Nat.Prime 24631105241 :=
  certified 24631105241 3 35 [2, 2, 2, 5, 7, 19, 59, 97, 809]
    ⟨p2, p2, p2, p5, p7, p19, p59, p97, p809⟩ (by decide +kernel)

theorem p24638638103 : Nat.Prime 24638638103 :=
  certified 24638638103 7 35 [2, 13, 13, 7583, 9613]
    ⟨p2, p13, p13, p7583, p9613⟩ (by decide +kernel)

theorem p24639894821 : Nat.Prime 24639894821 :=
  certified 24639894821 2 35 [2, 2, 5, 1637, 752593]
    ⟨p2, p2, p5, p1637, p752593⟩ (by decide +kernel)

theorem p24641723011 : Nat.Prime 24641723011 :=
  certified 24641723011 2 35 [2, 3, 5, 19, 53, 815681]
    ⟨p2, p3, p5, p19, p53, p815681⟩ (by decide +kernel)

theorem p24651198023 : Nat.Prime 24651198023 :=
  certified 24651198023 5 35 [2, 11, 227, 4936163]
    ⟨p2, p11, p227, p4936163⟩ (by decide +kernel)

theorem p24653082143 : Nat.Prime 24653082143 :=
  certified 24653082143 5 35 [2, 13, 73, 97, 359, 373]
    ⟨p2, p13, p73, p97, p359, p373⟩ (by decide +kernel)

theorem p24654966341 : Nat.Prime 24654966341 :=
  certified 24654966341 2 35 [2, 2, 5, 27611, 44647]
    ⟨p2, p2, p5, p27611, p44647⟩ (by decide +kernel)

theorem p24660619349 : Nat.Prime 24660619349 :=
  certified 24660619349 2 35 [2, 2, 101, 6577, 9281]
    ⟨p2, p2, p101, p6577, p9281⟩ (by decide +kernel)

theorem p24666901187 : Nat.Prime 24666901187 :=
  certified 24666901187 2 35 [2, 12333450593]
    ⟨p2, p12333450593⟩ (by decide +kernel)

theorem p24668157659 : Nat.Prime 24668157659 :=
  certified 24668157659 2 35 [2, 20543, 600403]
    ⟨p2, p20543, p600403⟩ (by decide +kernel)

theorem p24674440537 : Nat.Prime 24674440537 :=
  certified 24674440537 7 35 [2, 2, 2, 3, 3, 3, 107, 367, 2909]
    ⟨p2, p2, p2, p3, p3, p3, p107, p367, p2909⟩ (by decide +kernel)

theorem p24681352589 : Nat.Prime 24681352589 :=
  certified 24681352589 2 35 [2, 2, 6170338147]
    ⟨p2, p2, p6170338147⟩ (by decide +kernel)

theorem p24683237861 : Nat.Prime 24683237861 :=
  certified 24683237861 2 35 [2, 2, 5, 1759, 701627]
    ⟨p2, p2, p5, p1759, p701627⟩ (by decide +kernel)

theorem p24688894067 : Nat.Prime 24688894067 :=
  certified 24688894067 2 35 [2, 389, 31733797]
    ⟨p2, p389, p31733797⟩ (by decide +kernel)

theorem p24705834991 : Nat.Prime 24705834991 :=
  certified 24705834991 3 35 [2, 3, 5, 37, 53, 419953]
    ⟨p2, p3, p5, p37, p53, p419953⟩ (by decide +kernel)

theorem p24708669899 : Nat.Prime 24708669899 :=
  certified 24708669899 2 35 [2, 11, 179, 479, 13099]
    ⟨p2, p11, p179, p479, p13099⟩ (by decide +kernel)

theorem p24717178753 : Nat.Prime 24717178753 :=
  certified 24717178753 5 35 [2, 2, 2, 2, 2, 2, 2, 3, 7, 823, 11173]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7, p823, p11173⟩ (by decide +kernel)

theorem p24717813937 : Nat.Prime 24717813937 :=
  certified 24717813937 7 35 [2, 2, 2, 2, 3, 6551, 78607]
    ⟨p2, p2, p2, p2, p3, p6551, p78607⟩ (by decide +kernel)

theorem p24721587349 : Nat.Prime 24721587349 :=
  certified 24721587349 2 35 [2, 2, 3, 43, 47910053]
    ⟨p2, p2, p3, p43, p47910053⟩ (by decide +kernel)

theorem p24726619007 : Nat.Prime 24726619007 :=
  certified 24726619007 5 35 [2, 97, 613, 207923]
    ⟨p2, p97, p613, p207923⟩ (by decide +kernel)

theorem p24729878687 : Nat.Prime 24729878687 :=
  certified 24729878687 5 35 [2, 12364939343]
    ⟨p2, p12364939343⟩ (by decide +kernel)

theorem p24734846291 : Nat.Prime 24734846291 :=
  certified 24734846291 10 35 [2, 5, 7, 11, 199, 337, 479]
    ⟨p2, p5, p7, p11, p199, p337, p479⟩ (by decide +kernel)

theorem p24736683821 : Nat.Prime 24736683821 :=
  certified 24736683821 2 35 [2, 2, 5, 79, 15656129]
    ⟨p2, p2, p5, p79, p15656129⟩ (by decide +kernel)

theorem p24740720833 : Nat.Prime 24740720833 :=
  certified 24740720833 5 35 [2, 2, 2, 2, 2, 2, 3, 73, 101, 17477]
    ⟨p2, p2, p2, p2, p2, p2, p3, p73, p101, p17477⟩ (by decide +kernel)

theorem p24741456973 : Nat.Prime 24741456973 :=
  certified 24741456973 6 35 [2, 2, 3, 30271, 68111]
    ⟨p2, p2, p3, p30271, p68111⟩ (by decide +kernel)

theorem p24745492027 : Nat.Prime 24745492027 :=
  certified 24745492027 3 35 [2, 3, 3, 17, 41, 1972381]
    ⟨p2, p3, p3, p17, p41, p1972381⟩ (by decide +kernel)

theorem p24749603293 : Nat.Prime 24749603293 :=
  certified 24749603293 2 35 [2, 2, 3, 2062466941]
    ⟨p2, p2, p3, p2062466941⟩ (by decide +kernel)

theorem p24758707723 : Nat.Prime 24758707723 :=
  certified 24758707723 5 35 [2, 3, 7, 191, 421, 7331]
    ⟨p2, p3, p7, p191, p421, p7331⟩ (by decide +kernel)

theorem p24759337181 : Nat.Prime 24759337181 :=
  certified 24759337181 2 35 [2, 2, 5, 1237966859]
    ⟨p2, p2, p5, p1237966859⟩ (by decide +kernel)

theorem p24761277857 : Nat.Prime 24761277857 :=
  certified 24761277857 3 35 [2, 2, 2, 2, 2, 7, 2389, 46271]
    ⟨p2, p2, p2, p2, p2, p7, p2389, p46271⟩ (by decide +kernel)

theorem p24762883303 : Nat.Prime 24762883303 :=
  certified 24762883303 3 35 [2, 3, 3, 3, 461, 619, 1607]
    ⟨p2, p3, p3, p3, p461, p619, p1607⟩ (by decide +kernel)

theorem p24763113757 : Nat.Prime 24763113757 :=
  certified 24763113757 2 35 [2, 2, 3, 3, 439, 1566889]
    ⟨p2, p2, p3, p3, p439, p1566889⟩ (by decide +kernel)

theorem p24772556447 : Nat.Prime 24772556447 :=
  certified 24772556447 5 35 [2, 11, 1126025293]
    ⟨p2, p11, p1126025293⟩ (by decide +kernel)

theorem p24799004519 : Nat.Prime 24799004519 :=
  certified 24799004519 7 35 [2, 47, 131, 151, 13337]
    ⟨p2, p47, p131, p151, p13337⟩ (by decide +kernel)

theorem p24799203893 : Nat.Prime 24799203893 :=
  certified 24799203893 2 35 [2, 2, 47, 211, 625169]
    ⟨p2, p2, p47, p211, p625169⟩ (by decide +kernel)

theorem p24800895277 : Nat.Prime 24800895277 :=
  certified 24800895277 2 35 [2, 2, 3, 107, 3797, 5087]
    ⟨p2, p2, p3, p107, p3797, p5087⟩ (by decide +kernel)

theorem p24802558373 : Nat.Prime 24802558373 :=
  certified 24802558373 2 35 [2, 2, 12899, 480707]
    ⟨p2, p2, p12899, p480707⟩ (by decide +kernel)

theorem p24804580861 : Nat.Prime 24804580861 :=
  certified 24804580861 10 35 [2, 2, 3, 3, 3, 5, 359, 127951]
    ⟨p2, p2, p3, p3, p3, p5, p359, p127951⟩ (by decide +kernel)

theorem p24805055441 : Nat.Prime 24805055441 :=
  certified 24805055441 6 35 [2, 2, 2, 2, 5, 11, 73, 386131]
    ⟨p2, p2, p2, p2, p5, p11, p73, p386131⟩ (by decide +kernel)

theorem p24813495527 : Nat.Prime 24813495527 :=
  certified 24813495527 5 35 [2, 863, 14376301]
    ⟨p2, p863, p14376301⟩ (by decide +kernel)

theorem p24819796829 : Nat.Prime 24819796829 :=
  certified 24819796829 2 35 [2, 2, 739, 8396413]
    ⟨p2, p2, p739, p8396413⟩ (by decide +kernel)

theorem p24837253979 : Nat.Prime 24837253979 :=
  certified 24837253979 2 35 [2, 61, 3061, 66509]
    ⟨p2, p61, p3061, p66509⟩ (by decide +kernel)

theorem p24844654427 : Nat.Prime 24844654427 :=
  certified 24844654427 2 35 [2, 97, 773, 165673]
    ⟨p2, p97, p773, p165673⟩ (by decide +kernel)

theorem p24845798249 : Nat.Prime 24845798249 :=
  certified 24845798249 3 35 [2, 2, 2, 17, 19, 61, 157627]
    ⟨p2, p2, p2, p17, p19, p61, p157627⟩ (by decide +kernel)

theorem p24846680959 : Nat.Prime 24846680959 :=
  certified 24846680959 6 35 [2, 3, 11, 29, 1433, 9059]
    ⟨p2, p3, p11, p29, p1433, p9059⟩ (by decide +kernel)

theorem p24848390431 : Nat.Prime 24848390431 :=
  certified 24848390431 3 35 [2, 3, 3, 5, 71, 73, 53269]
    ⟨p2, p3, p3, p5, p71, p73, p53269⟩ (by decide +kernel)

theorem p24852682373 : Nat.Prime 24852682373 :=
  certified 24852682373 2 35 [2, 2, 7, 47, 163, 115859]
    ⟨p2, p2, p7, p47, p163, p115859⟩ (by decide +kernel)

theorem p24859513541 : Nat.Prime 24859513541 :=
  certified 24859513541 2 35 [2, 2, 5, 47, 151, 175141]
    ⟨p2, p2, p5, p47, p151, p175141⟩ (by decide +kernel)

theorem p24862667021 : Nat.Prime 24862667021 :=
  certified 24862667021 2 35 [2, 2, 5, 101, 337, 36523]
    ⟨p2, p2, p5, p101, p337, p36523⟩ (by decide +kernel)

theorem p24866060993 : Nat.Prime 24866060993 :=
  certified 24866060993 3 35 [2, 2, 2, 2, 2, 2, 8779, 44257]
    ⟨p2, p2, p2, p2, p2, p2, p8779, p44257⟩ (by decide +kernel)

theorem p24873625999 : Nat.Prime 24873625999 :=
  certified 24873625999 3 35 [2, 3, 3, 13, 97, 1095851]
    ⟨p2, p3, p3, p13, p97, p1095851⟩ (by decide +kernel)

theorem p24879699281 : Nat.Prime 24879699281 :=
  certified 24879699281 3 35 [2, 2, 2, 2, 5, 15773, 19717]
    ⟨p2, p2, p2, p2, p5, p15773, p19717⟩ (by decide +kernel)

theorem p24881592077 : Nat.Prime 24881592077 :=
  certified 24881592077 2 35 [2, 2, 11, 761, 743089]
    ⟨p2, p2, p11, p761, p743089⟩ (by decide +kernel)

theorem p24887474303 : Nat.Prime 24887474303 :=
  certified 24887474303 5 35 [2, 61, 499, 408809]
    ⟨p2, p61, p499, p408809⟩ (by decide +kernel)

theorem p24888906781 : Nat.Prime 24888906781 :=
  certified 24888906781 2 35 [2, 2, 3, 5, 17, 1381, 17669]
    ⟨p2, p2, p3, p5, p17, p1381, p17669⟩ (by decide +kernel)

theorem p24891057341 : Nat.Prime 24891057341 :=
  certified 24891057341 3 35 [2, 2, 5, 1244552867]
    ⟨p2, p2, p5, p1244552867⟩ (by decide +kernel)

theorem p24891688433 : Nat.Prime 24891688433 :=
  certified 24891688433 3 35 [2, 2, 2, 2, 13, 37, 41, 78887]
    ⟨p2, p2, p2, p2, p13, p37, p41, p78887⟩ (by decide +kernel)

theorem p24897170491 : Nat.Prime 24897170491 :=
  certified 24897170491 2 35 [2, 3, 5, 73, 317, 35863]
    ⟨p2, p3, p5, p73, p317, p35863⟩ (by decide +kernel)

theorem p24898630829 : Nat.Prime 24898630829 :=
  certified 24898630829 3 35 [2, 2, 59, 105502673]
    ⟨p2, p2, p59, p105502673⟩ (by decide +kernel)

theorem p24900108923 : Nat.Prime 24900108923 :=
  certified 24900108923 5 35 [2, 13, 9619, 99563]
    ⟨p2, p13, p9619, p99563⟩ (by decide +kernel)

theorem p24902209301 : Nat.Prime 24902209301 :=
  certified 24902209301 3 35 [2, 2, 5, 5, 223, 487, 2293]
    ⟨p2, p2, p5, p5, p223, p487, p2293⟩ (by decide +kernel)

theorem p24904048703 : Nat.Prime 24904048703 :=
  certified 24904048703 5 35 [2, 13, 41, 131, 139, 1283]
    ⟨p2, p13, p41, p131, p139, p1283⟩ (by decide +kernel)

theorem p24904942957 : Nat.Prime 24904942957 :=
  certified 24904942957 2 35 [2, 2, 3, 3, 283, 2444537]
    ⟨p2, p2, p3, p3, p283, p2444537⟩ (by decide +kernel)

theorem p24907374551 : Nat.Prime 24907374551 :=
  certified 24907374551 11 35 [2, 5, 5, 19, 83, 315883]
    ⟨p2, p5, p5, p19, p83, p315883⟩ (by decide +kernel)

theorem p24909241043 : Nat.Prime 24909241043 :=
  certified 24909241043 2 35 [2, 7, 7, 7, 36310847]
    ⟨p2, p7, p7, p7, p36310847⟩ (by decide +kernel)

theorem p24921719951 : Nat.Prime 24921719951 :=
  certified 24921719951 7 35 [2, 5, 5, 31, 16078529]
    ⟨p2, p5, p5, p31, p16078529⟩ (by decide +kernel)

theorem p24925147103 : Nat.Prime 24925147103 :=
  certified 24925147103 5 35 [2, 467, 26686453]
    ⟨p2, p467, p26686453⟩ (by decide +kernel)

theorem p24928935827 : Nat.Prime 24928935827 :=
  certified 24928935827 2 35 [2, 19, 6823, 96149]
    ⟨p2, p19, p6823, p96149⟩ (by decide +kernel)

theorem p24942832393 : Nat.Prime 24942832393 :=
  certified 24942832393 5 35 [2, 2, 2, 3, 467, 1433, 1553]
    ⟨p2, p2, p2, p3, p467, p1433, p1553⟩ (by decide +kernel)

theorem p24943620173 : Nat.Prime 24943620173 :=
  certified 24943620173 2 35 [2, 2, 20747, 300569]
    ⟨p2, p2, p20747, p300569⟩ (by decide +kernel)

theorem p24947898587 : Nat.Prime 24947898587 :=
  certified 24947898587 2 35 [2, 13, 19, 50501819]
    ⟨p2, p13, p19, p50501819⟩ (by decide +kernel)

theorem p24952053961 : Nat.Prime 24952053961 :=
  certified 24952053961 11 35 [2, 2, 2, 3, 3, 5, 17, 157, 25969]
    ⟨p2, p2, p2, p3, p3, p5, p17, p157, p25969⟩ (by decide +kernel)

theorem p24955205441 : Nat.Prime 24955205441 :=
  certified 24955205441 3 35 [2, 2, 2, 2, 2, 2, 5, 11, 1481, 4787]
    ⟨p2, p2, p2, p2, p2, p2, p5, p11, p1481, p4787⟩ (by decide +kernel)

theorem p24956442499 : Nat.Prime 24956442499 :=
  certified 24956442499 2 35 [2, 3, 13, 319954391]
    ⟨p2, p3, p13, p319954391⟩ (by decide +kernel)

theorem p24962493359 : Nat.Prime 24962493359 :=
  certified 24962493359 11 35 [2, 11, 11, 431, 239329]
    ⟨p2, p11, p11, p431, p239329⟩ (by decide +kernel)

theorem p24966844073 : Nat.Prime 24966844073 :=
  certified 24966844073 3 35 [2, 2, 2, 199, 397, 39503]
    ⟨p2, p2, p2, p199, p397, p39503⟩ (by decide +kernel)

theorem p24969372193 : Nat.Prime 24969372193 :=
  certified 24969372193 5 35 [2, 2, 2, 2, 2, 3, 3, 86699209]
    ⟨p2, p2, p2, p2, p2, p3, p3, p86699209⟩ (by decide +kernel)

theorem p24973164787 : Nat.Prime 24973164787 :=
  certified 24973164787 5 35 [2, 3, 19, 8971, 24419]
    ⟨p2, p3, p19, p8971, p24419⟩ (by decide +kernel)

theorem p24978853969 : Nat.Prime 24978853969 :=
  certified 24978853969 7 35 [2, 2, 2, 2, 3, 29, 691, 25969]
    ⟨p2, p2, p2, p2, p3, p29, p691, p25969⟩ (by decide +kernel)

theorem p24982606919 : Nat.Prime 24982606919 :=
  certified 24982606919 7 35 [2, 12491303459]
    ⟨p2, p12491303459⟩ (by decide +kernel)

theorem p24986437031 : Nat.Prime 24986437031 :=
  certified 24986437031 17 35 [2, 5, 83, 30104141]
    ⟨p2, p5, p83, p30104141⟩ (by decide +kernel)

theorem p24999720743 : Nat.Prime 24999720743 :=
  certified 24999720743 5 35 [2, 105517, 118463]
    ⟨p2, p105517, p118463⟩ (by decide +kernel)

theorem p24999739993 : Nat.Prime 24999739993 :=
  certified 24999739993 5 35 [2, 2, 2, 3, 3, 3, 151, 766487]
    ⟨p2, p2, p2, p3, p3, p3, p151, p766487⟩ (by decide +kernel)

theorem p25008575861 : Nat.Prime 25008575861 :=
  certified 25008575861 3 35 [2, 2, 5, 1250428793]
    ⟨p2, p2, p5, p1250428793⟩ (by decide +kernel)

theorem p25009208423 : Nat.Prime 25009208423 :=
  certified 25009208423 5 35 [2, 11, 541, 2101261]
    ⟨p2, p11, p541, p2101261⟩ (by decide +kernel)

theorem p25014901909 : Nat.Prime 25014901909 :=
  certified 25014901909 2 35 [2, 2, 3, 2084575159]
    ⟨p2, p2, p3, p2084575159⟩ (by decide +kernel)

theorem p25015822411 : Nat.Prime 25015822411 :=
  certified 25015822411 14 35 [2, 3, 5, 41, 59, 101, 3413]
    ⟨p2, p3, p5, p41, p59, p101, p3413⟩ (by decide +kernel)

theorem p25024911833 : Nat.Prime 25024911833 :=
  certified 25024911833 3 35 [2, 2, 2, 59, 53018881]
    ⟨p2, p2, p2, p59, p53018881⟩ (by decide +kernel)

theorem p25027556347 : Nat.Prime 25027556347 :=
  certified 25027556347 14 35 [2, 3, 3, 13, 106955369]
    ⟨p2, p3, p3, p13, p106955369⟩ (by decide +kernel)

theorem p25030087669 : Nat.Prime 25030087669 :=
  certified 25030087669 2 35 [2, 2, 3, 3, 3, 3, 3, 179, 263, 547]
    ⟨p2, p2, p3, p3, p3, p3, p3, p179, p263, p547⟩ (by decide +kernel)

theorem p25037682067 : Nat.Prime 25037682067 :=
  certified 25037682067 2 35 [2, 3, 3, 3, 3, 154553593]
    ⟨p2, p3, p3, p3, p3, p154553593⟩ (by decide +kernel)

theorem p25040845429 : Nat.Prime 25040845429 :=
  certified 25040845429 2 35 [2, 2, 3, 277, 2153, 3499]
    ⟨p2, p2, p3, p277, p2153, p3499⟩ (by decide +kernel)

theorem p25046544113 : Nat.Prime 25046544113 :=
  certified 25046544113 3 35 [2, 2, 2, 2, 53, 73, 271, 1493]
    ⟨p2, p2, p2, p2, p53, p73, p271, p1493⟩ (by decide +kernel)

theorem p25049076359 : Nat.Prime 25049076359 :=
  certified 25049076359 13 35 [2, 227, 55174177]
    ⟨p2, p227, p55174177⟩ (by decide +kernel)

theorem p25056673771 : Nat.Prime 25056673771 :=
  certified 25056673771 2 35 [2, 3, 5, 835222459]
    ⟨p2, p3, p5, p835222459⟩ (by decide +kernel)

theorem p25059332707 : Nat.Prime 25059332707 :=
  certified 25059332707 2 35 [2, 3, 2053, 2034367]
    ⟨p2, p3, p2053, p2034367⟩ (by decide +kernel)

theorem p25068072187 : Nat.Prime 25068072187 :=
  certified 25068072187 2 35 [2, 3, 3, 3, 23, 47, 47, 9137]
    ⟨p2, p3, p3, p3, p23, p47, p47, p9137⟩ (by decide +kernel)

theorem p25069860089 : Nat.Prime 25069860089 :=
  certified 25069860089 3 35 [2, 2, 2, 7, 13, 617, 55813]
    ⟨p2, p2, p2, p7, p13, p617, p55813⟩ (by decide +kernel)

theorem p25071872101 : Nat.Prime 25071872101 :=
  certified 25071872101 2 35 [2, 2, 3, 5, 5, 11, 7597537]
    ⟨p2, p2, p3, p5, p5, p11, p7597537⟩ (by decide +kernel)

theorem p25077572873 : Nat.Prime 25077572873 :=
  certified 25077572873 3 35 [2, 2, 2, 11, 59, 61, 79181]
    ⟨p2, p2, p2, p11, p59, p61, p79181⟩ (by decide +kernel)

theorem p25082266343 : Nat.Prime 25082266343 :=
  certified 25082266343 5 35 [2, 7, 131, 149, 263, 349]
    ⟨p2, p7, p131, p149, p263, p349⟩ (by decide +kernel)

theorem p25085774449 : Nat.Prime 25085774449 :=
  certified 25085774449 13 35 [2, 2, 2, 2, 3, 3, 7, 37, 67, 10039]
    ⟨p2, p2, p2, p2, p3, p3, p7, p37, p67, p10039⟩ (by decide +kernel)

theorem p25086069007 : Nat.Prime 25086069007 :=
  certified 25086069007 6 35 [2, 3, 17, 245941853]
    ⟨p2, p3, p17, p245941853⟩ (by decide +kernel)

theorem p25088342441 : Nat.Prime 25088342441 :=
  certified 25088342441 3 35 [2, 2, 2, 5, 7, 47, 337, 5657]
    ⟨p2, p2, p2, p5, p7, p47, p337, p5657⟩ (by decide +kernel)

theorem p25092777571 : Nat.Prime 25092777571 :=
  certified 25092777571 2 35 [2, 3, 5, 7, 119489417]
    ⟨p2, p3, p5, p7, p119489417⟩ (by decide +kernel)

theorem p25096579549 : Nat.Prime 25096579549 :=
  certified 25096579549 2 35 [2, 2, 3, 139, 15045911]
    ⟨p2, p2, p3, p139, p15045911⟩ (by decide +kernel)

theorem p25097124671 : Nat.Prime 25097124671 :=
  certified 25097124671 11 35 [2, 5, 163, 389, 39581]
    ⟨p2, p5, p163, p389, p39581⟩ (by decide +kernel)

theorem p25099483993 : Nat.Prime 25099483993 :=
  certified 25099483993 7 35 [2, 2, 2, 3, 11, 11, 29, 491, 607]
    ⟨p2, p2, p2, p3, p11, p11, p29, p491, p607⟩ (by decide +kernel)

theorem p25106877847 : Nat.Prime 25106877847 :=
  certified 25106877847 3 35 [2, 3, 3, 8803, 158449]
    ⟨p2, p3, p3, p8803, p158449⟩ (by decide +kernel)

theorem p25117661353 : Nat.Prime 25117661353 :=
  certified 25117661353 5 35 [2, 2, 2, 3, 7, 1609, 92921]
    ⟨p2, p2, p2, p3, p7, p1609, p92921⟩ (by decide +kernel)

theorem p25118089121 : Nat.Prime 25118089121 :=
  certified 25118089121 3 35 [2, 2, 2, 2, 2, 5, 41, 191, 20047]
    ⟨p2, p2, p2, p2, p2, p5, p41, p191, p20047⟩ (by decide +kernel)

theorem p25121387099 : Nat.Prime 25121387099 :=
  certified 25121387099 2 35 [2, 59, 61, 3490051]
    ⟨p2, p59, p61, p3490051⟩ (by decide +kernel)

theorem p25123253843 : Nat.Prime 25123253843 :=
  certified 25123253843 2 35 [2, 19, 29, 863, 26417]
    ⟨p2, p19, p29, p863, p26417⟩ (by decide +kernel)

theorem p25124469047 : Nat.Prime 25124469047 :=
  certified 25124469047 5 35 [2, 3923, 3202201]
    ⟨p2, p3923, p3202201⟩ (by decide +kernel)

theorem p25128273337 : Nat.Prime 25128273337 :=
  certified 25128273337 7 35 [2, 2, 2, 3, 29, 911, 39631]
    ⟨p2, p2, p2, p3, p29, p911, p39631⟩ (by decide +kernel)

theorem p25130809721 : Nat.Prime 25130809721 :=
  certified 25130809721 3 35 [2, 2, 2, 5, 83, 191, 39631]
    ⟨p2, p2, p2, p5, p83, p191, p39631⟩ (by decide +kernel)

theorem p25133044199 : Nat.Prime 25133044199 :=
  certified 25133044199 7 35 [2, 41, 61, 71, 70769]
    ⟨p2, p41, p61, p71, p70769⟩ (by decide +kernel)

theorem p25136197829 : Nat.Prime 25136197829 :=
  certified 25136197829 2 35 [2, 2, 7, 897721351]
    ⟨p2, p2, p7, p897721351⟩ (by decide +kernel)

theorem p25147933507 : Nat.Prime 25147933507 :=
  certified 25147933507 5 35 [2, 3, 3, 151, 9252367]
    ⟨p2, p3, p3, p151, p9252367⟩ (by decide +kernel)

theorem p25151105269 : Nat.Prime 25151105269 :=
  certified 25151105269 7 35 [2, 2, 3, 3, 23, 29, 53, 19763]
    ⟨p2, p2, p3, p3, p23, p29, p53, p19763⟩ (by decide +kernel)

theorem p25159352509 : Nat.Prime 25159352509 :=
  certified 25159352509 10 35 [2, 2, 3, 3, 67, 10430909]
    ⟨p2, p2, p3, p3, p67, p10430909⟩ (by decide +kernel)

theorem p25163345089 : Nat.Prime 25163345089 :=
  certified 25163345089 19 35 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 53, 39251]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p7, p53, p39251⟩ (by decide +kernel)

theorem p25175677129 : Nat.Prime 25175677129 :=
  certified 25175677129 13 35 [2, 2, 2, 3, 7, 17, 53, 59, 2819]
    ⟨p2, p2, p2, p3, p7, p17, p53, p59, p2819⟩ (by decide +kernel)

theorem p25182841451 : Nat.Prime 25182841451 :=
  certified 25182841451 2 35 [2, 5, 5, 13, 23, 397, 4243]
    ⟨p2, p5, p5, p13, p23, p397, p4243⟩ (by decide +kernel)

theorem p25185372593 : Nat.Prime 25185372593 :=
  certified 25185372593 3 35 [2, 2, 2, 2, 73, 83, 239, 1087]
    ⟨p2, p2, p2, p2, p73, p83, p239, p1087⟩ (by decide +kernel)

theorem p25200557093 : Nat.Prime 25200557093 :=
  certified 25200557093 2 35 [2, 2, 13229, 476237]
    ⟨p2, p2, p13229, p476237⟩ (by decide +kernel)

theorem p25201244989 : Nat.Prime 25201244989 :=
  certified 25201244989 6 35 [2, 2, 3, 3, 3, 157, 601, 2473]
    ⟨p2, p2, p3, p3, p3, p157, p601, p2473⟩ (by decide +kernel)

theorem p25205055077 : Nat.Prime 25205055077 :=
  certified 25205055077 2 35 [2, 2, 46511, 135479]
    ⟨p2, p2, p46511, p135479⟩ (by decide +kernel)

theorem p25208230433 : Nat.Prime 25208230433 :=
  certified 25208230433 3 35 [2, 2, 2, 2, 2, 7, 11, 1031, 9923]
    ⟨p2, p2, p2, p2, p2, p7, p11, p1031, p9923⟩ (by decide +kernel)

theorem p25212192787 : Nat.Prime 25212192787 :=
  certified 25212192787 2 35 [2, 3, 3, 3, 11, 281, 151049]
    ⟨p2, p3, p3, p3, p11, p281, p151049⟩ (by decide +kernel)

theorem p25214461007 : Nat.Prime 25214461007 :=
  certified 25214461007 5 35 [2, 7, 1801032929]
    ⟨p2, p7, p1801032929⟩ (by decide +kernel)

theorem p25214581603 : Nat.Prime 25214581603 :=
  certified 25214581603 2 35 [2, 3, 3, 7, 7, 4133, 6917]
    ⟨p2, p3, p3, p7, p7, p4133, p6917⟩ (by decide +kernel)

theorem p25220534219 : Nat.Prime 25220534219 :=
  certified 25220534219 2 35 [2, 11, 23, 223, 397, 563]
    ⟨p2, p11, p23, p223, p397, p563⟩ (by decide +kernel)

theorem p25233004793 : Nat.Prime 25233004793 :=
  certified 25233004793 3 35 [2, 2, 2, 151, 263, 79423]
    ⟨p2, p2, p2, p151, p263, p79423⟩ (by decide +kernel)

theorem p25238723669 : Nat.Prime 25238723669 :=
  certified 25238723669 3 35 [2, 2, 17, 7019, 52879]
    ⟨p2, p2, p17, p7019, p52879⟩ (by decide +kernel)

theorem p25238753543 : Nat.Prime 25238753543 :=
  certified 25238753543 10 35 [2, 71, 177737701]
    ⟨p2, p71, p177737701⟩ (by decide +kernel)

theorem p25249110281 : Nat.Prime 25249110281 :=
  certified 25249110281 7 35 [2, 2, 2, 5, 631227757]
    ⟨p2, p2, p2, p5, p631227757⟩ (by decide +kernel)

theorem p25250851993 : Nat.Prime 25250851993 :=
  certified 25250851993 7 35 [2, 2, 2, 3, 2207, 476719]
    ⟨p2, p2, p2, p3, p2207, p476719⟩ (by decide +kernel)

theorem p25252070219 : Nat.Prime 25252070219 :=
  certified 25252070219 2 35 [2, 29, 2939, 148139]
    ⟨p2, p29, p2939, p148139⟩ (by decide +kernel)

theorem p25258524433 : Nat.Prime 25258524433 :=
  certified 25258524433 10 35 [2, 2, 2, 2, 3, 73, 107, 67369]
    ⟨p2, p2, p2, p2, p3, p73, p107, p67369⟩ (by decide +kernel)

theorem p25259433601 : Nat.Prime 25259433601 :=
  certified 25259433601 7 35 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 149, 17659]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p149, p17659⟩ (by decide +kernel)

theorem p25265457209 : Nat.Prime 25265457209 :=
  certified 25265457209 3 35 [2, 2, 2, 29683, 106397]
    ⟨p2, p2, p2, p29683, p106397⟩ (by decide +kernel)

theorem p25278774047 : Nat.Prime 25278774047 :=
  certified 25278774047 5 35 [2, 97, 6961, 18719]
    ⟨p2, p97, p6961, p18719⟩ (by decide +kernel)

theorem p25288314517 : Nat.Prime 25288314517 :=
  certified 25288314517 5 35 [2, 2, 3, 3, 107, 6564983]
    ⟨p2, p2, p3, p3, p107, p6564983⟩ (by decide +kernel)

theorem p25288920737 : Nat.Prime 25288920737 :=
  certified 25288920737 3 35 [2, 2, 2, 2, 2, 83, 223, 42697]
    ⟨p2, p2, p2, p2, p2, p83, p223, p42697⟩ (by decide +kernel)

theorem p25306128233 : Nat.Prime 25306128233 :=
  certified 25306128233 3 35 [2, 2, 2, 7, 11, 1033, 39769]
    ⟨p2, p2, p2, p7, p11, p1033, p39769⟩ (by decide +kernel)

theorem p25306420229 : Nat.Prime 25306420229 :=
  certified 25306420229 2 35 [2, 2, 61, 4517, 22961]
    ⟨p2, p2, p61, p4517, p22961⟩ (by decide +kernel)

theorem p25311855397 : Nat.Prime 25311855397 :=
  certified 25311855397 5 35 [2, 2, 3, 23, 127, 722123]
    ⟨p2, p2, p3, p23, p127, p722123⟩ (by decide +kernel)

theorem p25323085009 : Nat.Prime 25323085009 :=
  certified 25323085009 7 35 [2, 2, 2, 2, 3, 3, 13, 23, 727, 809]
    ⟨p2, p2, p2, p2, p3, p3, p13, p23, p727, p809⟩ (by decide +kernel)

theorem p25324849993 : Nat.Prime 25324849993 :=
  certified 25324849993 10 35 [2, 2, 2, 3, 13, 81169391]
    ⟨p2, p2, p2, p3, p13, p81169391⟩ (by decide +kernel)

theorem p25326653479 : Nat.Prime 25326653479 :=
  certified 25326653479 3 35 [2, 3, 7, 19, 347, 91463]
    ⟨p2, p3, p7, p19, p347, p91463⟩ (by decide +kernel)

theorem p25332223867 : Nat.Prime 25332223867 :=
  certified 25332223867 2 35 [2, 3, 2659, 1587829]
    ⟨p2, p3, p2659, p1587829⟩ (by decide +kernel)

theorem p25334133827 : Nat.Prime 25334133827 :=
  certified 25334133827 2 35 [2, 1933, 6553061]
    ⟨p2, p1933, p6553061⟩ (by decide +kernel)

theorem p25334770541 : Nat.Prime 25334770541 :=
  certified 25334770541 3 35 [2, 2, 5, 17, 2017, 36943]
    ⟨p2, p2, p5, p17, p2017, p36943⟩ (by decide +kernel)

theorem p25341563069 : Nat.Prime 25341563069 :=
  certified 25341563069 2 35 [2, 2, 43, 147334669]
    ⟨p2, p2, p43, p147334669⟩ (by decide +kernel)

theorem p25344321557 : Nat.Prime 25344321557 :=
  certified 25344321557 2 35 [2, 2, 181, 35005969]
    ⟨p2, p2, p181, p35005969⟩ (by decide +kernel)

theorem p25344583391 : Nat.Prime 25344583391 :=
  certified 25344583391 7 35 [2, 5, 7, 59, 6136703]
    ⟨p2, p5, p7, p59, p6136703⟩ (by decide +kernel)

theorem p25348737929 : Nat.Prime 25348737929 :=
  certified 25348737929 3 35 [2, 2, 2, 3677, 861733]
    ⟨p2, p2, p2, p3677, p861733⟩ (by decide +kernel)

theorem p25351963709 : Nat.Prime 25351963709 :=
  certified 25351963709 2 35 [2, 2, 48157, 131611]
    ⟨p2, p2, p48157, p131611⟩ (by decide +kernel)

theorem p25355148263 : Nat.Prime 25355148263 :=
  certified 25355148263 5 35 [2, 83, 152741857]
    ⟨p2, p83, p152741857⟩ (by decide +kernel)

theorem p25360086019 : Nat.Prime 25360086019 :=
  certified 25360086019 2 35 [2, 3, 139, 2909, 10453]
    ⟨p2, p3, p139, p2909, p10453⟩ (by decide +kernel)

theorem p25365602849 : Nat.Prime 25365602849 :=
  certified 25365602849 3 35 [2, 2, 2, 2, 2, 59, 379, 35449]
    ⟨p2, p2, p2, p2, p2, p59, p379, p35449⟩ (by decide +kernel)

theorem p25366522393 : Nat.Prime 25366522393 :=
  certified 25366522393 10 35 [2, 2, 2, 3, 3, 17, 601, 34483]
    ⟨p2, p2, p2, p3, p3, p17, p601, p34483⟩ (by decide +kernel)

theorem p25372348361 : Nat.Prime 25372348361 :=
  certified 25372348361 3 35 [2, 2, 2, 5, 17, 937, 39821]
    ⟨p2, p2, p2, p5, p17, p937, p39821⟩ (by decide +kernel)

theorem p25374546577 : Nat.Prime 25374546577 :=
  certified 25374546577 5 35 [2, 2, 2, 2, 3, 3, 5531, 31859]
    ⟨p2, p2, p2, p2, p3, p3, p5531, p31859⟩ (by decide +kernel)

theorem p25377116183 : Nat.Prime 25377116183 :=
  certified 25377116183 5 35 [2, 11, 281, 4105001]
    ⟨p2, p11, p281, p4105001⟩ (by decide +kernel)

theorem p25379994643 : Nat.Prime 25379994643 :=
  certified 25379994643 3 35 [2, 3, 47, 89999981]
    ⟨p2, p3, p47, p89999981⟩ (by decide +kernel)

theorem p25392007351 : Nat.Prime 25392007351 :=
  certified 25392007351 3 35 [2, 3, 3, 5, 5, 56426683]
    ⟨p2, p3, p3, p5, p5, p56426683⟩ (by decide +kernel)

theorem p25392362221 : Nat.Prime 25392362221 :=
  certified 25392362221 6 35 [2, 2, 3, 3, 3, 5, 37, 127, 10007]
    ⟨p2, p2, p3, p3, p3, p5, p37, p127, p10007⟩ (by decide +kernel)

theorem p25399462061 : Nat.Prime 25399462061 :=
  certified 25399462061 2 35 [2, 2, 5, 7, 9391, 19319]
    ⟨p2, p2, p5, p7, p9391, p19319⟩ (by decide +kernel)

theorem p25409316313 : Nat.Prime 25409316313 :=
  certified 25409316313 5 35 [2, 2, 2, 3, 3, 352907171]
    ⟨p2, p2, p2, p3, p3, p352907171⟩ (by decide +kernel)

theorem p25410591637 : Nat.Prime 25410591637 :=
  certified 25410591637 2 35 [2, 2, 3, 23, 61, 443, 3407]
    ⟨p2, p2, p3, p23, p61, p443, p3407⟩ (by decide +kernel)

theorem p25418243749 : Nat.Prime 25418243749 :=
  certified 25418243749 6 35 [2, 2, 3, 971, 2181449]
    ⟨p2, p2, p3, p971, p2181449⟩ (by decide +kernel)

theorem p25426189499 : Nat.Prime 25426189499 :=
  certified 25426189499 2 35 [2, 12713094749]
    ⟨p2, p12713094749⟩ (by decide +kernel)

theorem p25431637703 : Nat.Prime 25431637703 :=
  certified 25431637703 5 35 [2, 12715818851]
    ⟨p2, p12715818851⟩ (by decide +kernel)

theorem p25449342199 : Nat.Prime 25449342199 :=
  certified 25449342199 3 35 [2, 3, 7, 73, 8300503]
    ⟨p2, p3, p7, p73, p8300503⟩ (by decide +kernel)

theorem p25453330153 : Nat.Prime 25453330153 :=
  certified 25453330153 5 35 [2, 2, 2, 3, 47, 1697, 13297]
    ⟨p2, p2, p2, p3, p47, p1697, p13297⟩ (by decide +kernel)

theorem p25457159641 : Nat.Prime 25457159641 :=
  certified 25457159641 29 35 [2, 2, 2, 3, 5, 11, 2659, 7253]
    ⟨p2, p2, p2, p3, p5, p11, p2659, p7253⟩ (by decide +kernel)

theorem p25458170321 : Nat.Prime 25458170321 :=
  certified 25458170321 3 35 [2, 2, 2, 2, 5, 11, 967, 29917]
    ⟨p2, p2, p2, p2, p5, p11, p967, p29917⟩ (by decide +kernel)

theorem p25460350967 : Nat.Prime 25460350967 :=
  certified 25460350967 5 35 [2, 4093, 3110231]
    ⟨p2, p4093, p3110231⟩ (by decide +kernel)

theorem p25462265737 : Nat.Prime 25462265737 :=
  certified 25462265737 7 35 [2, 2, 2, 3, 23, 3469, 13297]
    ⟨p2, p2, p2, p3, p23, p3469, p13297⟩ (by decide +kernel)

theorem p25462903547 : Nat.Prime 25462903547 :=
  certified 25462903547 2 35 [2, 269, 47328817]
    ⟨p2, p269, p47328817⟩ (by decide +kernel)

theorem p25474741661 : Nat.Prime 25474741661 :=
  certified 25474741661 2 35 [2, 2, 5, 31, 47, 863, 1013]
    ⟨p2, p2, p5, p31, p47, p863, p1013⟩ (by decide +kernel)

theorem p25477586681 : Nat.Prime 25477586681 :=
  certified 25477586681 3 35 [2, 2, 2, 5, 7, 13, 23, 347, 877]
    ⟨p2, p2, p2, p5, p7, p13, p23, p347, p877⟩ (by decide +kernel)

theorem p25490943061 : Nat.Prime 25490943061 :=
  certified 25490943061 2 35 [2, 2, 3, 5, 11, 887, 43543]
    ⟨p2, p2, p3, p5, p11, p887, p43543⟩ (by decide +kernel)

theorem p25492002461 : Nat.Prime 25492002461 :=
  certified 25492002461 2 35 [2, 2, 5, 19, 31, 389, 5563]
    ⟨p2, p2, p5, p19, p31, p389, p5563⟩ (by decide +kernel)

theorem p25495466401 : Nat.Prime 25495466401 :=
  certified 25495466401 7 35 [2, 2, 2, 2, 2, 3, 3, 5, 5, 31, 103, 1109]
    ⟨p2, p2, p2, p2, p2, p3, p3, p5, p5, p31, p103, p1109⟩ (by decide +kernel)

theorem p25498660469 : Nat.Prime 25498660469 :=
  certified 25498660469 2 35 [2, 2, 17, 41, 331, 27631]
    ⟨p2, p2, p17, p41, p331, p27631⟩ (by decide +kernel)

theorem p25503127799 : Nat.Prime 25503127799 :=
  certified 25503127799 7 35 [2, 547, 23311817]
    ⟨p2, p547, p23311817⟩ (by decide +kernel)

theorem p25515909157 : Nat.Prime 25515909157 :=
  certified 25515909157 2 35 [2, 2, 3, 5333, 398711]
    ⟨p2, p2, p3, p5333, p398711⟩ (by decide +kernel)

theorem p25516185553 : Nat.Prime 25516185553 :=
  certified 25516185553 5 35 [2, 2, 2, 2, 3, 3, 11, 13, 43, 28817]
    ⟨p2, p2, p2, p2, p3, p3, p11, p13, p43, p28817⟩ (by decide +kernel)

theorem p25526133359 : Nat.Prime 25526133359 :=
  certified 25526133359 11 35 [2, 11, 97, 107, 111791]
    ⟨p2, p11, p97, p107, p111791⟩ (by decide +kernel)

theorem p25527411521 : Nat.Prime 25527411521 :=
  certified 25527411521 3 35 [2, 2, 2, 2, 2, 2, 5, 13, 1229, 4993]
    ⟨p2, p2, p2, p2, p2, p2, p5, p13, p1229, p4993⟩ (by decide +kernel)

theorem p25529328817 : Nat.Prime 25529328817 :=
  certified 25529328817 10 35 [2, 2, 2, 2, 3, 31, 859, 19973]
    ⟨p2, p2, p2, p2, p3, p31, p859, p19973⟩ (by decide +kernel)

theorem p25531853821 : Nat.Prime 25531853821 :=
  certified 25531853821 2 35 [2, 2, 3, 5, 11, 19, 163, 12491]
    ⟨p2, p2, p3, p5, p11, p19, p163, p12491⟩ (by decide +kernel)

theorem p25531885367 : Nat.Prime 25531885367 :=
  certified 25531885367 5 35 [2, 13, 2281, 430511]
    ⟨p2, p13, p2281, p430511⟩ (by decide +kernel)

theorem p25533163441 : Nat.Prime 25533163441 :=
  certified 25533163441 13 35 [2, 2, 2, 2, 3, 3, 3, 3, 5, 3940303]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p5, p3940303⟩ (by decide +kernel)

theorem p25535720389 : Nat.Prime 25535720389 :=
  certified 25535720389 2 35 [2, 2, 3, 2127976699]
    ⟨p2, p2, p3, p2127976699⟩ (by decide +kernel)

theorem p25549012079 : Nat.Prime 25549012079 :=
  certified 25549012079 13 35 [2, 227, 1039, 54163]
    ⟨p2, p227, p1039, p54163⟩ (by decide +kernel)

theorem p25552981607 : Nat.Prime 25552981607 :=
  certified 25552981607 5 35 [2, 2663, 4797781]
    ⟨p2, p2663, p4797781⟩ (by decide +kernel)

theorem p25553600063 : Nat.Prime 25553600063 :=
  certified 25553600063 5 35 [2, 191, 66894241]
    ⟨p2, p191, p66894241⟩ (by decide +kernel)

theorem p25567690193 : Nat.Prime 25567690193 :=
  certified 25567690193 3 35 [2, 2, 2, 2, 11, 17, 23, 79, 4703]
    ⟨p2, p2, p2, p2, p11, p17, p23, p79, p4703⟩ (by decide +kernel)

theorem p25571527913 : Nat.Prime 25571527913 :=
  certified 25571527913 3 35 [2, 2, 2, 7, 37, 2161, 5711]
    ⟨p2, p2, p2, p7, p37, p2161, p5711⟩ (by decide +kernel)

theorem p25572647299 : Nat.Prime 25572647299 :=
  certified 25572647299 11 35 [2, 3, 11, 2423, 159911]
    ⟨p2, p3, p11, p2423, p159911⟩ (by decide +kernel)

theorem p25573015847 : Nat.Prime 25573015847 :=
  certified 25573015847 5 35 [2, 7, 691, 2643479]
    ⟨p2, p7, p691, p2643479⟩ (by decide +kernel)

theorem p25589442013 : Nat.Prime 25589442013 :=
  certified 25589442013 2 35 [2, 2, 3, 41, 101, 131, 3931]
    ⟨p2, p2, p3, p41, p101, p131, p3931⟩ (by decide +kernel)

theorem p25593280387 : Nat.Prime 25593280387 :=
  certified 25593280387 2 35 [2, 3, 73, 58432147]
    ⟨p2, p3, p73, p58432147⟩ (by decide +kernel)

theorem p25606080337 : Nat.Prime 25606080337 :=
  certified 25606080337 11 35 [2, 2, 2, 2, 3, 83, 241, 26669]
    ⟨p2, p2, p2, p2, p3, p83, p241, p26669⟩ (by decide +kernel)

theorem p25609920953 : Nat.Prime 25609920953 :=
  certified 25609920953 3 35 [2, 2, 2, 7, 7, 11, 23, 71, 3637]
    ⟨p2, p2, p2, p7, p7, p11, p23, p71, p3637⟩ (by decide +kernel)

theorem p25614850823 : Nat.Prime 25614850823 :=
  certified 25614850823 5 35 [2, 11, 11, 29, 47, 79, 983]
    ⟨p2, p11, p11, p29, p47, p79, p983⟩ (by decide +kernel)

theorem p25615682377 : Nat.Prime 25615682377 :=
  certified 25615682377 5 35 [2, 2, 2, 3, 79, 1013, 13337]
    ⟨p2, p2, p2, p3, p79, p1013, p13337⟩ (by decide +kernel)

theorem p25621989539 : Nat.Prime 25621989539 :=
  certified 25621989539 2 35 [2, 433, 29586593]
    ⟨p2, p433, p29586593⟩ (by decide +kernel)

theorem p25623365267 : Nat.Prime 25623365267 :=
  certified 25623365267 2 35 [2, 53, 11087, 21803]
    ⟨p2, p53, p11087, p21803⟩ (by decide +kernel)

theorem p25625286179 : Nat.Prime 25625286179 :=
  certified 25625286179 2 35 [2, 563, 4253, 5351]
    ⟨p2, p563, p4253, p5351⟩ (by decide +kernel)

theorem p25625926393 : Nat.Prime 25625926393 :=
  certified 25625926393 10 35 [2, 2, 2, 3, 11, 19, 383, 13339]
    ⟨p2, p2, p2, p3, p11, p19, p383, p13339⟩ (by decide +kernel)

theorem p25627847473 : Nat.Prime 25627847473 :=
  certified 25627847473 5 35 [2, 2, 2, 2, 3, 3, 3, 1543, 38447]
    ⟨p2, p2, p2, p2, p3, p3, p3, p1543, p38447⟩ (by decide +kernel)

theorem p25629128269 : Nat.Prime 25629128269 :=
  certified 25629128269 2 35 [2, 2, 3, 45959, 46471]
    ⟨p2, p2, p3, p45959, p46471⟩ (by decide +kernel)

theorem p25629179011 : Nat.Prime 25629179011 :=
  certified 25629179011 3 35 [2, 3, 5, 31, 283, 97379]
    ⟨p2, p3, p5, p31, p283, p97379⟩ (by decide +kernel)

theorem p25634593163 : Nat.Prime 25634593163 :=
  certified 25634593163 2 35 [2, 17231, 743851]
    ⟨p2, p17231, p743851⟩ (by decide +kernel)

theorem p25642782923 : Nat.Prime 25642782923 :=
  certified 25642782923 2 35 [2, 47, 229, 1191247]
    ⟨p2, p47, p229, p1191247⟩ (by decide +kernel)

theorem p25652667013 : Nat.Prime 25652667013 :=
  certified 25652667013 5 35 [2, 2, 3, 7, 151, 751, 2693]
    ⟨p2, p2, p3, p7, p151, p751, p2693⟩ (by decide +kernel)

theorem p25653684943 : Nat.Prime 25653684943 :=
  certified 25653684943 3 35 [2, 3, 3, 8123, 175453]
    ⟨p2, p3, p3, p8123, p175453⟩ (by decide +kernel)

theorem p25654108549 : Nat.Prime 25654108549 :=
  certified 25654108549 2 35 [2, 2, 3, 139, 15380161]
    ⟨p2, p2, p3, p139, p15380161⟩ (by decide +kernel)

theorem p25657491479 : Nat.Prime 25657491479 :=
  certified 25657491479 7 35 [2, 47, 67, 73, 55807]
    ⟨p2, p47, p67, p73, p55807⟩ (by decide +kernel)

theorem p25658593049 : Nat.Prime 25658593049 :=
  certified 25658593049 3 35 [2, 2, 2, 11, 11, 73, 331, 1097]
    ⟨p2, p2, p2, p11, p11, p73, p331, p1097⟩ (by decide +kernel)

theorem p25664957639 : Nat.Prime 25664957639 :=
  certified 25664957639 29 35 [2, 59, 103, 449, 4703]
    ⟨p2, p59, p103, p449, p4703⟩ (by decide +kernel)

theorem p25666069643 : Nat.Prime 25666069643 :=
  certified 25666069643 2 35 [2, 71081, 180541]
    ⟨p2, p71081, p180541⟩ (by decide +kernel)

theorem p25666400951 : Nat.Prime 25666400951 :=
  certified 25666400951 7 35 [2, 5, 5, 15259, 33641]
    ⟨p2, p5, p5, p15259, p33641⟩ (by decide +kernel)

theorem p25669487087 : Nat.Prime 25669487087 :=
  certified 25669487087 5 35 [2, 12834743543]
    ⟨p2, p12834743543⟩ (by decide +kernel)

theorem p25673973337 : Nat.Prime 25673973337 :=
  certified 25673973337 7 35 [2, 2, 2, 3, 3, 11, 4451, 7283]
    ⟨p2, p2, p2, p3, p3, p11, p4451, p7283⟩ (by decide +kernel)

theorem p25680135473 : Nat.Prime 25680135473 :=
  certified 25680135473 3 35 [2, 2, 2, 2, 89, 89, 202627]
    ⟨p2, p2, p2, p2, p89, p89, p202627⟩ (by decide +kernel)

theorem p25694304791 : Nat.Prime 25694304791 :=
  certified 25694304791 11 35 [2, 5, 7, 11, 29, 37, 137, 227]
    ⟨p2, p5, p7, p11, p29, p37, p137, p227⟩ (by decide +kernel)

theorem p25698975403 : Nat.Prime 25698975403 :=
  certified 25698975403 2 35 [2, 3, 607, 7056281]
    ⟨p2, p3, p607, p7056281⟩ (by decide +kernel)

theorem p25700257747 : Nat.Prime 25700257747 :=
  certified 25700257747 2 35 [2, 3, 3, 3, 1013, 469823]
    ⟨p2, p3, p3, p3, p1013, p469823⟩ (by decide +kernel)

theorem p25702181717 : Nat.Prime 25702181717 :=
  certified 25702181717 2 35 [2, 2, 31, 3259, 63601]
    ⟨p2, p2, p31, p3259, p63601⟩ (by decide +kernel)

theorem p25707647633 : Nat.Prime 25707647633 :=
  certified 25707647633 3 35 [2, 2, 2, 2, 29, 29, 467, 4091]
    ⟨p2, p2, p2, p2, p29, p29, p467, p4091⟩ (by decide +kernel)

theorem p25710975113 : Nat.Prime 25710975113 :=
  certified 25710975113 3 35 [2, 2, 2, 569, 5648281]
    ⟨p2, p2, p2, p569, p5648281⟩ (by decide +kernel)

theorem p25714367423 : Nat.Prime 25714367423 :=
  certified 25714367423 5 35 [2, 9551, 1346161]
    ⟨p2, p9551, p1346161⟩ (by decide +kernel)

theorem p25723989749 : Nat.Prime 25723989749 :=
  certified 25723989749 2 35 [2, 2, 151, 42589387]
    ⟨p2, p2, p151, p42589387⟩ (by decide +kernel)

theorem p25731047269 : Nat.Prime 25731047269 :=
  certified 25731047269 2 35 [2, 2, 3, 3, 29, 24646597]
    ⟨p2, p2, p3, p3, p29, p24646597⟩ (by decide +kernel)

theorem p25735538921 : Nat.Prime 25735538921 :=
  certified 25735538921 3 35 [2, 2, 2, 5, 7, 7, 13, 617, 1637]
    ⟨p2, p2, p2, p5, p7, p7, p13, p617, p1637⟩ (by decide +kernel)

theorem p25741366223 : Nat.Prime 25741366223 :=
  certified 25741366223 5 35 [2, 11, 13, 29, 887, 3499]
    ⟨p2, p11, p13, p29, p887, p3499⟩ (by decide +kernel)

theorem p25743431141 : Nat.Prime 25743431141 :=
  certified 25743431141 2 35 [2, 2, 5, 7, 2161, 85091]
    ⟨p2, p2, p5, p7, p2161, p85091⟩ (by decide +kernel)

theorem p25754793287 : Nat.Prime 25754793287 :=
  certified 25754793287 5 35 [2, 61, 1933, 109211]
    ⟨p2, p61, p1933, p109211⟩ (by decide +kernel)

theorem p25759928993 : Nat.Prime 25759928993 :=
  certified 25759928993 3 35 [2, 2, 2, 2, 2, 7, 1433, 80251]
    ⟨p2, p2, p2, p2, p2, p7, p1433, p80251⟩ (by decide +kernel)

theorem p25762496971 : Nat.Prime 25762496971 :=
  certified 25762496971 2 35 [2, 3, 5, 7, 71, 359, 4813]
    ⟨p2, p3, p5, p7, p71, p359, p4813⟩ (by decide +kernel)

theorem p25777265797 : Nat.Prime 25777265797 :=
  certified 25777265797 2 35 [2, 2, 3, 3, 3, 797, 299471]
    ⟨p2, p2, p3, p3, p3, p797, p299471⟩ (by decide +kernel)

theorem p25778461747 : Nat.Prime 25778461747 :=
  certified 25778461747 11 35 [2, 3, 29, 71, 619, 3371]
    ⟨p2, p3, p29, p71, p619, p3371⟩ (by decide +kernel)

theorem p25786899881 : Nat.Prime 25786899881 :=
  certified 25786899881 3 35 [2, 2, 2, 5, 7, 23, 31, 37, 3491]
    ⟨p2, p2, p2, p5, p7, p23, p31, p37, p3491⟩ (by decide +kernel)

theorem p25789469093 : Nat.Prime 25789469093 :=
  certified 25789469093 2 35 [2, 2, 211, 227, 134609]
    ⟨p2, p2, p211, p227, p134609⟩ (by decide +kernel)

theorem p25798463149 : Nat.Prime 25798463149 :=
  certified 25798463149 2 35 [2, 2, 3, 103, 751, 27793]
    ⟨p2, p2, p3, p103, p751, p27793⟩ (by decide +kernel)

theorem p25804245707 : Nat.Prime 25804245707 :=
  certified 25804245707 2 35 [2, 1093, 11804321]
    ⟨p2, p1093, p11804321⟩ (by decide +kernel)

theorem p25804888309 : Nat.Prime 25804888309 :=
  certified 25804888309 2 35 [2, 2, 3, 3, 3, 3, 3, 3, 8849413]
    ⟨p2, p2, p3, p3, p3, p3, p3, p3, p8849413⟩ (by decide +kernel)

theorem p25808101181 : Nat.Prime 25808101181 :=
  certified 25808101181 2 35 [2, 2, 5, 67, 19259777]
    ⟨p2, p2, p5, p67, p19259777⟩ (by decide +kernel)

theorem p25809900619 : Nat.Prime 25809900619 :=
  certified 25809900619 10 35 [2, 3, 19, 7589, 29833]
    ⟨p2, p3, p19, p7589, p29833⟩ (by decide +kernel)

theorem p25814527559 : Nat.Prime 25814527559 :=
  certified 25814527559 7 35 [2, 37, 359, 971713]
    ⟨p2, p37, p359, p971713⟩ (by decide +kernel)

theorem p25820410123 : Nat.Prime 25820410123 :=
  certified 25820410123 2 35 [2, 3, 3, 3, 13, 43, 855377]
    ⟨p2, p3, p3, p3, p13, p43, p855377⟩ (by decide +kernel)

theorem p25831882717 : Nat.Prime 25831882717 :=
  certified 25831882717 2 35 [2, 2, 3, 113, 19050061]
    ⟨p2, p2, p3, p113, p19050061⟩ (by decide +kernel)

theorem p25835183243 : Nat.Prime 25835183243 :=
  certified 25835183243 2 35 [2, 11, 1174326511]
    ⟨p2, p11, p1174326511⟩ (by decide +kernel)

theorem p25837026119 : Nat.Prime 25837026119 :=
  certified 25837026119 7 35 [2, 97, 133180547]
    ⟨p2, p97, p133180547⟩ (by decide +kernel)

theorem p25838728133 : Nat.Prime 25838728133 :=
  certified 25838728133 2 35 [2, 2, 7, 79, 89, 131249]
    ⟨p2, p2, p7, p79, p89, p131249⟩ (by decide +kernel)

theorem p25840883561 : Nat.Prime 25840883561 :=
  certified 25840883561 6 35 [2, 2, 2, 5, 16073, 40193]
    ⟨p2, p2, p2, p5, p16073, p40193⟩ (by decide +kernel)

theorem p25841526989 : Nat.Prime 25841526989 :=
  certified 25841526989 2 35 [2, 2, 16993, 380179]
    ⟨p2, p2, p16993, p380179⟩ (by decide +kernel)

theorem p25842813037 : Nat.Prime 25842813037 :=
  certified 25842813037 2 35 [2, 2, 3, 29, 43, 101, 17099]
    ⟨p2, p2, p3, p29, p43, p101, p17099⟩ (by decide +kernel)

theorem p25842928213 : Nat.Prime 25842928213 :=
  certified 25842928213 2 35 [2, 2, 3, 3, 1823, 393779]
    ⟨p2, p2, p3, p3, p1823, p393779⟩ (by decide +kernel)

theorem p25847293253 : Nat.Prime 25847293253 :=
  certified 25847293253 2 35 [2, 2, 11, 7703, 76261]
    ⟨p2, p2, p11, p7703, p76261⟩ (by decide +kernel)

theorem p25854078109 : Nat.Prime 25854078109 :=
  certified 25854078109 2 35 [2, 2, 3, 17, 4663, 27179]
    ⟨p2, p2, p3, p17, p4663, p27179⟩ (by decide +kernel)

theorem p25858891241 : Nat.Prime 25858891241 :=
  certified 25858891241 12 35 [2, 2, 2, 5, 7, 13, 1237, 5743]
    ⟨p2, p2, p2, p5, p7, p13, p1237, p5743⟩ (by decide +kernel)

theorem p25860713167 : Nat.Prime 25860713167 :=
  certified 25860713167 6 35 [2, 3, 3, 163, 8814149]
    ⟨p2, p3, p3, p163, p8814149⟩ (by decide +kernel)

theorem p25865967229 : Nat.Prime 25865967229 :=
  certified 25865967229 2 35 [2, 2, 3, 17, 269, 471353]
    ⟨p2, p2, p3, p17, p269, p471353⟩ (by decide +kernel)

theorem p25869827273 : Nat.Prime 25869827273 :=
  certified 25869827273 3 35 [2, 2, 2, 79, 137, 509, 587]
    ⟨p2, p2, p2, p79, p137, p509, p587⟩ (by decide +kernel)

theorem p25870182427 : Nat.Prime 25870182427 :=
  certified 25870182427 2 35 [2, 3, 3, 11, 11083, 11789]
    ⟨p2, p3, p3, p11, p11083, p11789⟩ (by decide +kernel)

theorem p25881409117 : Nat.Prime 25881409117 :=
  certified 25881409117 5 35 [2, 2, 3, 3, 3, 239642677]
    ⟨p2, p2, p3, p3, p3, p239642677⟩ (by decide +kernel)

theorem p25882052629 : Nat.Prime 25882052629 :=
  certified 25882052629 2 35 [2, 2, 3, 17, 23, 5516209]
    ⟨p2, p2, p3, p17, p23, p5516209⟩ (by decide +kernel)

theorem p25883339161 : Nat.Prime 25883339161 :=
  certified 25883339161 29 35 [2, 2, 2, 3, 5, 7, 43, 383, 1871]
    ⟨p2, p2, p2, p3, p5, p7, p43, p383, p1871⟩ (by decide +kernel)

theorem p25888649089 : Nat.Prime 25888649089 :=
  certified 25888649089 11 35 [2, 2, 2, 2, 2, 2, 2, 3, 419, 160903]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p419, p160903⟩ (by decide +kernel)

theorem p25891061029 : Nat.Prime 25891061029 :=
  certified 25891061029 2 35 [2, 2, 3, 7, 293, 727, 1447]
    ⟨p2, p2, p3, p7, p293, p727, p1447⟩ (by decide +kernel)

theorem p25899430477 : Nat.Prime 25899430477 :=
  certified 25899430477 6 35 [2, 2, 3, 211, 1447, 7069]
    ⟨p2, p2, p3, p211, p1447, p7069⟩ (by decide +kernel)

theorem p25903587173 : Nat.Prime 25903587173 :=
  certified 25903587173 2 35 [2, 2, 43, 2161, 69691]
    ⟨p2, p2, p43, p2161, p69691⟩ (by decide +kernel)

theorem p25904327671 : Nat.Prime 25904327671 :=
  certified 25904327671 3 35 [2, 3, 3, 5, 13, 41, 41, 13171]
    ⟨p2, p3, p3, p5, p13, p41, p41, p13171⟩ (by decide +kernel)

theorem p25905063439 : Nat.Prime 25905063439 :=
  certified 25905063439 3 35 [2, 3, 3, 3, 3, 23, 1987, 3499]
    ⟨p2, p3, p3, p3, p3, p23, p1987, p3499⟩ (by decide +kernel)

theorem p25910374561 : Nat.Prime 25910374561 :=
  certified 25910374561 39 35 [2, 2, 2, 2, 2, 3, 5, 7, 17, 479, 947]
    ⟨p2, p2, p2, p2, p2, p3, p5, p7, p17, p479, p947⟩ (by decide +kernel)

theorem p25917897917 : Nat.Prime 25917897917 :=
  certified 25917897917 2 35 [2, 2, 43, 857, 175829]
    ⟨p2, p2, p43, p857, p175829⟩ (by decide +kernel)

theorem p25921555241 : Nat.Prime 25921555241 :=
  certified 25921555241 3 35 [2, 2, 2, 5, 7, 6197, 14939]
    ⟨p2, p2, p2, p5, p7, p6197, p14939⟩ (by decide +kernel)

theorem p25925238893 : Nat.Prime 25925238893 :=
  certified 25925238893 2 35 [2, 2, 7, 7, 293, 451439]
    ⟨p2, p2, p7, p7, p293, p451439⟩ (by decide +kernel)

theorem p25940001457 : Nat.Prime 25940001457 :=
  certified 25940001457 11 35 [2, 2, 2, 2, 3, 3, 2237, 80527]
    ⟨p2, p2, p2, p2, p3, p3, p2237, p80527⟩ (by decide +kernel)

theorem p25943867021 : Nat.Prime 25943867021 :=
  certified 25943867021 3 35 [2, 2, 5, 79, 251, 65419]
    ⟨p2, p2, p5, p79, p251, p65419⟩ (by decide +kernel)

theorem p25947786583 : Nat.Prime 25947786583 :=
  certified 25947786583 5 35 [2, 3, 3, 19, 23, 157, 21011]
    ⟨p2, p3, p3, p19, p23, p157, p21011⟩ (by decide +kernel)

theorem p25949021491 : Nat.Prime 25949021491 :=
  certified 25949021491 3 35 [2, 3, 3, 3, 3, 5, 7, 227, 20161]
    ⟨p2, p3, p3, p3, p3, p5, p7, p227, p20161⟩ (by decide +kernel)

theorem p25950954647 : Nat.Prime 25950954647 :=
  certified 25950954647 5 35 [2, 61, 167, 1273729]
    ⟨p2, p61, p167, p1273729⟩ (by decide +kernel)

theorem p25960621117 : Nat.Prime 25960621117 :=
  certified 25960621117 5 35 [2, 2, 3, 39157, 55249]
    ⟨p2, p2, p3, p39157, p55249⟩ (by decide +kernel)

theorem p25965132707 : Nat.Prime 25965132707 :=
  certified 25965132707 2 35 [2, 31, 3697, 113279]
    ⟨p2, p31, p3697, p113279⟩ (by decide +kernel)

theorem p25966421879 : Nat.Prime 25966421879 :=
  certified 25966421879 13 35 [2, 193, 1823, 36901]
    ⟨p2, p193, p1823, p36901⟩ (by decide +kernel)

theorem p25974619717 : Nat.Prime 25974619717 :=
  certified 25974619717 2 35 [2, 2, 3, 23, 3527, 26683]
    ⟨p2, p2, p3, p23, p3527, p26683⟩ (by decide +kernel)

theorem p25974801863 : Nat.Prime 25974801863 :=
  certified 25974801863 5 35 [2, 3299, 3936769]
    ⟨p2, p3299, p3936769⟩ (by decide +kernel)

theorem p25996080049 : Nat.Prime 25996080049 :=
  certified 25996080049 17 35 [2, 2, 2, 2, 3, 541585001]
    ⟨p2, p2, p2, p2, p3, p541585001⟩ (by decide +kernel)

theorem p26001948527 : Nat.Prime 26001948527 :=
  certified 26001948527 5 35 [2, 607, 21418409]
    ⟨p2, p607, p21418409⟩ (by decide +kernel)

theorem p26003808361 : Nat.Prime 26003808361 :=
  certified 26003808361 7 35 [2, 2, 2, 3, 3, 5, 2969, 24329]
    ⟨p2, p2, p2, p3, p3, p5, p2969, p24329⟩ (by decide +kernel)

theorem p26007045287 : Nat.Prime 26007045287 :=
  certified 26007045287 5 35 [2, 107, 373, 325813]
    ⟨p2, p107, p373, p325813⟩ (by decide +kernel)

theorem p26011560721 : Nat.Prime 26011560721 :=
  certified 26011560721 37 35 [2, 2, 2, 2, 3, 5, 2939, 36877]
    ⟨p2, p2, p2, p2, p3, p5, p2939, p36877⟩ (by decide +kernel)

theorem p26018657569 : Nat.Prime 26018657569 :=
  certified 26018657569 13 35 [2, 2, 2, 2, 2, 3, 3, 3, 107, 229, 1229]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p107, p229, p1229⟩ (by decide +kernel)

theorem p26022734971 : Nat.Prime 26022734971 :=
  certified 26022734971 3 35 [2, 3, 5, 19, 113, 404017]
    ⟨p2, p3, p5, p19, p113, p404017⟩ (by decide +kernel)

theorem p26025110149 : Nat.Prime 26025110149 :=
  certified 26025110149 6 35 [2, 2, 3, 1399, 1550221]
    ⟨p2, p2, p3, p1399, p1550221⟩ (by decide +kernel)

theorem p26027738909 : Nat.Prime 26027738909 :=
  certified 26027738909 2 35 [2, 2, 167, 38963681]
    ⟨p2, p2, p167, p38963681⟩ (by decide +kernel)

theorem p26028336827 : Nat.Prime 26028336827 :=
  certified 26028336827 2 35 [2, 5009, 2598157]
    ⟨p2, p5009, p2598157⟩ (by decide +kernel)

theorem p26038017757 : Nat.Prime 26038017757 :=
  certified 26038017757 6 35 [2, 2, 3, 3, 3, 101, 1187, 2011]
    ⟨p2, p2, p3, p3, p3, p101, p1187, p2011⟩ (by decide +kernel)

theorem p26052219647 : Nat.Prime 26052219647 :=
  certified 26052219647 5 35 [2, 23, 566352601]
    ⟨p2, p23, p566352601⟩ (by decide +kernel)

theorem p26058358969 : Nat.Prime 26058358969 :=
  certified 26058358969 13 35 [2, 2, 2, 3, 1085764957]
    ⟨p2, p2, p2, p3, p1085764957⟩ (by decide +kernel)

theorem p26065363949 : Nat.Prime 26065363949 :=
  certified 26065363949 2 35 [2, 2, 13, 1327, 377737]
    ⟨p2, p2, p13, p1327, p377737⟩ (by decide +kernel)

theorem p26067071201 : Nat.Prime 26067071201 :=
  certified 26067071201 3 35 [2, 2, 2, 2, 2, 5, 5, 3229, 10091]
    ⟨p2, p2, p2, p2, p2, p5, p5, p3229, p10091⟩ (by decide +kernel)

theorem p26069008153 : Nat.Prime 26069008153 :=
  certified 26069008153 7 35 [2, 2, 2, 3, 11, 263, 307, 1223]
    ⟨p2, p2, p2, p3, p11, p263, p307, p1223⟩ (by decide +kernel)

theorem p26072883797 : Nat.Prime 26072883797 :=
  certified 26072883797 2 35 [2, 2, 239, 27272891]
    ⟨p2, p2, p239, p27272891⟩ (by decide +kernel)

theorem p26088091243 : Nat.Prime 26088091243 :=
  certified 26088091243 3 35 [2, 3, 59, 569, 129517]
    ⟨p2, p3, p59, p569, p129517⟩ (by decide +kernel)

theorem p26089033433 : Nat.Prime 26089033433 :=
  certified 26089033433 3 35 [2, 2, 2, 7, 11, 83, 139, 3671]
    ⟨p2, p2, p2, p7, p11, p83, p139, p3671⟩ (by decide +kernel)

theorem p26097214259 : Nat.Prime 26097214259 :=
  certified 26097214259 2 35 [2, 71, 479, 383681]
    ⟨p2, p71, p479, p383681⟩ (by decide +kernel)

theorem p26100933511 : Nat.Prime 26100933511 :=
  certified 26100933511 3 35 [2, 3, 5, 17, 29, 619, 2851]
    ⟨p2, p3, p5, p17, p29, p619, p2851⟩ (by decide +kernel)

theorem p26101956719 : Nat.Prime 26101956719 :=
  certified 26101956719 11 35 [2, 131, 99625789]
    ⟨p2, p131, p99625789⟩ (by decide +kernel)

theorem p26102118277 : Nat.Prime 26102118277 :=
  certified 26102118277 14 35 [2, 2, 3, 3, 13, 13, 29, 239, 619]
    ⟨p2, p2, p3, p3, p13, p13, p29, p239, p619⟩ (by decide +kernel)

theorem p26104541737 : Nat.Prime 26104541737 :=
  certified 26104541737 5 35 [2, 2, 2, 3, 7, 13, 13, 239, 3847]
    ⟨p2, p2, p2, p3, p7, p13, p13, p239, p3847⟩ (by decide +kernel)

theorem p26106180389 : Nat.Prime 26106180389 :=
  certified 26106180389 2 35 [2, 2, 23321, 279857]
    ⟨p2, p2, p23321, p279857⟩ (by decide +kernel)

theorem p26110744249 : Nat.Prime 26110744249 :=
  certified 26110744249 11 35 [2, 2, 2, 3, 463, 2349779]
    ⟨p2, p2, p2, p3, p463, p2349779⟩ (by decide +kernel)

theorem p26111651273 : Nat.Prime 26111651273 :=
  certified 26111651273 3 35 [2, 2, 2, 7, 29, 43, 199, 1879]
    ⟨p2, p2, p2, p7, p29, p43, p199, p1879⟩ (by decide +kernel)

theorem p26119893067 : Nat.Prime 26119893067 :=
  certified 26119893067 2 35 [2, 3, 17, 19, 3169, 4253]
    ⟨p2, p3, p17, p19, p3169, p4253⟩ (by decide +kernel)

theorem p26125697501 : Nat.Prime 26125697501 :=
  certified 26125697501 3 35 [2, 2, 5, 5, 5, 5, 7, 7, 419, 509]
    ⟨p2, p2, p5, p5, p5, p5, p7, p7, p419, p509⟩ (by decide +kernel)

theorem p26126571841 : Nat.Prime 26126571841 :=
  certified 26126571841 7 35 [2, 2, 2, 2, 2, 2, 3, 5, 31, 877909]
    ⟨p2, p2, p2, p2, p2, p2, p3, p5, p31, p877909⟩ (by decide +kernel)

theorem p26141392469 : Nat.Prime 26141392469 :=
  certified 26141392469 2 35 [2, 2, 101, 1907, 33931]
    ⟨p2, p2, p101, p1907, p33931⟩ (by decide +kernel)

theorem p26150031277 : Nat.Prime 26150031277 :=
  certified 26150031277 2 35 [2, 2, 3, 31, 379, 185477]
    ⟨p2, p2, p3, p31, p379, p185477⟩ (by decide +kernel)

theorem p26151385453 : Nat.Prime 26151385453 :=
  certified 26151385453 2 35 [2, 2, 3, 19, 10639, 10781]
    ⟨p2, p2, p3, p19, p10639, p10781⟩ (by decide +kernel)

theorem p26152387901 : Nat.Prime 26152387901 :=
  certified 26152387901 3 35 [2, 2, 5, 5, 261523879]
    ⟨p2, p2, p5, p5, p261523879⟩ (by decide +kernel)

theorem p26155468349 : Nat.Prime 26155468349 :=
  certified 26155468349 2 35 [2, 2, 23, 163, 653, 2671]
    ⟨p2, p2, p23, p163, p653, p2671⟩ (by decide +kernel)

theorem p26156269417 : Nat.Prime 26156269417 :=
  certified 26156269417 5 35 [2, 2, 2, 3, 193, 419, 13477]
    ⟨p2, p2, p2, p3, p193, p419, p13477⟩ (by decide +kernel)

theorem p26166160667 : Nat.Prime 26166160667 :=
  certified 26166160667 2 35 [2, 193, 4567, 14843]
    ⟨p2, p193, p4567, p14843⟩ (by decide +kernel)

theorem p26166897161 : Nat.Prime 26166897161 :=
  certified 26166897161 3 35 [2, 2, 2, 5, 17599, 37171]
    ⟨p2, p2, p2, p5, p17599, p37171⟩ (by decide +kernel)

theorem p26170503509 : Nat.Prime 26170503509 :=
  certified 26170503509 2 35 [2, 2, 6542625877]
    ⟨p2, p2, p6542625877⟩ (by decide +kernel)

theorem p26172444839 : Nat.Prime 26172444839 :=
  certified 26172444839 7 35 [2, 37, 16319, 21673]
    ⟨p2, p37, p16319, p21673⟩ (by decide +kernel)

theorem p26173738993 : Nat.Prime 26173738993 :=
  certified 26173738993 5 35 [2, 2, 2, 2, 3, 167, 3265187]
    ⟨p2, p2, p2, p2, p3, p167, p3265187⟩ (by decide +kernel)

theorem p26178059119 : Nat.Prime 26178059119 :=
  certified 26178059119 3 35 [2, 3, 71, 3947, 15569]
    ⟨p2, p3, p71, p3947, p15569⟩ (by decide +kernel)

theorem p26188220939 : Nat.Prime 26188220939 :=
  certified 26188220939 2 35 [2, 11, 11, 11, 9837799]
    ⟨p2, p11, p11, p11, p9837799⟩ (by decide +kernel)

theorem p26189272553 : Nat.Prime 26189272553 :=
  certified 26189272553 3 35 [2, 2, 2, 23, 1759, 80917]
    ⟨p2, p2, p2, p23, p1759, p80917⟩ (by decide +kernel)

theorem p26196010873 : Nat.Prime 26196010873 :=
  certified 26196010873 5 35 [2, 2, 2, 3, 17, 73, 879533]
    ⟨p2, p2, p2, p3, p17, p73, p879533⟩ (by decide +kernel)

theorem p26201573137 : Nat.Prime 26201573137 :=
  certified 26201573137 7 35 [2, 2, 2, 2, 3, 3, 17, 23, 23, 20233]
    ⟨p2, p2, p2, p2, p3, p3, p17, p23, p23, p20233⟩ (by decide +kernel)

theorem p26204810197 : Nat.Prime 26204810197 :=
  certified 26204810197 2 35 [2, 2, 3, 2183734183]
    ⟨p2, p2, p3, p2183734183⟩ (by decide +kernel)

theorem p26205458159 : Nat.Prime 26205458159 :=
  certified 26205458159 11 35 [2, 11, 23, 51789443]
    ⟨p2, p11, p23, p51789443⟩ (by decide +kernel)

theorem p26212990607 : Nat.Prime 26212990607 :=
  certified 26212990607 5 35 [2, 11, 11, 108318143]
    ⟨p2, p11, p11, p108318143⟩ (by decide +kernel)

theorem p26213891203 : Nat.Prime 26213891203 :=
  certified 26213891203 13 35 [2, 3, 3, 37, 47, 837451]
    ⟨p2, p3, p3, p37, p47, p837451⟩ (by decide +kernel)

theorem p26218212623 : Nat.Prime 26218212623 :=
  certified 26218212623 5 35 [2, 7, 25339, 73907]
    ⟨p2, p7, p25339, p73907⟩ (by decide +kernel)

theorem p26230069847 : Nat.Prime 26230069847 :=
  certified 26230069847 5 35 [2, 59077, 221999]
    ⟨p2, p59077, p221999⟩ (by decide +kernel)

theorem p26233956953 : Nat.Prime 26233956953 :=
  certified 26233956953 3 35 [2, 2, 2, 7, 23, 503, 40493]
    ⟨p2, p2, p2, p7, p23, p503, p40493⟩ (by decide +kernel)

theorem p26234604817 : Nat.Prime 26234604817 :=
  certified 26234604817 5 35 [2, 2, 2, 2, 3, 7, 17, 23, 397, 503]
    ⟨p2, p2, p2, p2, p3, p7, p17, p23, p397, p503⟩ (by decide +kernel)

theorem p26239734173 : Nat.Prime 26239734173 :=
  certified 26239734173 2 35 [2, 2, 53, 53, 173, 13499]
    ⟨p2, p2, p53, p53, p173, p13499⟩ (by decide +kernel)

theorem p26247258497 : Nat.Prime 26247258497 :=
  certified 26247258497 3 35 [2, 2, 2, 2, 2, 2, 2, 23, 487, 18307]
    ⟨p2, p2, p2, p2, p2, p2, p2, p23, p487, p18307⟩ (by decide +kernel)

theorem p26247562967 : Nat.Prime 26247562967 :=
  certified 26247562967 5 35 [2, 2273, 5773771]
    ⟨p2, p2273, p5773771⟩ (by decide +kernel)

theorem p26249508277 : Nat.Prime 26249508277 :=
  certified 26249508277 2 35 [2, 2, 3, 1223, 1788601]
    ⟨p2, p2, p3, p1223, p1788601⟩ (by decide +kernel)

theorem p26252910143 : Nat.Prime 26252910143 :=
  certified 26252910143 5 35 [2, 43, 947, 322351]
    ⟨p2, p43, p947, p322351⟩ (by decide +kernel)

theorem p26261174789 : Nat.Prime 26261174789 :=
  certified 26261174789 2 35 [2, 2, 383, 17141759]
    ⟨p2, p2, p383, p17141759⟩ (by decide +kernel)

theorem p26273492237 : Nat.Prime 26273492237 :=
  certified 26273492237 2 35 [2, 2, 47459, 138401]
    ⟨p2, p2, p47459, p138401⟩ (by decide +kernel)

theorem p26279327713 : Nat.Prime 26279327713 :=
  certified 26279327713 10 35 [2, 2, 2, 2, 2, 3, 11, 103, 307, 787]
    ⟨p2, p2, p2, p2, p2, p3, p11, p103, p307, p787⟩ (by decide +kernel)

theorem p26282570137 : Nat.Prime 26282570137 :=
  certified 26282570137 5 35 [2, 2, 2, 3, 41, 659, 40531]
    ⟨p2, p2, p2, p3, p41, p659, p40531⟩ (by decide +kernel)

theorem p26285438173 : Nat.Prime 26285438173 :=
  certified 26285438173 2 35 [2, 2, 3, 7, 523, 727, 823]
    ⟨p2, p2, p3, p7, p523, p727, p823⟩ (by decide +kernel)

theorem p26292265771 : Nat.Prime 26292265771 :=
  certified 26292265771 2 35 [2, 3, 5, 23, 47, 107, 7577]
    ⟨p2, p3, p5, p23, p47, p107, p7577⟩ (by decide +kernel)

theorem p26298791599 : Nat.Prime 26298791599 :=
  certified 26298791599 3 35 [2, 3, 167, 26246299]
    ⟨p2, p3, p167, p26246299⟩ (by decide +kernel)

theorem p26305447837 : Nat.Prime 26305447837 :=
  certified 26305447837 5 35 [2, 2, 3, 2192120653]
    ⟨p2, p2, p3, p2192120653⟩ (by decide +kernel)

theorem p26311759603 : Nat.Prime 26311759603 :=
  certified 26311759603 2 35 [2, 3, 2131, 2057857]
    ⟨p2, p3, p2131, p2057857⟩ (by decide +kernel)

theorem p26315652661 : Nat.Prime 26315652661 :=
  certified 26315652661 2 35 [2, 2, 3, 5, 11, 39872201]
    ⟨p2, p2, p3, p5, p11, p39872201⟩ (by decide +kernel)

theorem p26323474273 : Nat.Prime 26323474273 :=
  certified 26323474273 5 35 [2, 2, 2, 2, 2, 3, 7927, 34591]
    ⟨p2, p2, p2, p2, p2, p3, p7927, p34591⟩ (by decide +kernel)

theorem p26325386993 : Nat.Prime 26325386993 :=
  certified 26325386993 3 35 [2, 2, 2, 2, 17, 31, 1193, 2617]
    ⟨p2, p2, p2, p2, p17, p31, p1193, p2617⟩ (by decide +kernel)

theorem p26327333597 : Nat.Prime 26327333597 :=
  certified 26327333597 2 35 [2, 2, 43, 7451, 20543]
    ⟨p2, p2, p43, p7451, p20543⟩ (by decide +kernel)

theorem p26329281001 : Nat.Prime 26329281001 :=
  certified 26329281001 37 35 [2, 2, 2, 3, 5, 5, 5, 11, 59, 13523]
    ⟨p2, p2, p2, p3, p5, p5, p5, p11, p59, p13523⟩ (by decide +kernel)

theorem p26331228317 : Nat.Prime 26331228317 :=
  certified 26331228317 2 35 [2, 2, 20641, 318919]
    ⟨p2, p2, p20641, p318919⟩ (by decide +kernel)

theorem p26334821269 : Nat.Prime 26334821269 :=
  certified 26334821269 2 35 [2, 2, 3, 3, 7, 7, 863, 17299]
    ⟨p2, p2, p3, p3, p7, p7, p863, p17299⟩ (by decide +kernel)

theorem p26336731523 : Nat.Prime 26336731523 :=
  certified 26336731523 2 35 [2, 13168365761]
    ⟨p2, p13168365761⟩ (by decide +kernel)

theorem p26337069929 : Nat.Prime 26337069929 :=
  certified 26337069929 6 35 [2, 2, 2, 13, 79, 79, 40577]
    ⟨p2, p2, p2, p13, p79, p79, p40577⟩ (by decide +kernel)

theorem p26347136857 : Nat.Prime 26347136857 :=
  certified 26347136857 5 35 [2, 2, 2, 3, 1181, 929549]
    ⟨p2, p2, p2, p3, p1181, p929549⟩ (by decide +kernel)

theorem p26348645651 : Nat.Prime 26348645651 :=
  certified 26348645651 2 35 [2, 5, 5, 617, 854089]
    ⟨p2, p5, p5, p617, p854089⟩ (by decide +kernel)

theorem p26355249623 : Nat.Prime 26355249623 :=
  certified 26355249623 5 35 [2, 13, 167, 6069841]
    ⟨p2, p13, p167, p6069841⟩ (by decide +kernel)

theorem p26356099559 : Nat.Prime 26356099559 :=
  certified 26356099559 11 35 [2, 1399, 9419621]
    ⟨p2, p1399, p9419621⟩ (by decide +kernel)

theorem p26358309599 : Nat.Prime 26358309599 :=
  certified 26358309599 13 35 [2, 89, 148080391]
    ⟨p2, p89, p148080391⟩ (by decide +kernel)

theorem p26366777257 : Nat.Prime 26366777257 :=
  certified 26366777257 10 35 [2, 2, 2, 3, 113, 479, 20297]
    ⟨p2, p2, p2, p3, p113, p479, p20297⟩ (by decide +kernel)

theorem p26370187243 : Nat.Prime 26370187243 :=
  certified 26370187243 5 35 [2, 3, 7, 3727, 168463]
    ⟨p2, p3, p7, p3727, p168463⟩ (by decide +kernel)

theorem p26383531969 : Nat.Prime 26383531969 :=
  certified 26383531969 13 35 [2, 2, 2, 2, 2, 2, 3, 3, 47, 109, 8941]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p47, p109, p8941⟩ (by decide +kernel)

theorem p26386428701 : Nat.Prime 26386428701 :=
  certified 26386428701 2 35 [2, 2, 5, 5, 16187, 16301]
    ⟨p2, p2, p5, p5, p16187, p16301⟩ (by decide +kernel)

theorem p26390164903 : Nat.Prime 26390164903 :=
  certified 26390164903 7 35 [2, 3, 23, 31, 83, 74323]
    ⟨p2, p3, p23, p31, p83, p74323⟩ (by decide +kernel)

theorem p26390327377 : Nat.Prime 26390327377 :=
  certified 26390327377 13 35 [2, 2, 2, 2, 3, 7, 967, 81223]
    ⟨p2, p2, p2, p2, p3, p7, p967, p81223⟩ (by decide +kernel)

theorem p26392276753 : Nat.Prime 26392276753 :=
  certified 26392276753 10 35 [2, 2, 2, 2, 3, 549839099]
    ⟨p2, p2, p2, p2, p3, p549839099⟩ (by decide +kernel)

theorem p26405283907 : Nat.Prime 26405283907 :=
  certified 26405283907 3 35 [2, 3, 3, 3, 23, 21260293]
    ⟨p2, p3, p3, p3, p23, p21260293⟩ (by decide +kernel)

theorem p26411773253 : Nat.Prime 26411773253 :=
  certified 26411773253 2 35 [2, 2, 863, 7651151]
    ⟨p2, p2, p863, p7651151⟩ (by decide +kernel)

theorem p26424778153 : Nat.Prime 26424778153 :=
  certified 26424778153 5 35 [2, 2, 2, 3, 4049, 271927]
    ⟨p2, p2, p2, p3, p4049, p271927⟩ (by decide +kernel)

theorem p26427976721 : Nat.Prime 26427976721 :=
  certified 26427976721 3 35 [2, 2, 2, 2, 5, 61, 409, 13241]
    ⟨p2, p2, p2, p2, p5, p61, p409, p13241⟩ (by decide +kernel)

theorem p26452194121 : Nat.Prime 26452194121 :=
  certified 26452194121 14 35 [2, 2, 2, 3, 3, 5, 11, 109, 61283]
    ⟨p2, p2, p2, p3, p3, p5, p11, p109, p61283⟩ (by decide +kernel)

theorem p26456161057 : Nat.Prime 26456161057 :=
  certified 26456161057 5 35 [2, 2, 2, 2, 2, 3, 13, 17, 23, 54217]
    ⟨p2, p2, p2, p2, p2, p3, p13, p17, p23, p54217⟩ (by decide +kernel)

theorem p26456248699 : Nat.Prime 26456248699 :=
  certified 26456248699 2 35 [2, 3, 11, 19, 21097487]
    ⟨p2, p3, p11, p19, p21097487⟩ (by decide +kernel)

theorem p26463805657 : Nat.Prime 26463805657 :=
  certified 26463805657 5 35 [2, 2, 2, 3, 83, 103, 128981]
    ⟨p2, p2, p2, p3, p83, p103, p128981⟩ (by decide +kernel)

theorem p26465758393 : Nat.Prime 26465758393 :=
  certified 26465758393 5 35 [2, 2, 2, 3, 2741, 402313]
    ⟨p2, p2, p2, p3, p2741, p402313⟩ (by decide +kernel)

theorem p26474218679 : Nat.Prime 26474218679 :=
  certified 26474218679 19 35 [2, 23, 23, 227, 110233]
    ⟨p2, p23, p23, p227, p110233⟩ (by decide +kernel)

theorem p26480074909 : Nat.Prime 26480074909 :=
  certified 26480074909 6 35 [2, 2, 3, 7, 7, 389, 115769]
    ⟨p2, p2, p3, p7, p7, p389, p115769⟩ (by decide +kernel)

theorem p26482126927 : Nat.Prime 26482126927 :=
  certified 26482126927 3 35 [2, 3, 19, 73, 571, 5573]
    ⟨p2, p3, p19, p73, p571, p5573⟩ (by decide +kernel)

theorem p26483981941 : Nat.Prime 26483981941 :=
  certified 26483981941 2 35 [2, 2, 3, 3, 3, 3, 3, 5, 13, 419183]
    ⟨p2, p2, p3, p3, p3, p3, p3, p5, p13, p419183⟩ (by decide +kernel)

theorem p26486527567 : Nat.Prime 26486527567 :=
  certified 26486527567 3 35 [2, 3, 137, 32222053]
    ⟨p2, p3, p137, p32222053⟩ (by decide +kernel)

theorem p26487236833 : Nat.Prime 26487236833 :=
  certified 26487236833 13 35 [2, 2, 2, 2, 2, 3, 7, 1453, 27127]
    ⟨p2, p2, p2, p2, p2, p3, p7, p1453, p27127⟩ (by decide +kernel)

theorem p26497002839 : Nat.Prime 26497002839 :=
  certified 26497002839 13 35 [2, 55619, 238201]
    ⟨p2, p55619, p238201⟩ (by decide +kernel)

theorem p26500909657 : Nat.Prime 26500909657 :=
  certified 26500909657 10 35 [2, 2, 2, 3, 13, 2087, 40699]
    ⟨p2, p2, p2, p3, p13, p2087, p40699⟩ (by decide +kernel)

theorem p26501827691 : Nat.Prime 26501827691 :=
  certified 26501827691 2 35 [2, 5, 13, 241, 845893]
    ⟨p2, p5, p13, p241, p845893⟩ (by decide +kernel)

theorem p26513283229 : Nat.Prime 26513283229 :=
  certified 26513283229 2 35 [2, 2, 3, 2209440269]
    ⟨p2, p2, p3, p2209440269⟩ (by decide +kernel)

theorem p26515497607 : Nat.Prime 26515497607 :=
  certified 26515497607 3 35 [2, 3, 13, 23, 23, 642613]
    ⟨p2, p3, p13, p23, p23, p642613⟩ (by decide +kernel)

theorem p26521099597 : Nat.Prime 26521099597 :=
  certified 26521099597 2 35 [2, 2, 3, 3, 3, 245565737]
    ⟨p2, p2, p3, p3, p3, p245565737⟩ (by decide +kernel)

theorem p26523053701 : Nat.Prime 26523053701 :=
  certified 26523053701 6 35 [2, 2, 3, 5, 5, 11, 13, 618253]
    ⟨p2, p2, p3, p5, p5, p11, p13, p618253⟩ (by decide +kernel)

theorem p26528488139 : Nat.Prime 26528488139 :=
  certified 26528488139 2 35 [2, 71, 569, 328331]
    ⟨p2, p71, p569, p328331⟩ (by decide +kernel)

theorem p26528745461 : Nat.Prime 26528745461 :=
  certified 26528745461 3 35 [2, 2, 5, 7, 4987, 37997]
    ⟨p2, p2, p5, p7, p4987, p37997⟩ (by decide +kernel)

theorem p26530220153 : Nat.Prime 26530220153 :=
  certified 26530220153 3 35 [2, 2, 2, 43, 947, 81439]
    ⟨p2, p2, p2, p43, p947, p81439⟩ (by decide +kernel)

theorem p26533314979 : Nat.Prime 26533314979 :=
  certified 26533314979 10 35 [2, 3, 17, 19, 1597, 8573]
    ⟨p2, p3, p17, p19, p1597, p8573⟩ (by decide +kernel)

theorem p26538690641 : Nat.Prime 26538690641 :=
  certified 26538690641 3 35 [2, 2, 2, 2, 5, 7, 11, 1481, 2909]
    ⟨p2, p2, p2, p2, p5, p7, p11, p1481, p2909⟩ (by decide +kernel)

theorem p26541524939 : Nat.Prime 26541524939 :=
  certified 26541524939 2 35 [2, 43, 308622383]
    ⟨p2, p43, p308622383⟩ (by decide +kernel)

theorem p26541948793 : Nat.Prime 26541948793 :=
  certified 26541948793 10 35 [2, 2, 2, 3, 1105914533]
    ⟨p2, p2, p2, p3, p1105914533⟩ (by decide +kernel)

theorem p26554514957 : Nat.Prime 26554514957 :=
  certified 26554514957 2 35 [2, 2, 6638628739]
    ⟨p2, p2, p6638628739⟩ (by decide +kernel)

theorem p26556586283 : Nat.Prime 26556586283 :=
  certified 26556586283 2 35 [2, 2011, 6602831]
    ⟨p2, p2011, p6602831⟩ (by decide +kernel)

theorem p26559546833 : Nat.Prime 26559546833 :=
  certified 26559546833 5 35 [2, 2, 2, 2, 7, 7, 13, 1567, 1663]
    ⟨p2, p2, p2, p2, p7, p7, p13, p1567, p1663⟩ (by decide +kernel)

theorem p26562523007 : Nat.Prime 26562523007 :=
  certified 26562523007 5 35 [2, 449, 29579647]
    ⟨p2, p449, p29579647⟩ (by decide +kernel)

theorem p26565414101 : Nat.Prime 26565414101 :=
  certified 26565414101 3 35 [2, 2, 5, 5, 265654141]
    ⟨p2, p2, p5, p5, p265654141⟩ (by decide +kernel)

theorem p26588823557 : Nat.Prime 26588823557 :=
  certified 26588823557 2 35 [2, 2, 1721, 3862409]
    ⟨p2, p2, p1721, p3862409⟩ (by decide +kernel)

theorem p26588889697 : Nat.Prime 26588889697 :=
  certified 26588889697 5 35 [2, 2, 2, 2, 2, 3, 43, 79, 81533]
    ⟨p2, p2, p2, p2, p2, p3, p43, p79, p81533⟩ (by decide +kernel)

theorem p26589541949 : Nat.Prime 26589541949 :=
  certified 26589541949 2 35 [2, 2, 6647385487]
    ⟨p2, p2, p6647385487⟩ (by decide +kernel)

theorem p26599621583 : Nat.Prime 26599621583 :=
  certified 26599621583 5 35 [2, 5233, 2541527]
    ⟨p2, p5233, p2541527⟩ (by decide +kernel)

theorem p26603947813 : Nat.Prime 26603947813 :=
  certified 26603947813 6 35 [2, 2, 3, 13, 61, 139, 20113]
    ⟨p2, p2, p3, p13, p61, p139, p20113⟩ (by decide +kernel)

theorem p26621953763 : Nat.Prime 26621953763 :=
  certified 26621953763 2 35 [2, 31, 8447, 50833]
    ⟨p2, p31, p8447, p50833⟩ (by decide +kernel)

theorem p26628038753 : Nat.Prime 26628038753 :=
  certified 26628038753 5 35 [2, 2, 2, 2, 2, 7, 31, 47, 83, 983]
    ⟨p2, p2, p2, p2, p2, p7, p31, p47, p83, p983⟩ (by decide +kernel)

theorem p26631432029 : Nat.Prime 26631432029 :=
  certified 26631432029 2 35 [2, 2, 11251, 591757]
    ⟨p2, p2, p11251, p591757⟩ (by decide +kernel)

theorem p26641747507 : Nat.Prime 26641747507 :=
  certified 26641747507 2 35 [2, 3, 11, 17, 1481, 16033]
    ⟨p2, p3, p11, p17, p1481, p16033⟩ (by decide +kernel)

theorem p26650235923 : Nat.Prime 26650235923 :=
  certified 26650235923 2 35 [2, 3, 101, 43977287]
    ⟨p2, p3, p101, p43977287⟩ (by decide +kernel)

theorem p26669176187 : Nat.Prime 26669176187 :=
  certified 26669176187 2 35 [2, 31, 9791, 43933]
    ⟨p2, p31, p9791, p43933⟩ (by decide +kernel)

theorem p26669666167 : Nat.Prime 26669666167 :=
  certified 26669666167 5 35 [2, 3, 11, 13, 571, 54437]
    ⟨p2, p3, p11, p13, p571, p54437⟩ (by decide +kernel)

theorem p26669829479 : Nat.Prime 26669829479 :=
  certified 26669829479 13 35 [2, 1009, 2543, 5197]
    ⟨p2, p1009, p2543, p5197⟩ (by decide +kernel)

theorem p26673748987 : Nat.Prime 26673748987 :=
  certified 26673748987 2 35 [2, 3, 17, 261507343]
    ⟨p2, p3, p17, p261507343⟩ (by decide +kernel)

theorem p26675708707 : Nat.Prime 26675708707 :=
  certified 26675708707 2 35 [2, 3, 3, 23, 64434079]
    ⟨p2, p3, p3, p23, p64434079⟩ (by decide +kernel)

theorem p26683603651 : Nat.Prime 26683603651 :=
  certified 26683603651 2 35 [2, 3, 3, 5, 5, 11, 11, 490057]
    ⟨p2, p3, p3, p5, p5, p11, p11, p490057⟩ (by decide +kernel)

theorem p26700292657 : Nat.Prime 26700292657 :=
  certified 26700292657 7 35 [2, 2, 2, 2, 3, 3, 3, 61806233]
    ⟨p2, p2, p2, p2, p3, p3, p3, p61806233⟩ (by decide +kernel)

theorem p26702501269 : Nat.Prime 26702501269 :=
  certified 26702501269 6 35 [2, 2, 3, 23, 96748193]
    ⟨p2, p2, p3, p23, p96748193⟩ (by decide +kernel)

theorem p26704257409 : Nat.Prime 26704257409 :=
  certified 26704257409 13 35 [2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 1220041]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p19, p1220041⟩ (by decide +kernel)

theorem p26705115709 : Nat.Prime 26705115709 :=
  certified 26705115709 2 35 [2, 2, 3, 37, 60146657]
    ⟨p2, p2, p3, p37, p60146657⟩ (by decide +kernel)

theorem p26710443547 : Nat.Prime 26710443547 :=
  certified 26710443547 2 35 [2, 3, 32687, 136193]
    ⟨p2, p3, p32687, p136193⟩ (by decide +kernel)

theorem p26715243469 : Nat.Prime 26715243469 :=
  certified 26715243469 2 35 [2, 2, 3, 29, 2203, 34847]
    ⟨p2, p2, p3, p29, p2203, p34847⟩ (by decide +kernel)

theorem p26715542911 : Nat.Prime 26715542911 :=
  certified 26715542911 3 35 [2, 3, 5, 7, 331, 467, 823]
    ⟨p2, p3, p5, p7, p331, p467, p823⟩ (by decide +kernel)

theorem p26726037341 : Nat.Prime 26726037341 :=
  certified 26726037341 2 35 [2, 2, 5, 887, 941, 1601]
    ⟨p2, p2, p5, p887, p941, p1601⟩ (by decide +kernel)

theorem p26738853073 : Nat.Prime 26738853073 :=
  certified 26738853073 10 35 [2, 2, 2, 2, 3, 9377, 59407]
    ⟨p2, p2, p2, p2, p3, p9377, p59407⟩ (by decide +kernel)

theorem p26743457029 : Nat.Prime 26743457029 :=
  certified 26743457029 2 35 [2, 2, 3, 47, 47417477]
    ⟨p2, p2, p3, p47, p47417477⟩ (by decide +kernel)

theorem p26746312753 : Nat.Prime 26746312753 :=
  certified 26746312753 5 35 [2, 2, 2, 2, 3, 3, 3, 3, 89, 461, 503]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p89, p461, p503⟩ (by decide +kernel)

theorem p26756126303 : Nat.Prime 26756126303 :=
  certified 26756126303 5 35 [2, 2389, 5599859]
    ⟨p2, p2389, p5599859⟩ (by decide +kernel)

theorem p26765287189 : Nat.Prime 26765287189 :=
  certified 26765287189 2 35 [2, 2, 3, 7283, 306253]
    ⟨p2, p2, p3, p7283, p306253⟩ (by decide +kernel)

theorem p26771831201 : Nat.Prime 26771831201 :=
  certified 26771831201 3 35 [2, 2, 2, 2, 2, 5, 5, 17, 409, 4813]
    ⟨p2, p2, p2, p2, p2, p5, p5, p17, p409, p4813⟩ (by decide +kernel)

theorem p26779031441 : Nat.Prime 26779031441 :=
  certified 26779031441 3 35 [2, 2, 2, 2, 5, 7, 4091, 11689]
    ⟨p2, p2, p2, p2, p5, p7, p4091, p11689⟩ (by decide +kernel)

theorem p26781175177 : Nat.Prime 26781175177 :=
  certified 26781175177 5 35 [2, 2, 2, 3, 7, 53, 151, 19919]
    ⟨p2, p2, p2, p3, p7, p53, p151, p19919⟩ (by decide +kernel)

theorem p26782931093 : Nat.Prime 26782931093 :=
  certified 26782931093 2 35 [2, 2, 29, 383, 602839]
    ⟨p2, p2, p29, p383, p602839⟩ (by decide +kernel)

theorem p26786166929 : Nat.Prime 26786166929 :=
  certified 26786166929 3 35 [2, 2, 2, 2, 53, 3079, 10259]
    ⟨p2, p2, p2, p2, p53, p3079, p10259⟩ (by decide +kernel)

theorem p26790815021 : Nat.Prime 26790815021 :=
  certified 26790815021 2 35 [2, 2, 5, 1339540751]
    ⟨p2, p2, p5, p1339540751⟩ (by decide +kernel)

theorem p26804731561 : Nat.Prime 26804731561 :=
  certified 26804731561 7 35 [2, 2, 2, 3, 5, 31, 313, 23021]
    ⟨p2, p2, p2, p3, p5, p31, p313, p23021⟩ (by decide +kernel)

theorem p26807904553 : Nat.Prime 26807904553 :=
  certified 26807904553 10 35 [2, 2, 2, 3, 11, 13, 619, 12619]
    ⟨p2, p2, p2, p3, p11, p13, p619, p12619⟩ (by decide +kernel)

theorem p26808495281 : Nat.Prime 26808495281 :=
  certified 26808495281 3 35 [2, 2, 2, 2, 5, 7, 97, 211, 2339]
    ⟨p2, p2, p2, p2, p5, p7, p97, p211, p2339⟩ (by decide +kernel)

theorem p26811115073 : Nat.Prime 26811115073 :=
  certified 26811115073 3 35 [2, 2, 2, 2, 2, 2, 7, 17, 43, 81869]
    ⟨p2, p2, p2, p2, p2, p2, p7, p17, p43, p81869⟩ (by decide +kernel)

theorem p26812937797 : Nat.Prime 26812937797 :=
  certified 26812937797 2 35 [2, 2, 3, 89, 3331, 7537]
    ⟨p2, p2, p3, p89, p3331, p7537⟩ (by decide +kernel)

theorem p26813668691 : Nat.Prime 26813668691 :=
  certified 26813668691 2 35 [2, 5, 73, 36731053]
    ⟨p2, p5, p73, p36731053⟩ (by decide +kernel)

theorem p26814333311 : Nat.Prime 26814333311 :=
  certified 26814333311 17 35 [2, 5, 47, 67, 851519]
    ⟨p2, p5, p47, p67, p851519⟩ (by decide +kernel)

theorem p26823008101 : Nat.Prime 26823008101 :=
  certified 26823008101 31 35 [2, 2, 3, 5, 5, 7, 47, 359, 757]
    ⟨p2, p2, p3, p5, p5, p7, p47, p359, p757⟩ (by decide +kernel)

theorem p26824214357 : Nat.Prime 26824214357 :=
  certified 26824214357 2 35 [2, 2, 53, 71, 1782103]
    ⟨p2, p2, p53, p71, p1782103⟩ (by decide +kernel)

theorem p26824345099 : Nat.Prime 26824345099 :=
  certified 26824345099 10 35 [2, 3, 107, 41782469]
    ⟨p2, p3, p107, p41782469⟩ (by decide +kernel)

theorem p26834043659 : Nat.Prime 26834043659 :=
  certified 26834043659 2 35 [2, 1289, 10408861]
    ⟨p2, p1289, p10408861⟩ (by decide +kernel)

theorem p26836664233 : Nat.Prime 26836664233 :=
  certified 26836664233 5 35 [2, 2, 2, 3, 7, 47, 83, 40949]
    ⟨p2, p2, p2, p3, p7, p47, p83, p40949⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
