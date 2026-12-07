import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S007
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S009
import SquareAdjacentStripPrimesD02S010
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S015
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S021
import SquareAdjacentStripPrimesD02S024
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S040
import SquareAdjacentStripPrimesD02S046
import SquareAdjacentStripPrimesD02S054
import SquareAdjacentStripPrimesD02S055
import SquareAdjacentStripPrimesD02S057
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S002
import SquareAdjacentStripPrimesD03S003
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S012
import SquareAdjacentStripPrimesD03S026
import SquareAdjacentStripPrimesD03S027
import SquareAdjacentStripPrimesD03S028
import SquareAdjacentStripPrimesD03S029
import SquareAdjacentStripPrimesD03S057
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
import SquareAdjacentStripPrimesD04S052
import SquareAdjacentStripPrimesD04S053
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S055
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S060
import SquareAdjacentStripPrimesD04S061
import SquareAdjacentStripPrimesD04S063
import SquareAdjacentStripPrimesD04S070
import SquareAdjacentStripPrimesD04S071
import SquareAdjacentStripPrimesD04S078
import SquareAdjacentStripPrimesD04S079
import SquareAdjacentStripPrimesD04S094
import SquareAdjacentStripPrimesD04S095
import SquareAdjacentStripPrimesD04S096

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p2328471520411 : Nat.Prime 2328471520411 :=
  certified 2328471520411 3 42 [2, 3, 5, 7, 59, 187931519]
    ⟨p2, p3, p5, p7, p59, p187931519⟩ (by decide +kernel)

theorem p2328837758629 : Nat.Prime 2328837758629 :=
  certified 2328837758629 2 42 [2, 2, 3, 37, 5245130087]
    ⟨p2, p2, p3, p37, p5245130087⟩ (by decide +kernel)

theorem p2328892696987 : Nat.Prime 2328892696987 :=
  certified 2328892696987 2 42 [2, 3, 17, 89, 256542487]
    ⟨p2, p3, p17, p89, p256542487⟩ (by decide +kernel)

theorem p2328947635867 : Nat.Prime 2328947635867 :=
  certified 2328947635867 2 42 [2, 3, 373, 401, 2595107]
    ⟨p2, p3, p373, p401, p2595107⟩ (by decide +kernel)

theorem p2329185711877 : Nat.Prime 2329185711877 :=
  certified 2329185711877 5 42 [2, 2, 3, 17, 11417577019]
    ⟨p2, p2, p3, p17, p11417577019⟩ (by decide +kernel)

theorem p2329368854713 : Nat.Prime 2329368854713 :=
  certified 2329368854713 10 42 [2, 2, 2, 3, 17, 709, 8052521]
    ⟨p2, p2, p2, p3, p17, p709, p8052521⟩ (by decide +kernel)

theorem p2329710741317 : Nat.Prime 2329710741317 :=
  certified 2329710741317 2 42 [2, 2, 7, 83203955047]
    ⟨p2, p2, p7, p83203955047⟩ (by decide +kernel)

theorem p2330388483677 : Nat.Prime 2330388483677 :=
  certified 2330388483677 2 42 [2, 2, 11, 11, 521, 9241559]
    ⟨p2, p2, p11, p11, p521, p9241559⟩ (by decide +kernel)

theorem p2330498400397 : Nat.Prime 2330498400397 :=
  certified 2330498400397 2 42 [2, 2, 3, 53, 3664305661]
    ⟨p2, p2, p3, p53, p3664305661⟩ (by decide +kernel)

theorem p2330608316681 : Nat.Prime 2330608316681 :=
  certified 2330608316681 3 42 [2, 2, 2, 5, 7, 113, 193, 381659]
    ⟨p2, p2, p2, p5, p7, p113, p193, p381659⟩ (by decide +kernel)

theorem p2331157936957 : Nat.Prime 2331157936957 :=
  certified 2331157936957 2 42 [2, 2, 3, 17, 953, 11990813]
    ⟨p2, p2, p3, p17, p953, p11990813⟩ (by decide +kernel)

theorem p2331524386487 : Nat.Prime 2331524386487 :=
  certified 2331524386487 5 42 [2, 8053, 144761231]
    ⟨p2, p8053, p144761231⟩ (by decide +kernel)

theorem p2331658757713 : Nat.Prime 2331658757713 :=
  certified 2331658757713 5 42 [2, 2, 2, 2, 3, 29, 89, 18820699]
    ⟨p2, p2, p2, p2, p3, p29, p89, p18820699⟩ (by decide +kernel)

theorem p2331725945999 : Nat.Prime 2331725945999 :=
  certified 2331725945999 7 42 [2, 1165862972999]
    ⟨p2, p1165862972999⟩ (by decide +kernel)

theorem p2332055789387 : Nat.Prime 2332055789387 :=
  certified 2332055789387 2 42 [2, 1166027894693]
    ⟨p2, p1166027894693⟩ (by decide +kernel)

theorem p2332208502587 : Nat.Prime 2332208502587 :=
  certified 2332208502587 2 42 [2, 85531, 13633703]
    ⟨p2, p85531, p13633703⟩ (by decide +kernel)

theorem p2332300132517 : Nat.Prime 2332300132517 :=
  certified 2332300132517 2 42 [2, 2, 139, 1451, 2890961]
    ⟨p2, p2, p139, p1451, p2890961⟩ (by decide +kernel)

theorem p2332684996933 : Nat.Prime 2332684996933 :=
  certified 2332684996933 2 42 [2, 2, 3, 194390416411]
    ⟨p2, p2, p3, p194390416411⟩ (by decide +kernel)

theorem p2333124886847 : Nat.Prime 2333124886847 :=
  certified 2333124886847 5 42 [2, 13, 577, 155520923]
    ⟨p2, p13, p577, p155520923⟩ (by decide +kernel)

theorem p2333326515503 : Nat.Prime 2333326515503 :=
  certified 2333326515503 5 42 [2, 65027, 17941213]
    ⟨p2, p65027, p17941213⟩ (by decide +kernel)

theorem p2333509821887 : Nat.Prime 2333509821887 :=
  certified 2333509821887 5 42 [2, 1166754910943]
    ⟨p2, p1166754910943⟩ (by decide +kernel)

theorem p2333803127021 : Nat.Prime 2333803127021 :=
  certified 2333803127021 2 42 [2, 2, 5, 116690156351]
    ⟨p2, p2, p5, p116690156351⟩ (by decide +kernel)

theorem p2333833680719 : Nat.Prime 2333833680719 :=
  certified 2333833680719 7 42 [2, 647, 22571, 79907]
    ⟨p2, p647, p22571, p79907⟩ (by decide +kernel)

theorem p2334353123873 : Nat.Prime 2334353123873 :=
  certified 2334353123873 5 42 [2, 2, 2, 2, 2, 7, 11, 8681, 109133]
    ⟨p2, p2, p2, p2, p2, p7, p11, p8681, p109133⟩ (by decide +kernel)

theorem p2334481465747 : Nat.Prime 2334481465747 :=
  certified 2334481465747 3 42 [2, 3, 389080244291]
    ⟨p2, p3, p389080244291⟩ (by decide +kernel)

theorem p2334573140749 : Nat.Prime 2334573140749 :=
  certified 2334573140749 2 42 [2, 2, 3, 2297, 84696457]
    ⟨p2, p2, p3, p2297, p84696457⟩ (by decide +kernel)

theorem p2334628146577 : Nat.Prime 2334628146577 :=
  certified 2334628146577 7 42 [2, 2, 2, 2, 3, 11, 97, 179, 254659]
    ⟨p2, p2, p2, p2, p3, p11, p97, p179, p254659⟩ (by decide +kernel)

theorem p2334701488633 : Nat.Prime 2334701488633 :=
  certified 2334701488633 5 42 [2, 2, 2, 3, 103, 944458531]
    ⟨p2, p2, p2, p3, p103, p944458531⟩ (by decide +kernel)

theorem p2335098778601 : Nat.Prime 2335098778601 :=
  certified 2335098778601 3 42 [2, 2, 2, 5, 5, 7, 37, 59, 764053]
    ⟨p2, p2, p2, p5, p5, p7, p37, p59, p764053⟩ (by decide +kernel)

theorem p2335208803133 : Nat.Prime 2335208803133 :=
  certified 2335208803133 2 42 [2, 2, 37, 1217, 12965027]
    ⟨p2, p2, p37, p1217, p12965027⟩ (by decide +kernel)

theorem p2335392183589 : Nat.Prime 2335392183589 :=
  certified 2335392183589 7 42 [2, 2, 3, 194616015299]
    ⟨p2, p2, p3, p194616015299⟩ (by decide +kernel)

theorem p2335483875997 : Nat.Prime 2335483875997 :=
  certified 2335483875997 5 42 [2, 2, 3, 3, 64874552111]
    ⟨p2, p2, p3, p3, p64874552111⟩ (by decide +kernel)

theorem p2336003503139 : Nat.Prime 2336003503139 :=
  certified 2336003503139 2 42 [2, 1168001751569]
    ⟨p2, p1168001751569⟩ (by decide +kernel)

theorem p2336217483959 : Nat.Prime 2336217483959 :=
  certified 2336217483959 7 42 [2, 61, 1021, 18755459]
    ⟨p2, p61, p1021, p18755459⟩ (by decide +kernel)

theorem p2336425359929 : Nat.Prime 2336425359929 :=
  certified 2336425359929 3 42 [2, 2, 2, 11, 331, 2309, 34739]
    ⟨p2, p2, p2, p11, p331, p2309, p34739⟩ (by decide +kernel)

theorem p2336749421429 : Nat.Prime 2336749421429 :=
  certified 2336749421429 2 42 [2, 2, 499, 26297, 44519]
    ⟨p2, p2, p499, p26297, p44519⟩ (by decide +kernel)

theorem p2336804452909 : Nat.Prime 2336804452909 :=
  certified 2336804452909 2 42 [2, 2, 3, 3, 26731, 2428313]
    ⟨p2, p2, p3, p3, p26731, p2428313⟩ (by decide +kernel)

theorem p2337299757407 : Nat.Prime 2337299757407 :=
  certified 2337299757407 5 42 [2, 173, 6755201611]
    ⟨p2, p173, p6755201611⟩ (by decide +kernel)

theorem p2337446534587 : Nat.Prime 2337446534587 :=
  certified 2337446534587 2 42 [2, 3, 389574422431]
    ⟨p2, p3, p389574422431⟩ (by decide +kernel)

theorem p2337868521893 : Nat.Prime 2337868521893 :=
  certified 2337868521893 2 42 [2, 2, 3251, 179780723]
    ⟨p2, p2, p3251, p179780723⟩ (by decide +kernel)

theorem p2338125402469 : Nat.Prime 2338125402469 :=
  certified 2338125402469 6 42 [2, 2, 3, 2039, 95558501]
    ⟨p2, p2, p3, p2039, p95558501⟩ (by decide +kernel)

theorem p2338553568227 : Nat.Prime 2338553568227 :=
  certified 2338553568227 2 42 [2, 1169276784113]
    ⟨p2, p1169276784113⟩ (by decide +kernel)

theorem p2338694259833 : Nat.Prime 2338694259833 :=
  certified 2338694259833 3 42 [2, 2, 2, 7, 79, 9679, 54617]
    ⟨p2, p2, p2, p7, p79, p9679, p54617⟩ (by decide +kernel)

theorem p2339024595529 : Nat.Prime 2339024595529 :=
  certified 2339024595529 13 42 [2, 2, 2, 3, 97, 1004735651]
    ⟨p2, p2, p2, p3, p97, p1004735651⟩ (by decide +kernel)

theorem p2339104124549 : Nat.Prime 2339104124549 :=
  certified 2339104124549 2 42 [2, 2, 584776031137]
    ⟨p2, p2, p584776031137⟩ (by decide +kernel)

theorem p2339673100799 : Nat.Prime 2339673100799 :=
  certified 2339673100799 11 42 [2, 11, 23, 5099, 906817]
    ⟨p2, p11, p23, p5099, p906817⟩ (by decide +kernel)

theorem p2339985149357 : Nat.Prime 2339985149357 :=
  certified 2339985149357 2 42 [2, 2, 19, 409, 75279409]
    ⟨p2, p2, p19, p409, p75279409⟩ (by decide +kernel)

theorem p2340217669717 : Nat.Prime 2340217669717 :=
  certified 2340217669717 5 42 [2, 2, 3, 3, 3, 53, 408843059]
    ⟨p2, p2, p3, p3, p3, p53, p408843059⟩ (by decide +kernel)

theorem p2340444082199 : Nat.Prime 2340444082199 :=
  certified 2340444082199 11 42 [2, 349, 3353071751]
    ⟨p2, p349, p3353071751⟩ (by decide +kernel)

theorem p2340694984487 : Nat.Prime 2340694984487 :=
  certified 2340694984487 5 42 [2, 61, 19186024463]
    ⟨p2, p61, p19186024463⟩ (by decide +kernel)

theorem p2341123385327 : Nat.Prime 2341123385327 :=
  certified 2341123385327 5 42 [2, 11, 47, 179, 12648841]
    ⟨p2, p11, p47, p179, p12648841⟩ (by decide +kernel)

theorem p2341135624309 : Nat.Prime 2341135624309 :=
  certified 2341135624309 2 42 [2, 2, 3, 13, 15007279643]
    ⟨p2, p2, p3, p13, p15007279643⟩ (by decide +kernel)

theorem p2341178468059 : Nat.Prime 2341178468059 :=
  certified 2341178468059 2 42 [2, 3, 17, 29, 791473451]
    ⟨p2, p3, p17, p29, p791473451⟩ (by decide +kernel)

theorem p2341196829407 : Nat.Prime 2341196829407 :=
  certified 2341196829407 5 42 [2, 47, 17903, 1391183]
    ⟨p2, p47, p17903, p1391183⟩ (by decide +kernel)

theorem p2341759938949 : Nat.Prime 2341759938949 :=
  certified 2341759938949 10 42 [2, 2, 3, 3, 17, 467, 8193587]
    ⟨p2, p2, p3, p3, p17, p467, p8193587⟩ (by decide +kernel)

theorem p2342641463707 : Nat.Prime 2342641463707 :=
  certified 2342641463707 3 42 [2, 3, 47, 79, 105154927]
    ⟨p2, p3, p47, p79, p105154927⟩ (by decide +kernel)

theorem p2343051673987 : Nat.Prime 2343051673987 :=
  certified 2343051673987 3 42 [2, 3, 17, 12799, 1794757]
    ⟨p2, p3, p17, p12799, p1794757⟩ (by decide +kernel)

theorem p2343284346839 : Nat.Prime 2343284346839 :=
  certified 2343284346839 7 42 [2, 37, 31666004687]
    ⟨p2, p37, p31666004687⟩ (by decide +kernel)

theorem p2343492537313 : Nat.Prime 2343492537313 :=
  certified 2343492537313 15 42 [2, 2, 2, 2, 2, 3, 8629, 2828993]
    ⟨p2, p2, p2, p2, p2, p3, p8629, p2828993⟩ (by decide +kernel)

theorem p2343510907597 : Nat.Prime 2343510907597 :=
  certified 2343510907597 2 42 [2, 2, 3, 3, 647, 100614413]
    ⟨p2, p2, p3, p3, p647, p100614413⟩ (by decide +kernel)

theorem p2343566018597 : Nat.Prime 2343566018597 :=
  certified 2343566018597 2 42 [2, 2, 11, 53262864059]
    ⟨p2, p2, p11, p53262864059⟩ (by decide +kernel)

theorem p2343688489913 : Nat.Prime 2343688489913 :=
  certified 2343688489913 3 42 [2, 2, 2, 7, 11, 9941, 382727]
    ⟨p2, p2, p2, p7, p11, p9941, p382727⟩ (by decide +kernel)

theorem p2343786469027 : Nat.Prime 2343786469027 :=
  certified 2343786469027 3 42 [2, 3, 26293, 14856847]
    ⟨p2, p3, p26293, p14856847⟩ (by decide +kernel)

theorem p2344043674727 : Nat.Prime 2344043674727 :=
  certified 2344043674727 10 42 [2, 13, 90155525951]
    ⟨p2, p13, p90155525951⟩ (by decide +kernel)

theorem p2344055922941 : Nat.Prime 2344055922941 :=
  certified 2344055922941 2 42 [2, 2, 5, 117202796147]
    ⟨p2, p2, p5, p117202796147⟩ (by decide +kernel)

theorem p2344209028391 : Nat.Prime 2344209028391 :=
  certified 2344209028391 19 42 [2, 5, 599, 391353761]
    ⟨p2, p5, p599, p391353761⟩ (by decide +kernel)

theorem p2344245774587 : Nat.Prime 2344245774587 :=
  certified 2344245774587 2 42 [2, 607, 1931009699]
    ⟨p2, p607, p1931009699⟩ (by decide +kernel)

theorem p2344515254707 : Nat.Prime 2344515254707 :=
  certified 2344515254707 2 42 [2, 3, 390752542451]
    ⟨p2, p3, p390752542451⟩ (by decide +kernel)

theorem p2344815375839 : Nat.Prime 2344815375839 :=
  certified 2344815375839 19 42 [2, 13, 313, 288131651]
    ⟨p2, p13, p313, p288131651⟩ (by decide +kernel)

theorem p2345054261447 : Nat.Prime 2345054261447 :=
  certified 2345054261447 7 42 [2, 13, 47639, 1893289]
    ⟨p2, p13, p47639, p1893289⟩ (by decide +kernel)

theorem p2345084888593 : Nat.Prime 2345084888593 :=
  certified 2345084888593 5 42 [2, 2, 2, 2, 3, 31, 1575997909]
    ⟨p2, p2, p2, p2, p3, p31, p1575997909⟩ (by decide +kernel)

theorem p2345397297937 : Nat.Prime 2345397297937 :=
  certified 2345397297937 5 42 [2, 2, 2, 2, 3, 7, 11, 5801, 109391]
    ⟨p2, p2, p2, p2, p3, p7, p11, p5801, p109391⟩ (by decide +kernel)

theorem p2345679096701 : Nat.Prime 2345679096701 :=
  certified 2345679096701 2 42 [2, 2, 5, 5, 1811, 12952397]
    ⟨p2, p2, p5, p5, p1811, p12952397⟩ (by decide +kernel)

theorem p2345899646593 : Nat.Prime 2345899646593 :=
  certified 2345899646593 11 42 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 353, 640973]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p353, p640973⟩ (by decide +kernel)

theorem p2345985418681 : Nat.Prime 2345985418681 :=
  certified 2345985418681 26 42 [2, 2, 2, 3, 3, 3, 5, 29, 74903749]
    ⟨p2, p2, p2, p3, p3, p3, p5, p29, p74903749⟩ (by decide +kernel)

theorem p2346132460501 : Nat.Prime 2346132460501 :=
  certified 2346132460501 6 42 [2, 2, 3, 3, 5, 5, 5, 367, 1420607]
    ⟨p2, p2, p3, p3, p5, p5, p5, p367, p1420607⟩ (by decide +kernel)

theorem p2347051576003 : Nat.Prime 2347051576003 :=
  certified 2347051576003 3 42 [2, 3, 7, 55882180381]
    ⟨p2, p3, p7, p55882180381⟩ (by decide +kernel)

theorem p2347076088263 : Nat.Prime 2347076088263 :=
  certified 2347076088263 5 42 [2, 1173538044131]
    ⟨p2, p1173538044131⟩ (by decide +kernel)

theorem p2347425401107 : Nat.Prime 2347425401107 :=
  certified 2347425401107 3 42 [2, 3, 391237566851]
    ⟨p2, p3, p391237566851⟩ (by decide +kernel)

theorem p2347462172437 : Nat.Prime 2347462172437 :=
  certified 2347462172437 5 42 [2, 2, 3, 195621847703]
    ⟨p2, p2, p3, p195621847703⟩ (by decide +kernel)

theorem p2347768610953 : Nat.Prime 2347768610953 :=
  certified 2347768610953 5 42 [2, 2, 2, 3, 97823692123]
    ⟨p2, p2, p2, p3, p97823692123⟩ (by decide +kernel)

theorem p2348026034113 : Nat.Prime 2348026034113 :=
  certified 2348026034113 5 42 [2, 2, 2, 2, 2, 2, 3, 3, 11, 370584917]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p11, p370584917⟩ (by decide +kernel)

theorem p2348099587147 : Nat.Prime 2348099587147 :=
  certified 2348099587147 2 42 [2, 3, 391349931191]
    ⟨p2, p3, p391349931191⟩ (by decide +kernel)

theorem p2348399937581 : Nat.Prime 2348399937581 :=
  certified 2348399937581 2 42 [2, 2, 5, 300343, 390953]
    ⟨p2, p2, p5, p300343, p390953⟩ (by decide +kernel)

theorem p2348896476937 : Nat.Prime 2348896476937 :=
  certified 2348896476937 7 42 [2, 2, 2, 3, 97870686539]
    ⟨p2, p2, p2, p3, p97870686539⟩ (by decide +kernel)

theorem p2349111047267 : Nat.Prime 2349111047267 :=
  certified 2349111047267 2 42 [2, 1174555523633]
    ⟨p2, p1174555523633⟩ (by decide +kernel)

theorem p2349791607389 : Nat.Prime 2349791607389 :=
  certified 2349791607389 2 42 [2, 2, 89, 5099, 1294477]
    ⟨p2, p2, p89, p5099, p1294477⟩ (by decide +kernel)

theorem p2349834528827 : Nat.Prime 2349834528827 :=
  certified 2349834528827 2 42 [2, 283, 449, 9246439]
    ⟨p2, p283, p449, p9246439⟩ (by decide +kernel)

theorem p2349883582393 : Nat.Prime 2349883582393 :=
  certified 2349883582393 10 42 [2, 2, 2, 3, 167, 586298299]
    ⟨p2, p2, p2, p3, p167, p586298299⟩ (by decide +kernel)

theorem p2350049141929 : Nat.Prime 2350049141929 :=
  certified 2350049141929 7 42 [2, 2, 2, 3, 23017, 4254191]
    ⟨p2, p2, p2, p3, p23017, p4254191⟩ (by decide +kernel)

theorem p2350214707669 : Nat.Prime 2350214707669 :=
  certified 2350214707669 6 42 [2, 2, 3, 701, 279388339]
    ⟨p2, p2, p3, p701, p279388339⟩ (by decide +kernel)

theorem p2350588784561 : Nat.Prime 2350588784561 :=
  certified 2350588784561 3 42 [2, 2, 2, 2, 5, 38329, 766583]
    ⟨p2, p2, p2, p2, p5, p38329, p766583⟩ (by decide +kernel)

theorem p2350699172447 : Nat.Prime 2350699172447 :=
  certified 2350699172447 5 42 [2, 509, 2309134747]
    ⟨p2, p509, p2309134747⟩ (by decide +kernel)

theorem p2350956758077 : Nat.Prime 2350956758077 :=
  certified 2350956758077 2 42 [2, 2, 3, 3, 148331, 440261]
    ⟨p2, p2, p3, p3, p148331, p440261⟩ (by decide +kernel)

theorem p2350987423823 : Nat.Prime 2350987423823 :=
  certified 2350987423823 5 42 [2, 23, 443, 115368899]
    ⟨p2, p23, p443, p115368899⟩ (by decide +kernel)

theorem p2351502638333 : Nat.Prime 2351502638333 :=
  certified 2351502638333 2 42 [2, 2, 337, 4813, 362443]
    ⟨p2, p2, p337, p4813, p362443⟩ (by decide +kernel)

theorem p2351582378947 : Nat.Prime 2351582378947 :=
  certified 2351582378947 3 42 [2, 3, 3, 130643465497]
    ⟨p2, p3, p3, p130643465497⟩ (by decide +kernel)

theorem p2351723462027 : Nat.Prime 2351723462027 :=
  certified 2351723462027 2 42 [2, 19, 61887459527]
    ⟨p2, p19, p61887459527⟩ (by decide +kernel)

theorem p2351797072153 : Nat.Prime 2351797072153 :=
  certified 2351797072153 17 42 [2, 2, 2, 3, 11, 109, 881, 92767]
    ⟨p2, p2, p2, p3, p11, p109, p881, p92767⟩ (by decide +kernel)

theorem p2351925892747 : Nat.Prime 2351925892747 :=
  certified 2351925892747 2 42 [2, 3, 3, 3, 193, 225669343]
    ⟨p2, p3, p3, p3, p193, p225669343⟩ (by decide +kernel)

theorem p2351987237141 : Nat.Prime 2351987237141 :=
  certified 2351987237141 2 42 [2, 2, 5, 17, 59, 117247619]
    ⟨p2, p2, p5, p17, p59, p117247619⟩ (by decide +kernel)

theorem p2352109928269 : Nat.Prime 2352109928269 :=
  certified 2352109928269 2 42 [2, 2, 3, 233, 841241033]
    ⟨p2, p2, p3, p233, p841241033⟩ (by decide +kernel)

theorem p2353312470413 : Nat.Prime 2353312470413 :=
  certified 2353312470413 2 42 [2, 2, 41, 613, 23408591]
    ⟨p2, p2, p41, p613, p23408591⟩ (by decide +kernel)

theorem p2353404514381 : Nat.Prime 2353404514381 :=
  certified 2353404514381 2 42 [2, 2, 3, 5, 39223408573]
    ⟨p2, p2, p3, p5, p39223408573⟩ (by decide +kernel)

theorem p2353607017429 : Nat.Prime 2353607017429 :=
  certified 2353607017429 2 42 [2, 2, 3, 196133918119]
    ⟨p2, p2, p3, p196133918119⟩ (by decide +kernel)

theorem p2353680656857 : Nat.Prime 2353680656857 :=
  certified 2353680656857 7 42 [2, 2, 2, 3, 3, 47, 695532109]
    ⟨p2, p2, p2, p3, p3, p47, p695532109⟩ (by decide +kernel)

theorem p2354042735477 : Nat.Prime 2354042735477 :=
  certified 2354042735477 2 42 [2, 2, 61, 9647716129]
    ⟨p2, p2, p61, p9647716129⟩ (by decide +kernel)

theorem p2354140930657 : Nat.Prime 2354140930657 :=
  certified 2354140930657 11 42 [2, 2, 2, 2, 2, 3, 24522301361]
    ⟨p2, p2, p2, p2, p2, p3, p24522301361⟩ (by decide +kernel)

theorem p2354558284679 : Nat.Prime 2354558284679 :=
  certified 2354558284679 19 42 [2, 277, 331, 1439, 8923]
    ⟨p2, p277, p331, p1439, p8923⟩ (by decide +kernel)

theorem p2355460631947 : Nat.Prime 2355460631947 :=
  certified 2355460631947 2 42 [2, 3, 3, 130858923997]
    ⟨p2, p3, p3, p130858923997⟩ (by decide +kernel)

theorem p2355681641309 : Nat.Prime 2355681641309 :=
  certified 2355681641309 2 42 [2, 2, 41, 463, 31023569]
    ⟨p2, p2, p41, p463, p31023569⟩ (by decide +kernel)

theorem p2355798289319 : Nat.Prime 2355798289319 :=
  certified 2355798289319 13 42 [2, 1177899144659]
    ⟨p2, p1177899144659⟩ (by decide +kernel)

theorem p2356160530387 : Nat.Prime 2356160530387 :=
  certified 2356160530387 2 42 [2, 3, 13, 17, 197, 9019763]
    ⟨p2, p3, p13, p17, p197, p9019763⟩ (by decide +kernel)

theorem p2357118454511 : Nat.Prime 2357118454511 :=
  certified 2357118454511 7 42 [2, 5, 235711845451]
    ⟨p2, p5, p235711845451⟩ (by decide +kernel)

theorem p2357124595669 : Nat.Prime 2357124595669 :=
  certified 2357124595669 6 42 [2, 2, 3, 3, 65475683213]
    ⟨p2, p2, p3, p3, p65475683213⟩ (by decide +kernel)

theorem p2357689617527 : Nat.Prime 2357689617527 :=
  certified 2357689617527 5 42 [2, 827, 15767, 90407]
    ⟨p2, p827, p15767, p90407⟩ (by decide +kernel)

theorem p2358131854021 : Nat.Prime 2358131854021 :=
  certified 2358131854021 2 42 [2, 2, 3, 5, 331, 2591, 45827]
    ⟨p2, p2, p3, p5, p331, p2591, p45827⟩ (by decide +kernel)

theorem p2358426703417 : Nat.Prime 2358426703417 :=
  certified 2358426703417 10 42 [2, 2, 2, 3, 7, 65789, 213383]
    ⟨p2, p2, p2, p3, p7, p65789, p213383⟩ (by decide +kernel)

theorem p2358432846941 : Nat.Prime 2358432846941 :=
  certified 2358432846941 2 42 [2, 2, 5, 117921642347]
    ⟨p2, p2, p5, p117921642347⟩ (by decide +kernel)

theorem p2358598707527 : Nat.Prime 2358598707527 :=
  certified 2358598707527 5 42 [2, 71, 16609850053]
    ⟨p2, p71, p16609850053⟩ (by decide +kernel)

theorem p2358653995669 : Nat.Prime 2358653995669 :=
  certified 2358653995669 7 42 [2, 2, 3, 79, 103, 24155647]
    ⟨p2, p2, p3, p79, p103, p24155647⟩ (by decide +kernel)

theorem p2359335936143 : Nat.Prime 2359335936143 :=
  certified 2359335936143 5 42 [2, 2113, 558290567]
    ⟨p2, p2113, p558290567⟩ (by decide +kernel)

theorem p2359366656527 : Nat.Prime 2359366656527 :=
  certified 2359366656527 5 42 [2, 11, 54083, 1982951]
    ⟨p2, p11, p54083, p1982951⟩ (by decide +kernel)

theorem p2359944236513 : Nat.Prime 2359944236513 :=
  certified 2359944236513 3 42 [2, 2, 2, 2, 2, 96013, 768107]
    ⟨p2, p2, p2, p2, p2, p96013, p768107⟩ (by decide +kernel)

theorem p2360441995117 : Nat.Prime 2360441995117 :=
  certified 2360441995117 2 42 [2, 2, 3, 81299, 2419507]
    ⟨p2, p2, p3, p81299, p2419507⟩ (by decide +kernel)

theorem p2360491159319 : Nat.Prime 2360491159319 :=
  certified 2360491159319 13 42 [2, 277, 4260814367]
    ⟨p2, p277, p4260814367⟩ (by decide +kernel)

theorem p2360823030997 : Nat.Prime 2360823030997 :=
  certified 2360823030997 5 42 [2, 2, 3, 29, 3301, 2055127]
    ⟨p2, p2, p3, p29, p3301, p2055127⟩ (by decide +kernel)

theorem p2361173365267 : Nat.Prime 2361173365267 :=
  certified 2361173365267 3 42 [2, 3, 17, 271, 85419773]
    ⟨p2, p3, p17, p271, p85419773⟩ (by decide +kernel)

theorem p2361290149147 : Nat.Prime 2361290149147 :=
  certified 2361290149147 2 42 [2, 3, 17, 23149903423]
    ⟨p2, p3, p17, p23149903423⟩ (by decide +kernel)

theorem p2361363908903 : Nat.Prime 2361363908903 :=
  certified 2361363908903 5 42 [2, 1180681954451]
    ⟨p2, p1180681954451⟩ (by decide +kernel)

theorem p2361874111867 : Nat.Prime 2361874111867 :=
  certified 2361874111867 2 42 [2, 3, 3, 3, 47, 930604457]
    ⟨p2, p3, p3, p3, p47, p930604457⟩ (by decide +kernel)

theorem p2362040093437 : Nat.Prime 2362040093437 :=
  certified 2362040093437 5 42 [2, 2, 3, 17, 1901, 6090809]
    ⟨p2, p2, p3, p17, p1901, p6090809⟩ (by decide +kernel)

theorem p2362408961989 : Nat.Prime 2362408961989 :=
  certified 2362408961989 2 42 [2, 2, 3, 32609, 6037211]
    ⟨p2, p2, p3, p32609, p6037211⟩ (by decide +kernel)

theorem p2363109892069 : Nat.Prime 2363109892069 :=
  certified 2363109892069 6 42 [2, 2, 3, 196925824339]
    ⟨p2, p2, p3, p196925824339⟩ (by decide +kernel)

theorem p2363595685013 : Nat.Prime 2363595685013 :=
  certified 2363595685013 2 42 [2, 2, 590898921253]
    ⟨p2, p2, p590898921253⟩ (by decide +kernel)

theorem p2363681780303 : Nat.Prime 2363681780303 :=
  certified 2363681780303 5 42 [2, 1181840890151]
    ⟨p2, p1181840890151⟩ (by decide +kernel)

theorem p2363718678709 : Nat.Prime 2363718678709 :=
  certified 2363718678709 2 42 [2, 2, 3, 53, 103, 373, 96737]
    ⟨p2, p2, p3, p53, p103, p373, p96737⟩ (by decide +kernel)

theorem p2364093828667 : Nat.Prime 2364093828667 :=
  certified 2364093828667 3 42 [2, 3, 3, 6367, 20628011]
    ⟨p2, p3, p3, p6367, p20628011⟩ (by decide +kernel)

theorem p2364850369247 : Nat.Prime 2364850369247 :=
  certified 2364850369247 5 42 [2, 1182425184623]
    ⟨p2, p1182425184623⟩ (by decide +kernel)

theorem p2364973395397 : Nat.Prime 2364973395397 :=
  certified 2364973395397 2 42 [2, 2, 3, 197081116283]
    ⟨p2, p2, p3, p197081116283⟩ (by decide +kernel)

theorem p2365237912463 : Nat.Prime 2365237912463 :=
  certified 2365237912463 5 42 [2, 337, 3509255063]
    ⟨p2, p337, p3509255063⟩ (by decide +kernel)

theorem p2365527052727 : Nat.Prime 2365527052727 :=
  certified 2365527052727 5 42 [2, 1182763526363]
    ⟨p2, p1182763526363⟩ (by decide +kernel)

theorem p2365994636029 : Nat.Prime 2365994636029 :=
  certified 2365994636029 6 42 [2, 2, 3, 3, 3, 29, 755426129]
    ⟨p2, p2, p3, p3, p3, p29, p755426129⟩ (by decide +kernel)

theorem p2366246904059 : Nat.Prime 2366246904059 :=
  certified 2366246904059 2 42 [2, 139, 8511679511]
    ⟨p2, p139, p8511679511⟩ (by decide +kernel)

theorem p2366308434883 : Nat.Prime 2366308434883 :=
  certified 2366308434883 2 42 [2, 3, 7, 359, 433, 362443]
    ⟨p2, p3, p7, p359, p433, p362443⟩ (by decide +kernel)

theorem p2366714558567 : Nat.Prime 2366714558567 :=
  certified 2366714558567 5 42 [2, 1183357279283]
    ⟨p2, p1183357279283⟩ (by decide +kernel)

theorem p2366763787987 : Nat.Prime 2366763787987 :=
  certified 2366763787987 2 42 [2, 3, 13, 269, 112799723]
    ⟨p2, p3, p13, p269, p112799723⟩ (by decide +kernel)

theorem p2366954557061 : Nat.Prime 2366954557061 :=
  certified 2366954557061 2 42 [2, 2, 5, 15199, 7786547]
    ⟨p2, p2, p5, p15199, p7786547⟩ (by decide +kernel)

theorem p2367003788879 : Nat.Prime 2367003788879 :=
  certified 2367003788879 7 42 [2, 101, 157, 74635927]
    ⟨p2, p101, p157, p74635927⟩ (by decide +kernel)

theorem p2367206876233 : Nat.Prime 2367206876233 :=
  certified 2367206876233 5 42 [2, 2, 2, 3, 3, 11, 11, 271717961]
    ⟨p2, p2, p2, p3, p3, p11, p11, p271717961⟩ (by decide +kernel)

theorem p2367280728221 : Nat.Prime 2367280728221 :=
  certified 2367280728221 2 42 [2, 2, 5, 118364036411]
    ⟨p2, p2, p5, p118364036411⟩ (by decide +kernel)

theorem p2367379199401 : Nat.Prime 2367379199401 :=
  certified 2367379199401 7 42 [2, 2, 2, 3, 5, 5, 47, 83949617]
    ⟨p2, p2, p2, p3, p5, p5, p47, p83949617⟩ (by decide +kernel)

theorem p2367693090359 : Nat.Prime 2367693090359 :=
  certified 2367693090359 7 42 [2, 59, 24671, 813311]
    ⟨p2, p59, p24671, p813311⟩ (by decide +kernel)

theorem p2367822345503 : Nat.Prime 2367822345503 :=
  certified 2367822345503 5 42 [2, 1183911172751]
    ⟨p2, p1183911172751⟩ (by decide +kernel)

theorem p2367926983229 : Nat.Prime 2367926983229 :=
  certified 2367926983229 2 42 [2, 2, 479, 1235870033]
    ⟨p2, p2, p479, p1235870033⟩ (by decide +kernel)

theorem p2368370180399 : Nat.Prime 2368370180399 :=
  certified 2368370180399 11 42 [2, 229, 5171113931]
    ⟨p2, p229, p5171113931⟩ (by decide +kernel)

theorem p2368745699267 : Nat.Prime 2368745699267 :=
  certified 2368745699267 2 42 [2, 467, 569, 4457171]
    ⟨p2, p467, p569, p4457171⟩ (by decide +kernel)

theorem p2369299798007 : Nat.Prime 2369299798007 :=
  certified 2369299798007 5 42 [2, 105361, 11243723]
    ⟨p2, p105361, p11243723⟩ (by decide +kernel)

theorem p2369484511789 : Nat.Prime 2369484511789 :=
  certified 2369484511789 2 42 [2, 2, 3, 5801, 34038449]
    ⟨p2, p2, p3, p5801, p34038449⟩ (by decide +kernel)

theorem p2370531360389 : Nat.Prime 2370531360389 :=
  certified 2370531360389 2 42 [2, 2, 109, 563, 9657191]
    ⟨p2, p2, p109, p563, p9657191⟩ (by decide +kernel)

theorem p2370790029143 : Nat.Prime 2370790029143 :=
  certified 2370790029143 5 42 [2, 23, 51538913677]
    ⟨p2, p23, p51538913677⟩ (by decide +kernel)

theorem p2370870096143 : Nat.Prime 2370870096143 :=
  certified 2370870096143 5 42 [2, 37, 2591, 12365413]
    ⟨p2, p37, p2591, p12365413⟩ (by decide +kernel)

theorem p2371516840703 : Nat.Prime 2371516840703 :=
  certified 2371516840703 5 42 [2, 2087, 3541, 160453]
    ⟨p2, p2087, p3541, p160453⟩ (by decide +kernel)

theorem p2371609237973 : Nat.Prime 2371609237973 :=
  certified 2371609237973 2 42 [2, 2, 13, 45607869961]
    ⟨p2, p2, p13, p45607869961⟩ (by decide +kernel)

theorem p2372083584571 : Nat.Prime 2372083584571 :=
  certified 2372083584571 15 42 [2, 3, 3, 5, 7, 3765212039]
    ⟨p2, p3, p3, p5, p7, p3765212039⟩ (by decide +kernel)

theorem p2372120548559 : Nat.Prime 2372120548559 :=
  certified 2372120548559 11 42 [2, 1186060274279]
    ⟨p2, p1186060274279⟩ (by decide +kernel)

theorem p2372366981821 : Nat.Prime 2372366981821 :=
  certified 2372366981821 2 42 [2, 2, 3, 5, 11, 233, 15427019]
    ⟨p2, p2, p3, p5, p11, p233, p15427019⟩ (by decide +kernel)

theorem p2372551815479 : Nat.Prime 2372551815479 :=
  certified 2372551815479 31 42 [2, 13, 164821, 553643]
    ⟨p2, p13, p164821, p553643⟩ (by decide +kernel)

theorem p2373069387527 : Nat.Prime 2373069387527 :=
  certified 2373069387527 5 42 [2, 12421, 95526503]
    ⟨p2, p12421, p95526503⟩ (by decide +kernel)

theorem p2373747245797 : Nat.Prime 2373747245797 :=
  certified 2373747245797 2 42 [2, 2, 3, 197812270483]
    ⟨p2, p2, p3, p197812270483⟩ (by decide +kernel)

theorem p2373913643999 : Nat.Prime 2373913643999 :=
  certified 2373913643999 14 42 [2, 13, 91304370923]
    ⟨p2, p13, p91304370923⟩ (by decide +kernel)

theorem p2374283437969 : Nat.Prime 2374283437969 :=
  certified 2374283437969 23 42 [2, 2, 2, 2, 3, 13, 3804941407]
    ⟨p2, p2, p2, p2, p3, p13, p3804941407⟩ (by decide +kernel)

theorem p2374690246007 : Nat.Prime 2374690246007 :=
  certified 2374690246007 5 42 [2, 13, 13, 7025710787]
    ⟨p2, p13, p13, p7025710787⟩ (by decide +kernel)

theorem p2375577946661 : Nat.Prime 2375577946661 :=
  certified 2375577946661 2 42 [2, 2, 5, 1361, 87273253]
    ⟨p2, p2, p5, p1361, p87273253⟩ (by decide +kernel)

theorem p2375732077787 : Nat.Prime 2375732077787 :=
  certified 2375732077787 2 42 [2, 163, 7287521711]
    ⟨p2, p163, p7287521711⟩ (by decide +kernel)

theorem p2376009527581 : Nat.Prime 2376009527581 :=
  certified 2376009527581 11 42 [2, 2, 3, 3, 5, 13, 29, 35013403]
    ⟨p2, p2, p3, p3, p5, p13, p29, p35013403⟩ (by decide +kernel)

theorem p2376231498787 : Nat.Prime 2376231498787 :=
  certified 2376231498787 2 42 [2, 3, 17, 23296387243]
    ⟨p2, p3, p17, p23296387243⟩ (by decide +kernel)

theorem p2376262329107 : Nat.Prime 2376262329107 :=
  certified 2376262329107 2 42 [2, 19, 29, 2156317903]
    ⟨p2, p19, p29, p2156317903⟩ (by decide +kernel)

theorem p2376471979559 : Nat.Prime 2376471979559 :=
  certified 2376471979559 13 42 [2, 1188235989779]
    ⟨p2, p1188235989779⟩ (by decide +kernel)

theorem p2376521310169 : Nat.Prime 2376521310169 :=
  certified 2376521310169 11 42 [2, 2, 2, 3, 3, 3, 16633, 661481]
    ⟨p2, p2, p2, p3, p3, p3, p16633, p661481⟩ (by decide +kernel)

theorem p2377341510329 : Nat.Prime 2377341510329 :=
  certified 2377341510329 3 42 [2, 2, 2, 487, 1583, 385471]
    ⟨p2, p2, p2, p487, p1583, p385471⟩ (by decide +kernel)

theorem p2377520369713 : Nat.Prime 2377520369713 :=
  certified 2377520369713 5 42 [2, 2, 2, 2, 3, 3, 85661, 192743]
    ⟨p2, p2, p2, p2, p3, p3, p85661, p192743⟩ (by decide +kernel)

theorem p2377557375503 : Nat.Prime 2377557375503 :=
  certified 2377557375503 5 42 [2, 17, 37, 1889950219]
    ⟨p2, p17, p37, p1889950219⟩ (by decide +kernel)

theorem p2377760915833 : Nat.Prime 2377760915833 :=
  certified 2377760915833 10 42 [2, 2, 2, 3, 23, 37, 151, 770993]
    ⟨p2, p2, p2, p3, p23, p37, p151, p770993⟩ (by decide +kernel)

theorem p2378340742873 : Nat.Prime 2378340742873 :=
  certified 2378340742873 5 42 [2, 2, 2, 3, 103, 7727, 124513]
    ⟨p2, p2, p2, p3, p103, p7727, p124513⟩ (by decide +kernel)

theorem p2378562823037 : Nat.Prime 2378562823037 :=
  certified 2378562823037 2 42 [2, 2, 499, 691, 1724551]
    ⟨p2, p2, p499, p691, p1724551⟩ (by decide +kernel)

theorem p2378636852063 : Nat.Prime 2378636852063 :=
  certified 2378636852063 5 42 [2, 1189318426031]
    ⟨p2, p1189318426031⟩ (by decide +kernel)

theorem p2378840437349 : Nat.Prime 2378840437349 :=
  certified 2378840437349 2 42 [2, 2, 43, 131, 105576089]
    ⟨p2, p2, p43, p131, p105576089⟩ (by decide +kernel)

theorem p2378926810109 : Nat.Prime 2378926810109 :=
  certified 2378926810109 2 42 [2, 2, 594731702527]
    ⟨p2, p2, p594731702527⟩ (by decide +kernel)

theorem p2378945318627 : Nat.Prime 2378945318627 :=
  certified 2378945318627 2 42 [2, 29, 41016298597]
    ⟨p2, p29, p41016298597⟩ (by decide +kernel)

theorem p2379155087399 : Nat.Prime 2379155087399 :=
  certified 2379155087399 19 42 [2, 1061377, 1120787]
    ⟨p2, p1061377, p1120787⟩ (by decide +kernel)

theorem p2379222955709 : Nat.Prime 2379222955709 :=
  certified 2379222955709 2 42 [2, 2, 41, 521, 27845407]
    ⟨p2, p2, p41, p521, p27845407⟩ (by decide +kernel)

theorem p2379241465439 : Nat.Prime 2379241465439 :=
  certified 2379241465439 11 42 [2, 23, 1451, 35646203]
    ⟨p2, p23, p1451, p35646203⟩ (by decide +kernel)

theorem p2379266145143 : Nat.Prime 2379266145143 :=
  certified 2379266145143 5 42 [2, 1189633072571]
    ⟨p2, p1189633072571⟩ (by decide +kernel)

theorem p2380302809309 : Nat.Prime 2380302809309 :=
  certified 2380302809309 2 42 [2, 2, 59, 337, 29928869]
    ⟨p2, p2, p59, p337, p29928869⟩ (by decide +kernel)

theorem p2380907634173 : Nat.Prime 2380907634173 :=
  certified 2380907634173 2 42 [2, 2, 595226908543]
    ⟨p2, p2, p595226908543⟩ (by decide +kernel)

theorem p2381006388599 : Nat.Prime 2381006388599 :=
  certified 2381006388599 11 42 [2, 1190503194299]
    ⟨p2, p1190503194299⟩ (by decide +kernel)

theorem p2381166868583 : Nat.Prime 2381166868583 :=
  certified 2381166868583 5 42 [2, 541, 2200708751]
    ⟨p2, p541, p2200708751⟩ (by decide +kernel)

theorem p2381240938127 : Nat.Prime 2381240938127 :=
  certified 2381240938127 5 42 [2, 38891, 30614293]
    ⟨p2, p38891, p30614293⟩ (by decide +kernel)

theorem p2382061952429 : Nat.Prime 2382061952429 :=
  certified 2382061952429 2 42 [2, 2, 595515488107]
    ⟨p2, p2, p595515488107⟩ (by decide +kernel)

theorem p2382432380717 : Nat.Prime 2382432380717 :=
  certified 2382432380717 2 42 [2, 2, 192749, 3090071]
    ⟨p2, p2, p192749, p3090071⟩ (by decide +kernel)

theorem p2382796664141 : Nat.Prime 2382796664141 :=
  certified 2382796664141 2 42 [2, 2, 5, 119139833207]
    ⟨p2, p2, p5, p119139833207⟩ (by decide +kernel)

theorem p2383377104683 : Nat.Prime 2383377104683 :=
  certified 2383377104683 11 42 [2, 3, 3, 7, 73, 593, 436963]
    ⟨p2, p3, p3, p7, p73, p593, p436963⟩ (by decide +kernel)

theorem p2383784690017 : Nat.Prime 2383784690017 :=
  certified 2383784690017 5 42 [2, 2, 2, 2, 2, 3, 139, 2087, 85597]
    ⟨p2, p2, p2, p2, p2, p3, p139, p2087, p85597⟩ (by decide +kernel)

theorem p2384303486153 : Nat.Prime 2384303486153 :=
  certified 2384303486153 3 42 [2, 2, 2, 7, 55147, 772061]
    ⟨p2, p2, p2, p7, p55147, p772061⟩ (by decide +kernel)

theorem p2384340545107 : Nat.Prime 2384340545107 :=
  certified 2384340545107 2 42 [2, 3, 3, 3, 3, 13, 23, 197, 249871]
    ⟨p2, p3, p3, p3, p3, p13, p23, p197, p249871⟩ (by decide +kernel)

theorem p2385489516947 : Nat.Prime 2385489516947 :=
  certified 2385489516947 2 42 [2, 1192744758473]
    ⟨p2, p1192744758473⟩ (by decide +kernel)

theorem p2385705752251 : Nat.Prime 2385705752251 :=
  certified 2385705752251 3 42 [2, 3, 5, 5, 5, 3180941003]
    ⟨p2, p3, p5, p5, p5, p3180941003⟩ (by decide +kernel)

theorem p2385946711793 : Nat.Prime 2385946711793 :=
  certified 2385946711793 3 42 [2, 2, 2, 2, 7, 17, 181, 251, 27583]
    ⟨p2, p2, p2, p2, p7, p17, p181, p251, p27583⟩ (by decide +kernel)

theorem p2386601688749 : Nat.Prime 2386601688749 :=
  certified 2386601688749 2 42 [2, 2, 1301, 458609087]
    ⟨p2, p2, p1301, p458609087⟩ (by decide +kernel)

theorem p2386842693479 : Nat.Prime 2386842693479 :=
  certified 2386842693479 23 42 [2, 3637, 328133447]
    ⟨p2, p3637, p328133447⟩ (by decide +kernel)

theorem p2387232034477 : Nat.Prime 2387232034477 :=
  certified 2387232034477 5 42 [2, 2, 3, 198936002873]
    ⟨p2, p2, p3, p198936002873⟩ (by decide +kernel)

theorem p2387355631933 : Nat.Prime 2387355631933 :=
  certified 2387355631933 6 42 [2, 2, 3, 3313, 60050197]
    ⟨p2, p2, p3, p3313, p60050197⟩ (by decide +kernel)

theorem p2387466890437 : Nat.Prime 2387466890437 :=
  certified 2387466890437 5 42 [2, 2, 3, 198955574203]
    ⟨p2, p2, p3, p198955574203⟩ (by decide +kernel)

theorem p2387745024263 : Nat.Prime 2387745024263 :=
  certified 2387745024263 5 42 [2, 13, 91836347087]
    ⟨p2, p13, p91836347087⟩ (by decide +kernel)

theorem p2387806833557 : Nat.Prime 2387806833557 :=
  certified 2387806833557 2 42 [2, 2, 596951708389]
    ⟨p2, p2, p596951708389⟩ (by decide +kernel)

theorem p2388140620319 : Nat.Prime 2388140620319 :=
  certified 2388140620319 11 42 [2, 1194070310159]
    ⟨p2, p1194070310159⟩ (by decide +kernel)

theorem p2388579522997 : Nat.Prime 2388579522997 :=
  certified 2388579522997 2 42 [2, 2, 3, 173, 1150568171]
    ⟨p2, p2, p3, p173, p1150568171⟩ (by decide +kernel)

theorem p2388715529197 : Nat.Prime 2388715529197 :=
  certified 2388715529197 5 42 [2, 2, 3, 17, 11709389849]
    ⟨p2, p2, p3, p17, p11709389849⟩ (by decide +kernel)

theorem p2388820627559 : Nat.Prime 2388820627559 :=
  certified 2388820627559 7 42 [2, 373, 3202172423]
    ⟨p2, p373, p3202172423⟩ (by decide +kernel)

theorem p2388938093137 : Nat.Prime 2388938093137 :=
  certified 2388938093137 5 42 [2, 2, 2, 2, 3, 3, 7, 113, 977, 21467]
    ⟨p2, p2, p2, p2, p3, p3, p7, p113, p977, p21467⟩ (by decide +kernel)

theorem p2389043196347 : Nat.Prime 2389043196347 :=
  certified 2389043196347 5 42 [2, 29, 1009, 40822993]
    ⟨p2, p29, p1009, p40822993⟩ (by decide +kernel)

theorem p2389197764131 : Nat.Prime 2389197764131 :=
  certified 2389197764131 2 42 [2, 3, 5, 79639925471]
    ⟨p2, p3, p5, p79639925471⟩ (by decide +kernel)

theorem p2389494548213 : Nat.Prime 2389494548213 :=
  certified 2389494548213 2 42 [2, 2, 17, 35139625709]
    ⟨p2, p2, p17, p35139625709⟩ (by decide +kernel)

theorem p2389642947397 : Nat.Prime 2389642947397 :=
  certified 2389642947397 2 42 [2, 2, 3, 3, 3, 23, 283, 3399343]
    ⟨p2, p2, p3, p3, p3, p23, p283, p3399343⟩ (by decide +kernel)

theorem p2390768456443 : Nat.Prime 2390768456443 :=
  certified 2390768456443 2 42 [2, 3, 398461409407]
    ⟨p2, p3, p398461409407⟩ (by decide +kernel)

theorem p2390830305341 : Nat.Prime 2390830305341 :=
  certified 2390830305341 2 42 [2, 2, 5, 251, 476261017]
    ⟨p2, p2, p5, p251, p476261017⟩ (by decide +kernel)

theorem p2390861229901 : Nat.Prime 2390861229901 :=
  certified 2390861229901 2 42 [2, 2, 3, 5, 5, 11, 13, 1439, 38729]
    ⟨p2, p2, p3, p5, p5, p11, p13, p1439, p38729⟩ (by decide +kernel)

theorem p2390960190341 : Nat.Prime 2390960190341 :=
  certified 2390960190341 2 42 [2, 2, 5, 4241, 28188637]
    ⟨p2, p2, p5, p4241, p28188637⟩ (by decide +kernel)

theorem p2391362238383 : Nat.Prime 2391362238383 :=
  certified 2391362238383 5 42 [2, 13, 23, 3998933509]
    ⟨p2, p13, p23, p3998933509⟩ (by decide +kernel)

theorem p2391547810361 : Nat.Prime 2391547810361 :=
  certified 2391547810361 3 42 [2, 2, 2, 5, 31, 24943, 77323]
    ⟨p2, p2, p2, p5, p31, p24943, p77323⟩ (by decide +kernel)

theorem p2391776690773 : Nat.Prime 2391776690773 :=
  certified 2391776690773 6 42 [2, 2, 3, 7, 17, 1674913649]
    ⟨p2, p2, p3, p7, p17, p1674913649⟩ (by decide +kernel)

theorem p2392834640639 : Nat.Prime 2392834640639 :=
  certified 2392834640639 7 42 [2, 13, 109, 844331207]
    ⟨p2, p13, p109, p844331207⟩ (by decide +kernel)

theorem p2393608142257 : Nat.Prime 2393608142257 :=
  certified 2393608142257 7 42 [2, 2, 2, 2, 3, 71, 10781, 65147]
    ⟨p2, p2, p2, p2, p3, p71, p10781, p65147⟩ (by decide +kernel)

theorem p2394004223987 : Nat.Prime 2394004223987 :=
  certified 2394004223987 2 42 [2, 2351, 509145943]
    ⟨p2, p2351, p509145943⟩ (by decide +kernel)

theorem p2394282738389 : Nat.Prime 2394282738389 :=
  certified 2394282738389 2 42 [2, 2, 43, 13920248479]
    ⟨p2, p2, p43, p13920248479⟩ (by decide +kernel)

theorem p2394394148681 : Nat.Prime 2394394148681 :=
  certified 2394394148681 3 42 [2, 2, 2, 5, 77369, 773693]
    ⟨p2, p2, p2, p5, p77369, p773693⟩ (by decide +kernel)

theorem p2394610787147 : Nat.Prime 2394610787147 :=
  certified 2394610787147 2 42 [2, 1627, 735897599]
    ⟨p2, p1627, p735897599⟩ (by decide +kernel)

theorem p2394666495829 : Nat.Prime 2394666495829 :=
  certified 2394666495829 2 42 [2, 2, 3, 3, 66518513773]
    ⟨p2, p2, p3, p3, p66518513773⟩ (by decide +kernel)

theorem p2394685065527 : Nat.Prime 2394685065527 :=
  certified 2394685065527 5 42 [2, 13, 157, 586645043]
    ⟨p2, p13, p157, p586645043⟩ (by decide +kernel)

theorem p2394815055359 : Nat.Prime 2394815055359 :=
  certified 2394815055359 11 42 [2, 11, 491, 221701079]
    ⟨p2, p11, p491, p221701079⟩ (by decide +kernel)

theorem p2395192664857 : Nat.Prime 2395192664857 :=
  certified 2395192664857 5 42 [2, 2, 2, 3, 17, 37, 10457, 15173]
    ⟨p2, p2, p2, p3, p17, p37, p10457, p15173⟩ (by decide +kernel)

theorem p2395434048671 : Nat.Prime 2395434048671 :=
  certified 2395434048671 11 42 [2, 5, 13, 18426415759]
    ⟨p2, p5, p13, p18426415759⟩ (by decide +kernel)

theorem p2395446484549 : Nat.Prime 2395446484549 :=
  certified 2395446484549 6 42 [2, 2, 3, 13, 15355426183]
    ⟨p2, p2, p3, p13, p15355426183⟩ (by decide +kernel)

theorem p2395595068421 : Nat.Prime 2395595068421 :=
  certified 2395595068421 2 42 [2, 2, 5, 37, 3237290633]
    ⟨p2, p2, p5, p37, p3237290633⟩ (by decide +kernel)

theorem p2395601241811 : Nat.Prime 2395601241811 :=
  certified 2395601241811 10 42 [2, 3, 5, 7, 11407624961]
    ⟨p2, p3, p5, p7, p11407624961⟩ (by decide +kernel)

theorem p2395768421759 : Nat.Prime 2395768421759 :=
  certified 2395768421759 11 42 [2, 881, 1359686959]
    ⟨p2, p881, p1359686959⟩ (by decide +kernel)

theorem p2395836526723 : Nat.Prime 2395836526723 :=
  certified 2395836526723 2 42 [2, 3, 59, 6767899793]
    ⟨p2, p3, p59, p6767899793⟩ (by decide +kernel)

theorem p2395972739261 : Nat.Prime 2395972739261 :=
  certified 2395972739261 3 42 [2, 2, 5, 37, 7057, 458807]
    ⟨p2, p2, p5, p37, p7057, p458807⟩ (by decide +kernel)

theorem p2396765326157 : Nat.Prime 2396765326157 :=
  certified 2396765326157 2 42 [2, 2, 239, 18679, 134219]
    ⟨p2, p2, p239, p18679, p134219⟩ (by decide +kernel)

theorem p2398927029397 : Nat.Prime 2398927029397 :=
  certified 2398927029397 2 42 [2, 2, 3, 199910585783]
    ⟨p2, p2, p3, p199910585783⟩ (by decide +kernel)

theorem p2399236808807 : Nat.Prime 2399236808807 :=
  certified 2399236808807 5 42 [2, 1199618404403]
    ⟨p2, p1199618404403⟩ (by decide +kernel)

theorem p2399373118069 : Nat.Prime 2399373118069 :=
  certified 2399373118069 2 42 [2, 2, 3, 199947759839]
    ⟨p2, p2, p3, p199947759839⟩ (by decide +kernel)

theorem p2400277814063 : Nat.Prime 2400277814063 :=
  certified 2400277814063 5 42 [2, 6421, 186908411]
    ⟨p2, p6421, p186908411⟩ (by decide +kernel)

theorem p2400389363683 : Nat.Prime 2400389363683 :=
  certified 2400389363683 2 42 [2, 3, 3, 3, 44451654883]
    ⟨p2, p3, p3, p3, p44451654883⟩ (by decide +kernel)

theorem p2400878973289 : Nat.Prime 2400878973289 :=
  certified 2400878973289 14 42 [2, 2, 2, 3, 100036623887]
    ⟨p2, p2, p2, p3, p100036623887⟩ (by decide +kernel)

theorem p2401095905207 : Nat.Prime 2401095905207 :=
  certified 2401095905207 5 42 [2, 71, 5701, 2965993]
    ⟨p2, p71, p5701, p2965993⟩ (by decide +kernel)

theorem p2401176482317 : Nat.Prime 2401176482317 :=
  certified 2401176482317 6 42 [2, 2, 3, 3, 3, 23, 966657199]
    ⟨p2, p2, p3, p3, p3, p23, p966657199⟩ (by decide +kernel)

theorem p2401839745199 : Nat.Prime 2401839745199 :=
  certified 2401839745199 11 42 [2, 17, 31, 2278785337]
    ⟨p2, p17, p31, p2278785337⟩ (by decide +kernel)

theorem p2402713904741 : Nat.Prime 2402713904741 :=
  certified 2402713904741 3 42 [2, 2, 5, 79, 1520705003]
    ⟨p2, p2, p5, p79, p1520705003⟩ (by decide +kernel)

theorem p2403129341189 : Nat.Prime 2403129341189 :=
  certified 2403129341189 2 42 [2, 2, 887, 677319431]
    ⟨p2, p2, p887, p677319431⟩ (by decide +kernel)

theorem p2403457994471 : Nat.Prime 2403457994471 :=
  certified 2403457994471 7 42 [2, 5, 13, 18488138419]
    ⟨p2, p5, p13, p18488138419⟩ (by decide +kernel)

theorem p2403836285699 : Nat.Prime 2403836285699 :=
  certified 2403836285699 2 42 [2, 103, 11669108183]
    ⟨p2, p103, p11669108183⟩ (by decide +kernel)

theorem p2404208403539 : Nat.Prime 2404208403539 :=
  certified 2404208403539 2 42 [2, 1202104201769]
    ⟨p2, p1202104201769⟩ (by decide +kernel)

theorem p2404394473277 : Nat.Prime 2404394473277 :=
  certified 2404394473277 2 42 [2, 2, 601098618319]
    ⟨p2, p2, p601098618319⟩ (by decide +kernel)

theorem p2404834866913 : Nat.Prime 2404834866913 :=
  certified 2404834866913 7 42 [2, 2, 2, 2, 2, 3, 47, 532986451]
    ⟨p2, p2, p2, p2, p2, p3, p47, p532986451⟩ (by decide +kernel)

theorem p2404946522351 : Nat.Prime 2404946522351 :=
  certified 2404946522351 7 42 [2, 5, 5, 563, 85433269]
    ⟨p2, p5, p5, p563, p85433269⟩ (by decide +kernel)

theorem p2405659938173 : Nat.Prime 2405659938173 :=
  certified 2405659938173 2 42 [2, 2, 134207, 4481249]
    ⟨p2, p2, p134207, p4481249⟩ (by decide +kernel)

theorem p2405858472811 : Nat.Prime 2405858472811 :=
  certified 2405858472811 2 42 [2, 3, 3, 5, 13, 3307, 621799]
    ⟨p2, p3, p3, p5, p13, p3307, p621799⟩ (by decide +kernel)

theorem p2405932925261 : Nat.Prime 2405932925261 :=
  certified 2405932925261 2 42 [2, 2, 5, 41, 2934064543]
    ⟨p2, p2, p5, p41, p2934064543⟩ (by decide +kernel)

theorem p2406665103587 : Nat.Prime 2406665103587 :=
  certified 2406665103587 2 42 [2, 19379, 62094667]
    ⟨p2, p19379, p62094667⟩ (by decide +kernel)

theorem p2407465663189 : Nat.Prime 2407465663189 :=
  certified 2407465663189 2 42 [2, 2, 3, 191, 1050377689]
    ⟨p2, p2, p3, p191, p1050377689⟩ (by decide +kernel)

theorem p2407651858867 : Nat.Prime 2407651858867 :=
  certified 2407651858867 2 42 [2, 3, 401275309811]
    ⟨p2, p3, p401275309811⟩ (by decide +kernel)

theorem p2407869096317 : Nat.Prime 2407869096317 :=
  certified 2407869096317 2 42 [2, 2, 241, 2497789519]
    ⟨p2, p2, p241, p2497789519⟩ (by decide +kernel)

theorem p2408694687557 : Nat.Prime 2408694687557 :=
  certified 2408694687557 2 42 [2, 2, 41, 2647, 5548607]
    ⟨p2, p2, p41, p2647, p5548607⟩ (by decide +kernel)

theorem p2409439704167 : Nat.Prime 2409439704167 :=
  certified 2409439704167 5 42 [2, 11, 109519986553]
    ⟨p2, p11, p109519986553⟩ (by decide +kernel)

theorem p2409861923207 : Nat.Prime 2409861923207 :=
  certified 2409861923207 5 42 [2, 17, 136397, 519647]
    ⟨p2, p17, p136397, p519647⟩ (by decide +kernel)

theorem p2409998540879 : Nat.Prime 2409998540879 :=
  certified 2409998540879 13 42 [2, 151607, 7948177]
    ⟨p2, p151607, p7948177⟩ (by decide +kernel)

theorem p2410625759083 : Nat.Prime 2410625759083 :=
  certified 2410625759083 2 42 [2, 3, 761, 12953, 40759]
    ⟨p2, p3, p761, p12953, p40759⟩ (by decide +kernel)

theorem p2410743759629 : Nat.Prime 2410743759629 :=
  certified 2410743759629 2 42 [2, 2, 422377, 1426891]
    ⟨p2, p2, p422377, p1426891⟩ (by decide +kernel)

theorem p2410905238501 : Nat.Prime 2410905238501 :=
  certified 2410905238501 2 42 [2, 2, 3, 5, 5, 5, 11, 146115469]
    ⟨p2, p2, p3, p5, p5, p5, p11, p146115469⟩ (by decide +kernel)

theorem p2411650596557 : Nat.Prime 2411650596557 :=
  certified 2411650596557 2 42 [2, 2, 359, 1679422421]
    ⟨p2, p2, p359, p1679422421⟩ (by decide +kernel)

theorem p2411861802281 : Nat.Prime 2411861802281 :=
  certified 2411861802281 6 42 [2, 2, 2, 5, 7, 11093, 776507]
    ⟨p2, p2, p2, p5, p7, p11093, p776507⟩ (by decide +kernel)

theorem p2412141352921 : Nat.Prime 2412141352921 :=
  certified 2412141352921 7 42 [2, 2, 2, 3, 3, 5, 13, 17257, 29867]
    ⟨p2, p2, p2, p3, p3, p5, p13, p17257, p29867⟩ (by decide +kernel)

theorem p2412358793267 : Nat.Prime 2412358793267 :=
  certified 2412358793267 2 42 [2, 59, 20443718587]
    ⟨p2, p59, p20443718587⟩ (by decide +kernel)

theorem p2412830981857 : Nat.Prime 2412830981857 :=
  certified 2412830981857 10 42 [2, 2, 2, 2, 2, 3, 25133656061]
    ⟨p2, p2, p2, p2, p2, p3, p25133656061⟩ (by decide +kernel)

theorem p2413054666723 : Nat.Prime 2413054666723 :=
  certified 2413054666723 3 42 [2, 3, 7, 809, 71018149]
    ⟨p2, p3, p7, p809, p71018149⟩ (by decide +kernel)

theorem p2413073307637 : Nat.Prime 2413073307637 :=
  certified 2413073307637 5 42 [2, 2, 3, 3, 3, 22343271367]
    ⟨p2, p2, p3, p3, p3, p22343271367⟩ (by decide +kernel)

theorem p2413104375887 : Nat.Prime 2413104375887 :=
  certified 2413104375887 5 42 [2, 1206552187943]
    ⟨p2, p1206552187943⟩ (by decide +kernel)

theorem p2414005441847 : Nat.Prime 2414005441847 :=
  certified 2414005441847 5 42 [2, 2797, 431534759]
    ⟨p2, p2797, p431534759⟩ (by decide +kernel)

theorem p2414055160717 : Nat.Prime 2414055160717 :=
  certified 2414055160717 6 42 [2, 2, 3, 17, 17, 29, 419, 57287]
    ⟨p2, p2, p3, p17, p17, p29, p419, p57287⟩ (by decide +kernel)

theorem p2414073805421 : Nat.Prime 2414073805421 :=
  certified 2414073805421 2 42 [2, 2, 5, 89, 1259, 1077221]
    ⟨p2, p2, p5, p89, p1259, p1077221⟩ (by decide +kernel)

theorem p2414117309987 : Nat.Prime 2414117309987 :=
  certified 2414117309987 2 42 [2, 1207058654993]
    ⟨p2, p1207058654993⟩ (by decide +kernel)

theorem p2414359700029 : Nat.Prime 2414359700029 :=
  certified 2414359700029 2 42 [2, 2, 3, 3, 67065547223]
    ⟨p2, p2, p3, p3, p67065547223⟩ (by decide +kernel)

theorem p2415049645829 : Nat.Prime 2415049645829 :=
  certified 2415049645829 2 42 [2, 2, 603762411457]
    ⟨p2, p2, p603762411457⟩ (by decide +kernel)

theorem p2415441280381 : Nat.Prime 2415441280381 :=
  certified 2415441280381 6 42 [2, 2, 3, 5, 40257354673]
    ⟨p2, p2, p3, p5, p40257354673⟩ (by decide +kernel)

theorem p2415776992703 : Nat.Prime 2415776992703 :=
  certified 2415776992703 5 42 [2, 1207888496351]
    ⟨p2, p1207888496351⟩ (by decide +kernel)

theorem p2415845381017 : Nat.Prime 2415845381017 :=
  certified 2415845381017 5 42 [2, 2, 2, 3, 100660224209]
    ⟨p2, p2, p2, p3, p100660224209⟩ (by decide +kernel)

theorem p2416000813561 : Nat.Prime 2416000813561 :=
  certified 2416000813561 14 42 [2, 2, 2, 3, 3, 5, 337, 19914283]
    ⟨p2, p2, p2, p3, p3, p5, p337, p19914283⟩ (by decide +kernel)

theorem p2416094075257 : Nat.Prime 2416094075257 :=
  certified 2416094075257 5 42 [2, 2, 2, 3, 179, 5009, 112279]
    ⟨p2, p2, p2, p3, p179, p5009, p112279⟩ (by decide +kernel)

theorem p2416162468793 : Nat.Prime 2416162468793 :=
  certified 2416162468793 3 42 [2, 2, 2, 79, 4919, 777199]
    ⟨p2, p2, p2, p79, p4919, p777199⟩ (by decide +kernel)

theorem p2416653684311 : Nat.Prime 2416653684311 :=
  certified 2416653684311 11 42 [2, 5, 241665368431]
    ⟨p2, p5, p241665368431⟩ (by decide +kernel)

theorem p2416684775581 : Nat.Prime 2416684775581 :=
  certified 2416684775581 6 42 [2, 2, 3, 3, 3, 5, 223, 20068799]
    ⟨p2, p2, p3, p3, p3, p5, p223, p20068799⟩ (by decide +kernel)

theorem p2416728303887 : Nat.Prime 2416728303887 :=
  certified 2416728303887 5 42 [2, 13, 92951088611]
    ⟨p2, p13, p92951088611⟩ (by decide +kernel)

theorem p2417468341987 : Nat.Prime 2417468341987 :=
  certified 2417468341987 2 42 [2, 3, 3, 3, 19, 47, 50132063]
    ⟨p2, p3, p3, p3, p19, p47, p50132063⟩ (by decide +kernel)

theorem p2418426206621 : Nat.Prime 2418426206621 :=
  certified 2418426206621 3 42 [2, 2, 5, 83, 1456883257]
    ⟨p2, p2, p5, p83, p1456883257⟩ (by decide +kernel)

theorem p2418438647663 : Nat.Prime 2418438647663 :=
  certified 2418438647663 5 42 [2, 1209219323831]
    ⟨p2, p1209219323831⟩ (by decide +kernel)

theorem p2418531956549 : Nat.Prime 2418531956549 :=
  certified 2418531956549 2 42 [2, 2, 353, 12601, 135929]
    ⟨p2, p2, p353, p12601, p135929⟩ (by decide +kernel)

theorem p2418612825719 : Nat.Prime 2418612825719 :=
  certified 2418612825719 17 42 [2, 1209306412859]
    ⟨p2, p1209306412859⟩ (by decide +kernel)

theorem p2418643929379 : Nat.Prime 2418643929379 :=
  certified 2418643929379 2 42 [2, 3, 403107321563]
    ⟨p2, p3, p403107321563⟩ (by decide +kernel)

theorem p2418830557079 : Nat.Prime 2418830557079 :=
  certified 2418830557079 17 42 [2, 13, 409, 227461967]
    ⟨p2, p13, p409, p227461967⟩ (by decide +kernel)

theorem p2418923873341 : Nat.Prime 2418923873341 :=
  certified 2418923873341 6 42 [2, 2, 3, 3, 5, 13, 1033728151]
    ⟨p2, p2, p3, p3, p5, p13, p1033728151⟩ (by decide +kernel)

theorem p2419297157269 : Nat.Prime 2419297157269 :=
  certified 2419297157269 6 42 [2, 2, 3, 3, 1499, 44831687]
    ⟨p2, p2, p3, p3, p1499, p44831687⟩ (by decide +kernel)

theorem p2419602026869 : Nat.Prime 2419602026869 :=
  certified 2419602026869 6 42 [2, 2, 3, 3, 3, 13, 1723363267]
    ⟨p2, p2, p3, p3, p3, p13, p1723363267⟩ (by decide +kernel)

theorem p2419931805691 : Nat.Prime 2419931805691 :=
  certified 2419931805691 7 42 [2, 3, 5, 7, 11523484789]
    ⟨p2, p3, p5, p7, p11523484789⟩ (by decide +kernel)

theorem p2420006475767 : Nat.Prime 2420006475767 :=
  certified 2420006475767 5 42 [2, 11, 337, 326410369]
    ⟨p2, p11, p337, p326410369⟩ (by decide +kernel)

theorem p2420025143269 : Nat.Prime 2420025143269 :=
  certified 2420025143269 2 42 [2, 2, 3, 201668761939]
    ⟨p2, p2, p3, p201668761939⟩ (by decide +kernel)

theorem p2420174487461 : Nat.Prime 2420174487461 :=
  certified 2420174487461 2 42 [2, 2, 5, 121008724373]
    ⟨p2, p2, p5, p121008724373⟩ (by decide +kernel)

theorem p2421039528949 : Nat.Prime 2421039528949 :=
  certified 2421039528949 7 42 [2, 2, 3, 191, 1056299969]
    ⟨p2, p2, p3, p191, p1056299969⟩ (by decide +kernel)

theorem p2421188904049 : Nat.Prime 2421188904049 :=
  certified 2421188904049 14 42 [2, 2, 2, 2, 3, 11779, 4282319]
    ⟨p2, p2, p2, p2, p3, p11779, p4282319⟩ (by decide +kernel)

theorem p2421593485583 : Nat.Prime 2421593485583 :=
  certified 2421593485583 5 42 [2, 61, 19849126931]
    ⟨p2, p61, p19849126931⟩ (by decide +kernel)

theorem p2422141280309 : Nat.Prime 2422141280309 :=
  certified 2422141280309 2 42 [2, 2, 311, 1947058907]
    ⟨p2, p2, p311, p1947058907⟩ (by decide +kernel)

theorem p2422284464107 : Nat.Prime 2422284464107 :=
  certified 2422284464107 5 42 [2, 3, 3, 13, 17, 608920177]
    ⟨p2, p3, p3, p13, p17, p608920177⟩ (by decide +kernel)

theorem p2422359170447 : Nat.Prime 2422359170447 :=
  certified 2422359170447 5 42 [2, 47, 10067, 2559827]
    ⟨p2, p47, p10067, p2559827⟩ (by decide +kernel)

theorem p2422508586469 : Nat.Prime 2422508586469 :=
  certified 2422508586469 2 42 [2, 2, 3, 201875715539]
    ⟨p2, p2, p3, p201875715539⟩ (by decide +kernel)

theorem p2422533489539 : Nat.Prime 2422533489539 :=
  certified 2422533489539 2 42 [2, 31, 39073120799]
    ⟨p2, p31, p39073120799⟩ (by decide +kernel)

theorem p2422545941147 : Nat.Prime 2422545941147 :=
  certified 2422545941147 2 42 [2, 1211272970573]
    ⟨p2, p1211272970573⟩ (by decide +kernel)

theorem p2422695361847 : Nat.Prime 2422695361847 :=
  certified 2422695361847 5 42 [2, 29, 165811, 251917]
    ⟨p2, p29, p165811, p251917⟩ (by decide +kernel)

theorem p2422720264037 : Nat.Prime 2422720264037 :=
  certified 2422720264037 2 42 [2, 2, 17, 19, 1951, 961133]
    ⟨p2, p2, p17, p19, p1951, p961133⟩ (by decide +kernel)

theorem p2422751397317 : Nat.Prime 2422751397317 :=
  certified 2422751397317 2 42 [2, 2, 181, 3346341709]
    ⟨p2, p2, p181, p3346341709⟩ (by decide +kernel)

theorem p2422963034269 : Nat.Prime 2422963034269 :=
  certified 2422963034269 2 42 [2, 2, 3, 7, 137, 210545971]
    ⟨p2, p2, p3, p7, p137, p210545971⟩ (by decide +kernel)

theorem p2423747671867 : Nat.Prime 2423747671867 :=
  certified 2423747671867 2 42 [2, 3, 3, 134652648437]
    ⟨p2, p3, p3, p134652648437⟩ (by decide +kernel)

theorem p2424133783367 : Nat.Prime 2424133783367 :=
  certified 2424133783367 5 42 [2, 1212066891683]
    ⟨p2, p1212066891683⟩ (by decide +kernel)

theorem p2424308166341 : Nat.Prime 2424308166341 :=
  certified 2424308166341 2 42 [2, 2, 5, 3529, 34348373]
    ⟨p2, p2, p5, p3529, p34348373⟩ (by decide +kernel)

theorem p2424339306601 : Nat.Prime 2424339306601 :=
  certified 2424339306601 23 42 [2, 2, 2, 3, 5, 5, 743, 5438177]
    ⟨p2, p2, p2, p3, p5, p5, p743, p5438177⟩ (by decide +kernel)

theorem p2424495011857 : Nat.Prime 2424495011857 :=
  certified 2424495011857 5 42 [2, 2, 2, 2, 3, 19, 379, 7014347]
    ⟨p2, p2, p2, p2, p3, p19, p379, p7014347⟩ (by decide +kernel)

theorem p2424906098443 : Nat.Prime 2424906098443 :=
  certified 2424906098443 3 42 [2, 3, 3, 134717005469]
    ⟨p2, p3, p3, p134717005469⟩ (by decide +kernel)

theorem p2425423120117 : Nat.Prime 2425423120117 :=
  certified 2425423120117 2 42 [2, 2, 3, 29, 61, 114255847]
    ⟨p2, p2, p3, p29, p61, p114255847⟩ (by decide +kernel)

theorem p2425504104389 : Nat.Prime 2425504104389 :=
  certified 2425504104389 2 42 [2, 2, 606376026097]
    ⟨p2, p2, p606376026097⟩ (by decide +kernel)

theorem p2425747065359 : Nat.Prime 2425747065359 :=
  certified 2425747065359 7 42 [2, 276779, 4382101]
    ⟨p2, p276779, p4382101⟩ (by decide +kernel)

theorem p2426189410109 : Nat.Prime 2426189410109 :=
  certified 2426189410109 2 42 [2, 2, 17, 677, 1361, 38723]
    ⟨p2, p2, p17, p677, p1361, p38723⟩ (by decide +kernel)

theorem p2426233023749 : Nat.Prime 2426233023749 :=
  certified 2426233023749 2 42 [2, 2, 606558255937]
    ⟨p2, p2, p606558255937⟩ (by decide +kernel)

theorem p2426282868389 : Nat.Prime 2426282868389 :=
  certified 2426282868389 2 42 [2, 2, 79, 7678110343]
    ⟨p2, p2, p79, p7678110343⟩ (by decide +kernel)

theorem p2426326482863 : Nat.Prime 2426326482863 :=
  certified 2426326482863 5 42 [2, 241931, 5014501]
    ⟨p2, p241931, p5014501⟩ (by decide +kernel)

theorem p2426843655869 : Nat.Prime 2426843655869 :=
  certified 2426843655869 2 42 [2, 2, 606710913967]
    ⟨p2, p2, p606710913967⟩ (by decide +kernel)

theorem p2426999441627 : Nat.Prime 2426999441627 :=
  certified 2426999441627 2 42 [2, 2269, 3671, 145687]
    ⟨p2, p2269, p3671, p145687⟩ (by decide +kernel)

theorem p2427205086589 : Nat.Prime 2427205086589 :=
  certified 2427205086589 2 42 [2, 2, 3, 202267090549]
    ⟨p2, p2, p3, p202267090549⟩ (by decide +kernel)

theorem p2427672493789 : Nat.Prime 2427672493789 :=
  certified 2427672493789 10 42 [2, 2, 3, 202306041149]
    ⟨p2, p2, p3, p202306041149⟩ (by decide +kernel)

theorem p2428233441839 : Nat.Prime 2428233441839 :=
  certified 2428233441839 7 42 [2, 73, 1237, 13445219]
    ⟨p2, p73, p1237, p13445219⟩ (by decide +kernel)

theorem p2428308238189 : Nat.Prime 2428308238189 :=
  certified 2428308238189 2 42 [2, 2, 3, 7, 1949, 14832443]
    ⟨p2, p2, p3, p7, p1949, p14832443⟩ (by decide +kernel)

theorem p2428339405967 : Nat.Prime 2428339405967 :=
  certified 2428339405967 5 42 [2, 109, 11139171587]
    ⟨p2, p109, p11139171587⟩ (by decide +kernel)

theorem p2428570041749 : Nat.Prime 2428570041749 :=
  certified 2428570041749 2 42 [2, 2, 607142510437]
    ⟨p2, p2, p607142510437⟩ (by decide +kernel)

theorem p2428638611101 : Nat.Prime 2428638611101 :=
  certified 2428638611101 2 42 [2, 2, 3, 5, 5, 13, 43, 79, 183317]
    ⟨p2, p2, p3, p5, p5, p13, p43, p79, p183317⟩ (by decide +kernel)

theorem p2428869261193 : Nat.Prime 2428869261193 :=
  certified 2428869261193 5 42 [2, 2, 2, 3, 11, 61, 150823973]
    ⟨p2, p2, p2, p3, p11, p61, p150823973⟩ (by decide +kernel)

theorem p2428993941509 : Nat.Prime 2428993941509 :=
  certified 2428993941509 2 42 [2, 2, 211, 2877954907]
    ⟨p2, p2, p211, p2877954907⟩ (by decide +kernel)

theorem p2429050048679 : Nat.Prime 2429050048679 :=
  certified 2429050048679 7 42 [2, 11, 12983, 8504303]
    ⟨p2, p11, p12983, p8504303⟩ (by decide +kernel)

theorem p2429367999413 : Nat.Prime 2429367999413 :=
  certified 2429367999413 2 42 [2, 2, 607341999853]
    ⟨p2, p2, p607341999853⟩ (by decide +kernel)

theorem p2429486459717 : Nat.Prime 2429486459717 :=
  certified 2429486459717 2 42 [2, 2, 1249, 486286321]
    ⟨p2, p2, p1249, p486286321⟩ (by decide +kernel)

theorem p2429573746673 : Nat.Prime 2429573746673 :=
  certified 2429573746673 3 42 [2, 2, 2, 2, 194839, 779353]
    ⟨p2, p2, p2, p2, p194839, p779353⟩ (by decide +kernel)

theorem p2429767030429 : Nat.Prime 2429767030429 :=
  certified 2429767030429 2 42 [2, 2, 3, 3, 4801, 14058223]
    ⟨p2, p2, p3, p3, p4801, p14058223⟩ (by decide +kernel)

theorem p2429891733719 : Nat.Prime 2429891733719 :=
  certified 2429891733719 7 42 [2, 1214945866859]
    ⟨p2, p1214945866859⟩ (by decide +kernel)

theorem p2429985263269 : Nat.Prime 2429985263269 :=
  certified 2429985263269 2 42 [2, 2, 3, 17, 61, 195273647]
    ⟨p2, p2, p3, p17, p61, p195273647⟩ (by decide +kernel)

theorem p2430209741389 : Nat.Prime 2430209741389 :=
  certified 2430209741389 10 42 [2, 2, 3, 11, 11, 11, 13, 101, 115883]
    ⟨p2, p2, p3, p11, p11, p11, p13, p101, p115883⟩ (by decide +kernel)

theorem p2430664965403 : Nat.Prime 2430664965403 :=
  certified 2430664965403 3 42 [2, 3, 59, 991, 6928643]
    ⟨p2, p3, p59, p991, p6928643⟩ (by decide +kernel)

theorem p2430833346673 : Nat.Prime 2430833346673 :=
  certified 2430833346673 5 42 [2, 2, 2, 2, 3, 50642361389]
    ⟨p2, p2, p2, p2, p3, p50642361389⟩ (by decide +kernel)

theorem p2431575541181 : Nat.Prime 2431575541181 :=
  certified 2431575541181 2 42 [2, 2, 5, 121578777059]
    ⟨p2, p2, p5, p121578777059⟩ (by decide +kernel)

theorem p2432361517589 : Nat.Prime 2432361517589 :=
  certified 2432361517589 2 42 [2, 2, 89, 2713, 2518421]
    ⟨p2, p2, p89, p2713, p2518421⟩ (by decide +kernel)

theorem p2432511241799 : Nat.Prime 2432511241799 :=
  certified 2432511241799 7 42 [2, 11, 997, 110901397]
    ⟨p2, p11, p997, p110901397⟩ (by decide +kernel)

theorem p2433259931827 : Nat.Prime 2433259931827 :=
  certified 2433259931827 3 42 [2, 3, 89, 197, 23130287]
    ⟨p2, p3, p89, p197, p23130287⟩ (by decide +kernel)

theorem p2433634320077 : Nat.Prime 2433634320077 :=
  certified 2433634320077 2 42 [2, 2, 41, 50929, 291371]
    ⟨p2, p2, p41, p50929, p291371⟩ (by decide +kernel)

theorem p2434233401147 : Nat.Prime 2434233401147 :=
  certified 2434233401147 2 42 [2, 1217116700573]
    ⟨p2, p1217116700573⟩ (by decide +kernel)

theorem p2434351977901 : Nat.Prime 2434351977901 :=
  certified 2434351977901 2 42 [2, 2, 3, 3, 5, 5, 37, 73103663]
    ⟨p2, p2, p3, p3, p5, p5, p37, p73103663⟩ (by decide +kernel)

theorem p2434576657957 : Nat.Prime 2434576657957 :=
  certified 2434576657957 6 42 [2, 2, 3, 202881388163]
    ⟨p2, p2, p3, p202881388163⟩ (by decide +kernel)

theorem p2434913697239 : Nat.Prime 2434913697239 :=
  certified 2434913697239 7 42 [2, 11, 59, 1875896531]
    ⟨p2, p11, p59, p1875896531⟩ (by decide +kernel)

theorem p2435075983727 : Nat.Prime 2435075983727 :=
  certified 2435075983727 5 42 [2, 1217537991863]
    ⟨p2, p1217537991863⟩ (by decide +kernel)

theorem p2435250759829 : Nat.Prime 2435250759829 :=
  certified 2435250759829 6 42 [2, 2, 3, 29, 6997847011]
    ⟨p2, p2, p3, p29, p6997847011⟩ (by decide +kernel)

theorem p2435700212909 : Nat.Prime 2435700212909 :=
  certified 2435700212909 2 42 [2, 2, 37, 16457433871]
    ⟨p2, p2, p37, p16457433871⟩ (by decide +kernel)

theorem p2435731426463 : Nat.Prime 2435731426463 :=
  certified 2435731426463 5 42 [2, 467, 2607849493]
    ⟨p2, p467, p2607849493⟩ (by decide +kernel)

theorem p2436037329907 : Nat.Prime 2436037329907 :=
  certified 2436037329907 2 42 [2, 3, 3, 67, 89, 22695859]
    ⟨p2, p3, p3, p67, p89, p22695859⟩ (by decide +kernel)

theorem p2436337008949 : Nat.Prime 2436337008949 :=
  certified 2436337008949 2 42 [2, 2, 3, 251, 9907, 81647]
    ⟨p2, p2, p3, p251, p9907, p81647⟩ (by decide +kernel)

theorem p2436355739677 : Nat.Prime 2436355739677 :=
  certified 2436355739677 6 42 [2, 2, 3, 439, 462482107]
    ⟨p2, p2, p3, p439, p462482107⟩ (by decide +kernel)

theorem p2436617975087 : Nat.Prime 2436617975087 :=
  certified 2436617975087 5 42 [2, 457, 937, 2845127]
    ⟨p2, p457, p937, p2845127⟩ (by decide +kernel)

theorem p2436636706633 : Nat.Prime 2436636706633 :=
  certified 2436636706633 5 42 [2, 2, 2, 3, 3, 116447, 290623]
    ⟨p2, p2, p2, p3, p3, p116447, p290623⟩ (by decide +kernel)

theorem p2436780317207 : Nat.Prime 2436780317207 :=
  certified 2436780317207 5 42 [2, 1218390158603]
    ⟨p2, p1218390158603⟩ (by decide +kernel)

theorem p2436836515367 : Nat.Prime 2436836515367 :=
  certified 2436836515367 5 42 [2, 11, 96337, 1149769]
    ⟨p2, p11, p96337, p1149769⟩ (by decide +kernel)

theorem p2437067554319 : Nat.Prime 2437067554319 :=
  certified 2437067554319 13 42 [2, 1218533777159]
    ⟨p2, p1218533777159⟩ (by decide +kernel)

theorem p2437810699781 : Nat.Prime 2437810699781 :=
  certified 2437810699781 3 42 [2, 2, 5, 59, 2065941271]
    ⟨p2, p2, p5, p59, p2065941271⟩ (by decide +kernel)

theorem p2437948100429 : Nat.Prime 2437948100429 :=
  certified 2437948100429 2 42 [2, 2, 887, 687133061]
    ⟨p2, p2, p887, p687133061⟩ (by decide +kernel)

theorem p2438135471207 : Nat.Prime 2438135471207 :=
  certified 2438135471207 5 42 [2, 1219067735603]
    ⟨p2, p1219067735603⟩ (by decide +kernel)

theorem p2438147962823 : Nat.Prime 2438147962823 :=
  certified 2438147962823 5 42 [2, 11, 13, 8524992877]
    ⟨p2, p11, p13, p8524992877⟩ (by decide +kernel)

theorem p2438585190397 : Nat.Prime 2438585190397 :=
  certified 2438585190397 5 42 [2, 2, 3, 3, 67738477511]
    ⟨p2, p2, p3, p3, p67738477511⟩ (by decide +kernel)

theorem p2438616422447 : Nat.Prime 2438616422447 :=
  certified 2438616422447 5 42 [2, 37, 157, 209899847]
    ⟨p2, p37, p157, p209899847⟩ (by decide +kernel)

theorem p2439091173697 : Nat.Prime 2439091173697 :=
  certified 2439091173697 5 42 [2, 2, 2, 2, 2, 2, 3, 103, 123335921]
    ⟨p2, p2, p2, p2, p2, p2, p3, p103, p123335921⟩ (by decide +kernel)

theorem p2439272339869 : Nat.Prime 2439272339869 :=
  certified 2439272339869 2 42 [2, 2, 3, 7, 13, 2233765879]
    ⟨p2, p2, p3, p7, p13, p2233765879⟩ (by decide +kernel)

theorem p2440190776319 : Nat.Prime 2440190776319 :=
  certified 2440190776319 7 42 [2, 107, 11402760637]
    ⟨p2, p107, p11402760637⟩ (by decide +kernel)

theorem p2440490710829 : Nat.Prime 2440490710829 :=
  certified 2440490710829 2 42 [2, 2, 610122677707]
    ⟨p2, p2, p610122677707⟩ (by decide +kernel)

theorem p2440959395279 : Nat.Prime 2440959395279 :=
  certified 2440959395279 11 42 [2, 1220479697639]
    ⟨p2, p1220479697639⟩ (by decide +kernel)

theorem p2441146881361 : Nat.Prime 2441146881361 :=
  certified 2441146881361 7 42 [2, 2, 2, 2, 3, 5, 11, 53, 67, 260399]
    ⟨p2, p2, p2, p2, p3, p5, p11, p53, p67, p260399⟩ (by decide +kernel)

theorem p2441240627629 : Nat.Prime 2441240627629 :=
  certified 2441240627629 2 42 [2, 2, 3, 11, 18494247179]
    ⟨p2, p2, p3, p11, p18494247179⟩ (by decide +kernel)

theorem p2441315625787 : Nat.Prime 2441315625787 :=
  certified 2441315625787 2 42 [2, 3, 3, 19, 7138349783]
    ⟨p2, p3, p3, p19, p7138349783⟩ (by decide +kernel)

theorem p2441446875143 : Nat.Prime 2441446875143 :=
  certified 2441446875143 5 42 [2, 11, 11, 10088623451]
    ⟨p2, p11, p11, p10088623451⟩ (by decide +kernel)

theorem p2441503125781 : Nat.Prime 2441503125781 :=
  certified 2441503125781 2 42 [2, 2, 3, 5, 43, 946319041]
    ⟨p2, p2, p3, p5, p43, p946319041⟩ (by decide +kernel)

theorem p2441615629487 : Nat.Prime 2441615629487 :=
  certified 2441615629487 10 42 [2, 11, 11, 23, 59, 7435019]
    ⟨p2, p11, p11, p23, p59, p7435019⟩ (by decide +kernel)

theorem p2442553259519 : Nat.Prime 2442553259519 :=
  certified 2442553259519 7 42 [2, 47353, 25790903]
    ⟨p2, p47353, p25790903⟩ (by decide +kernel)

theorem p2443115924113 : Nat.Prime 2443115924113 :=
  certified 2443115924113 5 42 [2, 2, 2, 2, 3, 50898248419]
    ⟨p2, p2, p2, p2, p3, p50898248419⟩ (by decide +kernel)

theorem p2443228464877 : Nat.Prime 2443228464877 :=
  certified 2443228464877 6 42 [2, 2, 3, 7489, 27186857]
    ⟨p2, p2, p3, p7489, p27186857⟩ (by decide +kernel)

theorem p2443253474279 : Nat.Prime 2443253474279 :=
  certified 2443253474279 7 42 [2, 47, 25992058237]
    ⟨p2, p47, p25992058237⟩ (by decide +kernel)

theorem p2443341008117 : Nat.Prime 2443341008117 :=
  certified 2443341008117 2 42 [2, 2, 19, 32149223791]
    ⟨p2, p2, p19, p32149223791⟩ (by decide +kernel)

theorem p2443378522939 : Nat.Prime 2443378522939 :=
  certified 2443378522939 3 42 [2, 3, 407229753823]
    ⟨p2, p3, p407229753823⟩ (by decide +kernel)

theorem p2443459806629 : Nat.Prime 2443459806629 :=
  certified 2443459806629 2 42 [2, 2, 47, 251, 51781381]
    ⟨p2, p2, p47, p251, p51781381⟩ (by decide +kernel)

theorem p2443472311909 : Nat.Prime 2443472311909 :=
  certified 2443472311909 2 42 [2, 2, 3, 4157, 48983087]
    ⟨p2, p2, p3, p4157, p48983087⟩ (by decide +kernel)

theorem p2443759942007 : Nat.Prime 2443759942007 :=
  certified 2443759942007 5 42 [2, 59, 2089, 9913753]
    ⟨p2, p59, p2089, p9913753⟩ (by decide +kernel)

theorem p2443816219421 : Nat.Prime 2443816219421 :=
  certified 2443816219421 13 42 [2, 2, 5, 17, 7187694763]
    ⟨p2, p2, p5, p17, p7187694763⟩ (by decide +kernel)

theorem p2443847484917 : Nat.Prime 2443847484917 :=
  certified 2443847484917 2 42 [2, 2, 31, 19708447459]
    ⟨p2, p2, p31, p19708447459⟩ (by decide +kernel)

theorem p2444260208543 : Nat.Prime 2444260208543 :=
  certified 2444260208543 5 42 [2, 1222130104271]
    ⟨p2, p1222130104271⟩ (by decide +kernel)

theorem p2444285223197 : Nat.Prime 2444285223197 :=
  certified 2444285223197 2 42 [2, 2, 2579, 236941181]
    ⟨p2, p2, p2579, p236941181⟩ (by decide +kernel)

theorem p2444303984327 : Nat.Prime 2444303984327 :=
  certified 2444303984327 5 42 [2, 1222151992163]
    ⟨p2, p1222151992163⟩ (by decide +kernel)

theorem p2444491599157 : Nat.Prime 2444491599157 :=
  certified 2444491599157 7 42 [2, 2, 3, 3, 29, 751, 3117799]
    ⟨p2, p2, p3, p3, p29, p751, p3117799⟩ (by decide +kernel)

theorem p2444841832757 : Nat.Prime 2444841832757 :=
  certified 2444841832757 2 42 [2, 2, 611210458189]
    ⟨p2, p2, p611210458189⟩ (by decide +kernel)

theorem p2444904376991 : Nat.Prime 2444904376991 :=
  certified 2444904376991 13 42 [2, 5, 167, 1464014597]
    ⟨p2, p5, p167, p1464014597⟩ (by decide +kernel)

theorem p2444916886121 : Nat.Prime 2444916886121 :=
  certified 2444916886121 3 42 [2, 2, 2, 5, 17, 37, 2113, 45989]
    ⟨p2, p2, p2, p5, p17, p37, p2113, p45989⟩ (by decide +kernel)

theorem p2445442291241 : Nat.Prime 2445442291241 :=
  certified 2445442291241 3 42 [2, 2, 2, 5, 13, 23, 523, 390953]
    ⟨p2, p2, p2, p5, p13, p23, p523, p390953⟩ (by decide +kernel)

theorem p2445523609267 : Nat.Prime 2445523609267 :=
  certified 2445523609267 2 42 [2, 3, 3, 79, 1719777503]
    ⟨p2, p3, p3, p79, p1719777503⟩ (by decide +kernel)

theorem p2445761315423 : Nat.Prime 2445761315423 :=
  certified 2445761315423 5 42 [2, 1222880657711]
    ⟨p2, p1222880657711⟩ (by decide +kernel)

theorem p2445992776637 : Nat.Prime 2445992776637 :=
  certified 2445992776637 2 42 [2, 2, 197, 3104051747]
    ⟨p2, p2, p197, p3104051747⟩ (by decide +kernel)

theorem p2446011544703 : Nat.Prime 2446011544703 :=
  certified 2446011544703 5 42 [2, 11, 1163, 95599607]
    ⟨p2, p11, p1163, p95599607⟩ (by decide +kernel)

theorem p2446211737129 : Nat.Prime 2446211737129 :=
  certified 2446211737129 14 42 [2, 2, 2, 3, 1123, 90761789]
    ⟨p2, p2, p2, p3, p1123, p90761789⟩ (by decide +kernel)

theorem p2446349373407 : Nat.Prime 2446349373407 :=
  certified 2446349373407 5 42 [2, 17, 81847, 879097]
    ⟨p2, p17, p81847, p879097⟩ (by decide +kernel)

theorem p2446461989663 : Nat.Prime 2446461989663 :=
  certified 2446461989663 5 42 [2, 23, 71, 749069807]
    ⟨p2, p23, p71, p749069807⟩ (by decide +kernel)

theorem p2447062647457 : Nat.Prime 2447062647457 :=
  certified 2447062647457 11 42 [2, 2, 2, 2, 2, 3, 7, 41, 6359, 13967]
    ⟨p2, p2, p2, p2, p2, p3, p7, p41, p6359, p13967⟩ (by decide +kernel)

theorem p2447075161967 : Nat.Prime 2447075161967 :=
  certified 2447075161967 5 42 [2, 47, 587, 44348747]
    ⟨p2, p47, p587, p44348747⟩ (by decide +kernel)

theorem p2447150249567 : Nat.Prime 2447150249567 :=
  certified 2447150249567 5 42 [2, 11, 59, 61, 30906947]
    ⟨p2, p11, p59, p61, p30906947⟩ (by decide +kernel)

theorem p2447250367981 : Nat.Prime 2447250367981 :=
  certified 2447250367981 6 42 [2, 2, 3, 5, 11, 45989, 80627]
    ⟨p2, p2, p3, p5, p11, p45989, p80627⟩ (by decide +kernel)

theorem p2447431836293 : Nat.Prime 2447431836293 :=
  certified 2447431836293 2 42 [2, 2, 463, 1321507471]
    ⟨p2, p2, p463, p1321507471⟩ (by decide +kernel)

theorem p2447619572989 : Nat.Prime 2447619572989 :=
  certified 2447619572989 2 42 [2, 2, 3, 3, 67989432583]
    ⟨p2, p2, p3, p3, p67989432583⟩ (by decide +kernel)

theorem p2447663378957 : Nat.Prime 2447663378957 :=
  certified 2447663378957 2 42 [2, 2, 1129, 15629, 34679]
    ⟨p2, p2, p1129, p15629, p34679⟩ (by decide +kernel)

theorem p2448527050213 : Nat.Prime 2448527050213 :=
  certified 2448527050213 2 42 [2, 2, 3, 19, 10739153729]
    ⟨p2, p2, p3, p19, p10739153729⟩ (by decide +kernel)

theorem p2448620947229 : Nat.Prime 2448620947229 :=
  certified 2448620947229 2 42 [2, 2, 612155236807]
    ⟨p2, p2, p612155236807⟩ (by decide +kernel)

theorem p2448789895031 : Nat.Prime 2448789895031 :=
  certified 2448789895031 7 42 [2, 5, 43, 5694860221]
    ⟨p2, p5, p43, p5694860221⟩ (by decide +kernel)

theorem p2449409673479 : Nat.Prime 2449409673479 :=
  certified 2449409673479 13 42 [2, 1224704836739]
    ⟨p2, p1224704836739⟩ (by decide +kernel)

theorem p2449703913407 : Nat.Prime 2449703913407 :=
  certified 2449703913407 5 42 [2, 1224851956703]
    ⟨p2, p1224851956703⟩ (by decide +kernel)

theorem p2449747737881 : Nat.Prime 2449747737881 :=
  certified 2449747737881 6 42 [2, 2, 2, 5, 281, 557, 391291]
    ⟨p2, p2, p2, p5, p281, p557, p391291⟩ (by decide +kernel)

theorem p2449760259239 : Nat.Prime 2449760259239 :=
  certified 2449760259239 13 42 [2, 2903, 421935973]
    ⟨p2, p2903, p421935973⟩ (by decide +kernel)

theorem p2449779041327 : Nat.Prime 2449779041327 :=
  certified 2449779041327 5 42 [2, 1224889520663]
    ⟨p2, p1224889520663⟩ (by decide +kernel)

theorem p2449797823463 : Nat.Prime 2449797823463 :=
  certified 2449797823463 5 42 [2, 11, 47, 73, 32455391]
    ⟨p2, p11, p47, p73, p32455391⟩ (by decide +kernel)

theorem p2450423936677 : Nat.Prime 2450423936677 :=
  certified 2450423936677 2 42 [2, 2, 3, 173, 199, 5931449]
    ⟨p2, p2, p3, p173, p199, p5931449⟩ (by decide +kernel)

theorem p2450699451797 : Nat.Prime 2450699451797 :=
  certified 2450699451797 2 42 [2, 2, 59, 269, 38603419]
    ⟨p2, p2, p59, p269, p38603419⟩ (by decide +kernel)

theorem p2450762070893 : Nat.Prime 2450762070893 :=
  certified 2450762070893 2 42 [2, 2, 612690517723]
    ⟨p2, p2, p612690517723⟩ (by decide +kernel)

theorem p2450912360341 : Nat.Prime 2450912360341 :=
  certified 2450912360341 2 42 [2, 2, 3, 5, 40848539339]
    ⟨p2, p2, p3, p5, p40848539339⟩ (by decide +kernel)

theorem p2451006293741 : Nat.Prime 2451006293741 :=
  certified 2451006293741 2 42 [2, 2, 5, 499, 245591813]
    ⟨p2, p2, p5, p499, p245591813⟩ (by decide +kernel)

theorem p2451263053777 : Nat.Prime 2451263053777 :=
  certified 2451263053777 7 42 [2, 2, 2, 2, 3, 23, 67, 127, 260941]
    ⟨p2, p2, p2, p2, p3, p23, p67, p127, p260941⟩ (by decide +kernel)

theorem p2451394569577 : Nat.Prime 2451394569577 :=
  certified 2451394569577 11 42 [2, 2, 2, 3, 102141440399]
    ⟨p2, p2, p2, p3, p102141440399⟩ (by decide +kernel)

theorem p2452033414583 : Nat.Prime 2452033414583 :=
  certified 2452033414583 5 42 [2, 1549, 791489159]
    ⟨p2, p1549, p791489159⟩ (by decide +kernel)

theorem p2452509470399 : Nat.Prime 2452509470399 :=
  certified 2452509470399 7 42 [2, 13, 208837, 451679]
    ⟨p2, p13, p208837, p451679⟩ (by decide +kernel)

theorem p2452603434221 : Nat.Prime 2452603434221 :=
  certified 2452603434221 2 42 [2, 2, 5, 131, 936108181]
    ⟨p2, p2, p5, p131, p936108181⟩ (by decide +kernel)

theorem p2452615962887 : Nat.Prime 2452615962887 :=
  certified 2452615962887 5 42 [2, 15671, 78253333]
    ⟨p2, p15671, p78253333⟩ (by decide +kernel)

theorem p2452916660039 : Nat.Prime 2452916660039 :=
  certified 2452916660039 17 42 [2, 13, 94342948463]
    ⟨p2, p13, p94342948463⟩ (by decide +kernel)

theorem p2452979307413 : Nat.Prime 2452979307413 :=
  certified 2452979307413 2 42 [2, 2, 17, 27527, 1310467]
    ⟨p2, p2, p17, p27527, p1310467⟩ (by decide +kernel)

theorem p2453261231299 : Nat.Prime 2453261231299 :=
  certified 2453261231299 3 42 [2, 3, 17, 24051580699]
    ⟨p2, p3, p17, p24051580699⟩ (by decide +kernel)

theorem p2453461720421 : Nat.Prime 2453461720421 :=
  certified 2453461720421 2 42 [2, 2, 5, 122673086021]
    ⟨p2, p2, p5, p122673086021⟩ (by decide +kernel)

theorem p2453693546303 : Nat.Prime 2453693546303 :=
  certified 2453693546303 5 42 [2, 47, 107, 241, 1012259]
    ⟨p2, p47, p107, p241, p1012259⟩ (by decide +kernel)

theorem p2454144698029 : Nat.Prime 2454144698029 :=
  certified 2454144698029 2 42 [2, 2, 3, 139, 15233, 96587]
    ⟨p2, p2, p3, p139, p15233, p96587⟩ (by decide +kernel)

theorem p2454702428999 : Nat.Prime 2454702428999 :=
  certified 2454702428999 7 42 [2, 191, 6425922589]
    ⟨p2, p191, p6425922589⟩ (by decide +kernel)

theorem p2454765099173 : Nat.Prime 2454765099173 :=
  certified 2454765099173 2 42 [2, 2, 41, 14968079873]
    ⟨p2, p2, p41, p14968079873⟩ (by decide +kernel)

theorem p2455153673387 : Nat.Prime 2455153673387 :=
  certified 2455153673387 2 42 [2, 1227576836693]
    ⟨p2, p1227576836693⟩ (by decide +kernel)

theorem p2455761665507 : Nat.Prime 2455761665507 :=
  certified 2455761665507 2 42 [2, 19, 1549, 41720663]
    ⟨p2, p19, p1549, p41720663⟩ (by decide +kernel)

theorem p2455811812607 : Nat.Prime 2455811812607 :=
  certified 2455811812607 5 42 [2, 1227905906303]
    ⟨p2, p1227905906303⟩ (by decide +kernel)

theorem p2456419886201 : Nat.Prime 2456419886201 :=
  certified 2456419886201 11 42 [2, 2, 2, 5, 5, 7, 2239, 783647]
    ⟨p2, p2, p2, p5, p5, p7, p2239, p783647⟩ (by decide +kernel)

theorem p2456432424557 : Nat.Prime 2456432424557 :=
  certified 2456432424557 2 42 [2, 2, 11, 29, 29, 66382889]
    ⟨p2, p2, p11, p29, p29, p66382889⟩ (by decide +kernel)

theorem p2457335272919 : Nat.Prime 2457335272919 :=
  certified 2457335272919 7 42 [2, 109, 11272180151]
    ⟨p2, p109, p11272180151⟩ (by decide +kernel)

theorem p2457561010481 : Nat.Prime 2457561010481 :=
  certified 2457561010481 3 42 [2, 2, 2, 2, 5, 29, 151, 179, 39191]
    ⟨p2, p2, p2, p2, p5, p29, p151, p179, p39191⟩ (by decide +kernel)

theorem p2458112858567 : Nat.Prime 2458112858567 :=
  certified 2458112858567 5 42 [2, 1009, 26497, 45971]
    ⟨p2, p1009, p26497, p45971⟩ (by decide +kernel)

theorem p2458313545781 : Nat.Prime 2458313545781 :=
  certified 2458313545781 2 42 [2, 2, 5, 43, 12239, 233557]
    ⟨p2, p2, p5, p43, p12239, p233557⟩ (by decide +kernel)

theorem p2458727489087 : Nat.Prime 2458727489087 :=
  certified 2458727489087 5 42 [2, 11, 2351, 47537363]
    ⟨p2, p11, p2351, p47537363⟩ (by decide +kernel)

theorem p2458959563261 : Nat.Prime 2458959563261 :=
  certified 2458959563261 2 42 [2, 2, 5, 47, 521, 5020949]
    ⟨p2, p2, p5, p47, p521, p5020949⟩ (by decide +kernel)

theorem p2459103831407 : Nat.Prime 2459103831407 :=
  certified 2459103831407 5 42 [2, 38891, 31615333]
    ⟨p2, p38891, p31615333⟩ (by decide +kernel)

theorem p2459317104787 : Nat.Prime 2459317104787 :=
  certified 2459317104787 2 42 [2, 3, 264301, 1550831]
    ⟨p2, p3, p264301, p1550831⟩ (by decide +kernel)

theorem p2459386107047 : Nat.Prime 2459386107047 :=
  certified 2459386107047 5 42 [2, 11, 109, 241, 4255597]
    ⟨p2, p11, p109, p241, p4255597⟩ (by decide +kernel)

theorem p2459411198957 : Nat.Prime 2459411198957 :=
  certified 2459411198957 2 42 [2, 2, 189421, 3245959]
    ⟨p2, p2, p189421, p3245959⟩ (by decide +kernel)

theorem p2460220483003 : Nat.Prime 2460220483003 :=
  certified 2460220483003 3 42 [2, 3, 410036747167]
    ⟨p2, p3, p410036747167⟩ (by decide +kernel)

theorem p2460440079217 : Nat.Prime 2460440079217 :=
  certified 2460440079217 5 42 [2, 2, 2, 2, 3, 3, 7, 59, 211, 196073]
    ⟨p2, p2, p2, p2, p3, p3, p7, p59, p211, p196073⟩ (by decide +kernel)

theorem p2461343663627 : Nat.Prime 2461343663627 :=
  certified 2461343663627 2 42 [2, 59, 7589, 2748563]
    ⟨p2, p59, p7589, p2748563⟩ (by decide +kernel)

theorem p2461475450279 : Nat.Prime 2461475450279 :=
  certified 2461475450279 17 42 [2, 13, 94672132703]
    ⟨p2, p13, p94672132703⟩ (by decide +kernel)

theorem p2461801794143 : Nat.Prime 2461801794143 :=
  certified 2461801794143 5 42 [2, 59, 9491, 2198159]
    ⟨p2, p59, p9491, p2198159⟩ (by decide +kernel)

theorem p2461908486589 : Nat.Prime 2461908486589 :=
  certified 2461908486589 2 42 [2, 2, 3, 701, 292666249]
    ⟨p2, p2, p3, p701, p292666249⟩ (by decide +kernel)

theorem p2461927316357 : Nat.Prime 2461927316357 :=
  certified 2461927316357 2 42 [2, 2, 41, 107, 140296747]
    ⟨p2, p2, p41, p107, p140296747⟩ (by decide +kernel)

theorem p2462065387487 : Nat.Prime 2462065387487 :=
  certified 2462065387487 5 42 [2, 4651, 264681293]
    ⟨p2, p4651, p264681293⟩ (by decide +kernel)

theorem p2462077948123 : Nat.Prime 2462077948123 :=
  certified 2462077948123 2 42 [2, 3, 3, 13, 10521700633]
    ⟨p2, p3, p3, p13, p10521700633⟩ (by decide +kernel)

theorem p2462705628421 : Nat.Prime 2462705628421 :=
  certified 2462705628421 7 42 [2, 2, 3, 5, 73, 562261559]
    ⟨p2, p2, p3, p5, p73, p562261559⟩ (by decide +kernel)

theorem p2462724460247 : Nat.Prime 2462724460247 :=
  certified 2462724460247 5 42 [2, 431, 2856988933]
    ⟨p2, p431, p2856988933⟩ (by decide +kernel)

theorem p2463057164567 : Nat.Prime 2463057164567 :=
  certified 2463057164567 5 42 [2, 1231528582283]
    ⟨p2, p1231528582283⟩ (by decide +kernel)

theorem p2463245497703 : Nat.Prime 2463245497703 :=
  certified 2463245497703 5 42 [2, 11, 311963, 358907]
    ⟨p2, p11, p311963, p358907⟩ (by decide +kernel)

theorem p2463496619783 : Nat.Prime 2463496619783 :=
  certified 2463496619783 5 42 [2, 11, 503, 5749, 38723]
    ⟨p2, p11, p503, p5749, p38723⟩ (by decide +kernel)

theorem p2463641019647 : Nat.Prime 2463641019647 :=
  certified 2463641019647 5 42 [2, 3691, 333736253]
    ⟨p2, p3691, p333736253⟩ (by decide +kernel)

theorem p2464111922981 : Nat.Prime 2464111922981 :=
  certified 2464111922981 3 42 [2, 2, 5, 37, 89, 37414393]
    ⟨p2, p2, p5, p37, p89, p37414393⟩ (by decide +kernel)

theorem p2465154346559 : Nat.Prime 2465154346559 :=
  certified 2465154346559 7 42 [2, 251, 4910666029]
    ⟨p2, p251, p4910666029⟩ (by decide +kernel)

theorem p2465204588593 : Nat.Prime 2465204588593 :=
  certified 2465204588593 5 42 [2, 2, 2, 2, 3, 673, 76312673]
    ⟨p2, p2, p2, p2, p3, p673, p76312673⟩ (by decide +kernel)

theorem p2465506057247 : Nat.Prime 2465506057247 :=
  certified 2465506057247 5 42 [2, 61, 71, 479, 594227]
    ⟨p2, p61, p71, p479, p594227⟩ (by decide +kernel)

theorem p2465524899547 : Nat.Prime 2465524899547 :=
  certified 2465524899547 5 42 [2, 3, 401, 1024740191]
    ⟨p2, p3, p401, p1024740191⟩ (by decide +kernel)

theorem p2466021107423 : Nat.Prime 2466021107423 :=
  certified 2466021107423 5 42 [2, 640727, 1924393]
    ⟨p2, p640727, p1924393⟩ (by decide +kernel)

theorem p2466222117221 : Nat.Prime 2466222117221 :=
  certified 2466222117221 2 42 [2, 2, 5, 479, 257434459]
    ⟨p2, p2, p5, p479, p257434459⟩ (by decide +kernel)

theorem p2466322625147 : Nat.Prime 2466322625147 :=
  certified 2466322625147 2 42 [2, 1233161312573]
    ⟨p2, p1233161312573⟩ (by decide +kernel)

theorem p2466712112489 : Nat.Prime 2466712112489 :=
  certified 2466712112489 3 42 [2, 2, 2, 13, 30203, 785299]
    ⟨p2, p2, p2, p13, p30203, p785299⟩ (by decide +kernel)

theorem p2467283836079 : Nat.Prime 2467283836079 :=
  certified 2467283836079 37 42 [2, 1233641918039]
    ⟨p2, p1233641918039⟩ (by decide +kernel)

theorem p2467717384607 : Nat.Prime 2467717384607 :=
  certified 2467717384607 5 42 [2, 1233858692303]
    ⟨p2, p1233858692303⟩ (by decide +kernel)

theorem p2467937314919 : Nat.Prime 2467937314919 :=
  certified 2467937314919 13 42 [2, 167, 67547, 109391]
    ⟨p2, p167, p67547, p109391⟩ (by decide +kernel)

theorem p2467981302349 : Nat.Prime 2467981302349 :=
  certified 2467981302349 2 42 [2, 2, 3, 205665108529]
    ⟨p2, p2, p3, p205665108529⟩ (by decide +kernel)

theorem p2468634873701 : Nat.Prime 2468634873701 :=
  certified 2468634873701 2 42 [2, 2, 5, 5, 17, 251, 5785411]
    ⟨p2, p2, p5, p5, p17, p251, p5785411⟩ (by decide +kernel)

theorem p2469011973473 : Nat.Prime 2469011973473 :=
  certified 2469011973473 3 42 [2, 2, 2, 2, 2, 11, 11, 43, 151, 98207]
    ⟨p2, p2, p2, p2, p2, p11, p11, p43, p151, p98207⟩ (by decide +kernel)

theorem p2470181165521 : Nat.Prime 2470181165521 :=
  certified 2470181165521 7 42 [2, 2, 2, 2, 3, 5, 29, 354911087]
    ⟨p2, p2, p2, p2, p3, p5, p29, p354911087⟩ (by decide +kernel)

theorem p2470332049429 : Nat.Prime 2470332049429 :=
  certified 2470332049429 2 42 [2, 2, 3, 205861004119]
    ⟨p2, p2, p3, p205861004119⟩ (by decide +kernel)

theorem p2470369770893 : Nat.Prime 2470369770893 :=
  certified 2470369770893 2 42 [2, 2, 17, 36328967219]
    ⟨p2, p2, p17, p36328967219⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
