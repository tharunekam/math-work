import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD01S009
import SquareAdjacentStripPrimesD01S012
import SquareAdjacentStripPrimesD01S013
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
import SquareAdjacentStripPrimesD02S022
import SquareAdjacentStripPrimesD02S023
import SquareAdjacentStripPrimesD02S024
import SquareAdjacentStripPrimesD02S025
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S028
import SquareAdjacentStripPrimesD02S029
import SquareAdjacentStripPrimesD02S031
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S034
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S036
import SquareAdjacentStripPrimesD02S038
import SquareAdjacentStripPrimesD02S039
import SquareAdjacentStripPrimesD02S040
import SquareAdjacentStripPrimesD02S041
import SquareAdjacentStripPrimesD02S044
import SquareAdjacentStripPrimesD02S045
import SquareAdjacentStripPrimesD02S046
import SquareAdjacentStripPrimesD02S047
import SquareAdjacentStripPrimesD02S048
import SquareAdjacentStripPrimesD02S049
import SquareAdjacentStripPrimesD02S050
import SquareAdjacentStripPrimesD02S051
import SquareAdjacentStripPrimesD02S052
import SquareAdjacentStripPrimesD02S053
import SquareAdjacentStripPrimesD02S054
import SquareAdjacentStripPrimesD02S055
import SquareAdjacentStripPrimesD02S056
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
import SquareAdjacentStripPrimesD02S083
import SquareAdjacentStripPrimesD02S084
import SquareAdjacentStripPrimesD02S086
import SquareAdjacentStripPrimesD02S087
import SquareAdjacentStripPrimesD02S088
import SquareAdjacentStripPrimesD02S089
import SquareAdjacentStripPrimesD02S090
import SquareAdjacentStripPrimesD02S091
import SquareAdjacentStripPrimesD02S092
import SquareAdjacentStripPrimesD02S094
import SquareAdjacentStripPrimesD02S095
import SquareAdjacentStripPrimesD02S097
import SquareAdjacentStripPrimesD02S099
import SquareAdjacentStripPrimesD02S101
import SquareAdjacentStripPrimesD02S102

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p107612209829 : Nat.Prime 107612209829 :=
  certified 107612209829 2 37 [2, 2, 26903052457]
    ⟨p2, p2, p26903052457⟩ (by decide +kernel)

theorem p107627956411 : Nat.Prime 107627956411 :=
  certified 107627956411 2 37 [2, 3, 5, 13, 71, 3886889]
    ⟨p2, p3, p5, p13, p71, p3886889⟩ (by decide +kernel)

theorem p107648433313 : Nat.Prime 107648433313 :=
  certified 107648433313 10 37 [2, 2, 2, 2, 2, 3, 7, 3331, 48091]
    ⟨p2, p2, p2, p2, p2, p3, p7, p3331, p48091⟩ (by decide +kernel)

theorem p107661750041 : Nat.Prime 107661750041 :=
  certified 107661750041 3 37 [2, 2, 2, 5, 13, 17, 631, 19301]
    ⟨p2, p2, p2, p5, p13, p17, p631, p19301⟩ (by decide +kernel)

theorem p107674656421 : Nat.Prime 107674656421 :=
  certified 107674656421 2 37 [2, 2, 3, 5, 19, 197, 263, 1823]
    ⟨p2, p2, p3, p5, p19, p197, p263, p1823⟩ (by decide +kernel)

theorem p107723773357 : Nat.Prime 107723773357 :=
  certified 107723773357 5 37 [2, 2, 3, 269, 367, 90931]
    ⟨p2, p2, p3, p269, p367, p90931⟩ (by decide +kernel)

theorem p107743467037 : Nat.Prime 107743467037 :=
  certified 107743467037 2 37 [2, 2, 3, 1231, 7293763]
    ⟨p2, p2, p3, p1231, p7293763⟩ (by decide +kernel)

theorem p107761849057 : Nat.Prime 107761849057 :=
  certified 107761849057 5 37 [2, 2, 2, 2, 2, 3, 3, 727, 514681]
    ⟨p2, p2, p2, p2, p2, p3, p3, p727, p514681⟩ (by decide +kernel)

theorem p107769727921 : Nat.Prime 107769727921 :=
  certified 107769727921 13 37 [2, 2, 2, 2, 3, 5, 17, 1931, 13679]
    ⟨p2, p2, p2, p2, p3, p5, p17, p1931, p13679⟩ (by decide +kernel)

theorem p107779905097 : Nat.Prime 107779905097 :=
  certified 107779905097 10 37 [2, 2, 2, 3, 19, 37, 467, 13679]
    ⟨p2, p2, p2, p3, p19, p37, p467, p13679⟩ (by decide +kernel)

theorem p107782859357 : Nat.Prime 107782859357 :=
  certified 107782859357 2 37 [2, 2, 727, 5981, 6197]
    ⟨p2, p2, p727, p5981, p6197⟩ (by decide +kernel)

theorem p107791423739 : Nat.Prime 107791423739 :=
  certified 107791423739 2 37 [2, 1049, 51378181]
    ⟨p2, p1049, p51378181⟩ (by decide +kernel)

theorem p107802558863 : Nat.Prime 107802558863 :=
  certified 107802558863 5 37 [2, 443, 121673317]
    ⟨p2, p443, p121673317⟩ (by decide +kernel)

theorem p107832767617 : Nat.Prime 107832767617 :=
  certified 107832767617 5 37 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 733, 2027]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p7, p733, p2027⟩ (by decide +kernel)

theorem p107834081083 : Nat.Prime 107834081083 :=
  certified 107834081083 5 37 [2, 3, 7, 13, 197498317]
    ⟨p2, p3, p7, p13, p197498317⟩ (by decide +kernel)

theorem p107844589607 : Nat.Prime 107844589607 :=
  certified 107844589607 5 37 [2, 13, 37, 863, 129901]
    ⟨p2, p13, p37, p863, p129901⟩ (by decide +kernel)

theorem p107853784919 : Nat.Prime 107853784919 :=
  certified 107853784919 11 37 [2, 11, 1201, 4081969]
    ⟨p2, p11, p1201, p4081969⟩ (by decide +kernel)

theorem p107860353217 : Nat.Prime 107860353217 :=
  certified 107860353217 5 37 [2, 2, 2, 2, 2, 2, 3, 7, 11, 311, 23459]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p11, p311, p23459⟩ (by decide +kernel)

theorem p107862214301 : Nat.Prime 107862214301 :=
  certified 107862214301 2 37 [2, 2, 5, 5, 29, 151, 246317]
    ⟨p2, p2, p5, p5, p29, p151, p246317⟩ (by decide +kernel)

theorem p107865608029 : Nat.Prime 107865608029 :=
  certified 107865608029 6 37 [2, 2, 3, 131, 313, 219223]
    ⟨p2, p2, p3, p131, p313, p219223⟩ (by decide +kernel)

theorem p107872176719 : Nat.Prime 107872176719 :=
  certified 107872176719 13 37 [2, 2531, 21310189]
    ⟨p2, p2531, p21310189⟩ (by decide +kernel)

theorem p107889879719 : Nat.Prime 107889879719 :=
  certified 107889879719 13 37 [2, 19, 2839207361]
    ⟨p2, p19, p2839207361⟩ (by decide +kernel)

theorem p107899767307 : Nat.Prime 107899767307 :=
  certified 107899767307 2 37 [2, 3, 3, 3, 17627, 113357]
    ⟨p2, p3, p3, p3, p17627, p113357⟩ (by decide +kernel)

theorem p107901825107 : Nat.Prime 107901825107 :=
  certified 107901825107 2 37 [2, 25561, 2110673]
    ⟨p2, p25561, p2110673⟩ (by decide +kernel)

theorem p107940502823 : Nat.Prime 107940502823 :=
  certified 107940502823 5 37 [2, 107, 5077, 99349]
    ⟨p2, p107, p5077, p99349⟩ (by decide +kernel)

theorem p107964159221 : Nat.Prime 107964159221 :=
  certified 107964159221 2 37 [2, 2, 5, 1201, 4494761]
    ⟨p2, p2, p5, p1201, p4494761⟩ (by decide +kernel)

theorem p107970730897 : Nat.Prime 107970730897 :=
  certified 107970730897 10 37 [2, 2, 2, 2, 3, 7, 7, 7, 479, 13691]
    ⟨p2, p2, p2, p2, p3, p7, p7, p7, p479, p13691⟩ (by decide +kernel)

theorem p107997675503 : Nat.Prime 107997675503 :=
  certified 107997675503 5 37 [2, 1721, 31376431]
    ⟨p2, p1721, p31376431⟩ (by decide +kernel)

theorem p108021996881 : Nat.Prime 108021996881 :=
  certified 108021996881 3 37 [2, 2, 2, 2, 5, 7, 23, 1429, 5869]
    ⟨p2, p2, p2, p2, p5, p7, p23, p1429, p5869⟩ (by decide +kernel)

theorem p108035143943 : Nat.Prime 108035143943 :=
  certified 108035143943 5 37 [2, 11, 479, 10251959]
    ⟨p2, p11, p479, p10251959⟩ (by decide +kernel)

theorem p108037209139 : Nat.Prime 108037209139 :=
  certified 108037209139 13 37 [2, 3, 19, 101, 383, 24499]
    ⟨p2, p3, p19, p101, p383, p24499⟩ (by decide +kernel)

theorem p108059168099 : Nat.Prime 108059168099 :=
  certified 108059168099 6 37 [2, 7, 7718512007]
    ⟨p2, p7, p7718512007⟩ (by decide +kernel)

theorem p108062819999 : Nat.Prime 108062819999 :=
  certified 108062819999 7 37 [2, 7, 19, 1427, 284689]
    ⟨p2, p7, p19, p1427, p284689⟩ (by decide +kernel)

theorem p108078534983 : Nat.Prime 108078534983 :=
  certified 108078534983 5 37 [2, 11, 37, 61, 2176633]
    ⟨p2, p11, p37, p61, p2176633⟩ (by decide +kernel)

theorem p108102206341 : Nat.Prime 108102206341 :=
  certified 108102206341 6 37 [2, 2, 3, 3, 3, 3, 5, 66729757]
    ⟨p2, p2, p3, p3, p3, p3, p5, p66729757⟩ (by decide +kernel)

theorem p108128510569 : Nat.Prime 108128510569 :=
  certified 108128510569 11 37 [2, 2, 2, 3, 3, 13, 13, 8886301]
    ⟨p2, p2, p2, p3, p3, p13, p13, p8886301⟩ (by decide +kernel)

theorem p108133772491 : Nat.Prime 108133772491 :=
  certified 108133772491 10 37 [2, 3, 3, 5, 457, 2629073]
    ⟨p2, p3, p3, p5, p457, p2629073⟩ (by decide +kernel)

theorem p108141664777 : Nat.Prime 108141664777 :=
  certified 108141664777 7 37 [2, 2, 2, 3, 23, 229, 359, 2383]
    ⟨p2, p2, p2, p3, p23, p229, p359, p2383⟩ (by decide +kernel)

theorem p108191140403 : Nat.Prime 108191140403 :=
  certified 108191140403 2 37 [2, 54095570201]
    ⟨p2, p54095570201⟩ (by decide +kernel)

theorem p108195602717 : Nat.Prime 108195602717 :=
  certified 108195602717 2 37 [2, 2, 84979, 318301]
    ⟨p2, p2, p84979, p318301⟩ (by decide +kernel)

theorem p108199893143 : Nat.Prime 108199893143 :=
  certified 108199893143 5 37 [2, 11, 19, 29, 47, 189913]
    ⟨p2, p11, p19, p29, p47, p189913⟩ (by decide +kernel)

theorem p108218088257 : Nat.Prime 108218088257 :=
  certified 108218088257 3 37 [2, 2, 2, 2, 2, 2, 23, 73517723]
    ⟨p2, p2, p2, p2, p2, p2, p23, p73517723⟩ (by decide +kernel)

theorem p108258766727 : Nat.Prime 108258766727 :=
  certified 108258766727 5 37 [2, 11, 4920853033]
    ⟨p2, p11, p4920853033⟩ (by decide +kernel)

theorem p108275876629 : Nat.Prime 108275876629 :=
  certified 108275876629 2 37 [2, 2, 3, 37, 243864587]
    ⟨p2, p2, p3, p37, p243864587⟩ (by decide +kernel)

theorem p108279825427 : Nat.Prime 108279825427 :=
  certified 108279825427 3 37 [2, 3, 3, 12979, 463483]
    ⟨p2, p3, p3, p12979, p463483⟩ (by decide +kernel)

theorem p108294304381 : Nat.Prime 108294304381 :=
  certified 108294304381 37 37 [2, 2, 3, 5, 41453, 43541]
    ⟨p2, p2, p3, p5, p41453, p43541⟩ (by decide +kernel)

theorem p108295620793 : Nat.Prime 108295620793 :=
  certified 108295620793 5 37 [2, 2, 2, 3, 89, 50700197]
    ⟨p2, p2, p2, p3, p89, p50700197⟩ (by decide +kernel)

theorem p108299569909 : Nat.Prime 108299569909 :=
  certified 108299569909 2 37 [2, 2, 3, 5981, 1508939]
    ⟨p2, p2, p3, p5981, p1508939⟩ (by decide +kernel)

theorem p108332809699 : Nat.Prime 108332809699 :=
  certified 108332809699 10 37 [2, 3, 18055468283]
    ⟨p2, p3, p18055468283⟩ (by decide +kernel)

theorem p108373298347 : Nat.Prime 108373298347 :=
  certified 108373298347 2 37 [2, 3, 3, 21169, 284413]
    ⟨p2, p3, p3, p21169, p284413⟩ (by decide +kernel)

theorem p108378565441 : Nat.Prime 108378565441 :=
  certified 108378565441 14 37 [2, 2, 2, 2, 2, 2, 3, 5, 112894339]
    ⟨p2, p2, p2, p2, p2, p2, p3, p5, p112894339⟩ (by decide +kernel)

theorem p108391469089 : Nat.Prime 108391469089 :=
  certified 108391469089 11 37 [2, 2, 2, 2, 2, 3, 7, 41, 107, 36767]
    ⟨p2, p2, p2, p2, p2, p3, p7, p41, p107, p36767⟩ (by decide +kernel)

theorem p108397989877 : Nat.Prime 108397989877 :=
  certified 108397989877 2 37 [2, 2, 3, 11, 11, 53, 907, 1553]
    ⟨p2, p2, p3, p11, p11, p53, p907, p1553⟩ (by decide +kernel)

theorem p108410172041 : Nat.Prime 108410172041 :=
  certified 108410172041 3 37 [2, 2, 2, 5, 101, 163, 164627]
    ⟨p2, p2, p2, p5, p101, p163, p164627⟩ (by decide +kernel)

theorem p108416756849 : Nat.Prime 108416756849 :=
  certified 108416756849 3 37 [2, 2, 2, 2, 41161, 164623]
    ⟨p2, p2, p2, p2, p41161, p164623⟩ (by decide +kernel)

theorem p108425976937 : Nat.Prime 108425976937 :=
  certified 108425976937 10 37 [2, 2, 2, 3, 263, 313, 54881]
    ⟨p2, p2, p2, p3, p263, p313, p54881⟩ (by decide +kernel)

theorem p108433879321 : Nat.Prime 108433879321 :=
  certified 108433879321 7 37 [2, 2, 2, 3, 5, 13, 19, 1733, 2111]
    ⟨p2, p2, p2, p3, p5, p13, p19, p1733, p2111⟩ (by decide +kernel)

theorem p108444417469 : Nat.Prime 108444417469 :=
  certified 108444417469 2 37 [2, 2, 3, 181, 1777, 28097]
    ⟨p2, p2, p3, p181, p1777, p28097⟩ (by decide +kernel)

theorem p108449686463 : Nat.Prime 108449686463 :=
  certified 108449686463 5 37 [2, 13, 131, 683, 46619]
    ⟨p2, p13, p131, p683, p46619⟩ (by decide +kernel)

theorem p108452320987 : Nat.Prime 108452320987 :=
  certified 108452320987 2 37 [2, 3, 19, 67, 1021, 13907]
    ⟨p2, p3, p19, p67, p1021, p13907⟩ (by decide +kernel)

theorem p108494278943 : Nat.Prime 108494278943 :=
  certified 108494278943 5 37 [2, 7, 7, 103, 1213, 8861]
    ⟨p2, p7, p7, p103, p1213, p8861⟩ (by decide +kernel)

theorem p108552457561 : Nat.Prime 108552457561 :=
  certified 108552457561 23 37 [2, 2, 2, 3, 5, 17, 17, 19, 164743]
    ⟨p2, p2, p2, p3, p5, p17, p17, p19, p164743⟩ (by decide +kernel)

theorem p108563001067 : Nat.Prime 108563001067 :=
  certified 108563001067 3 37 [2, 3, 3, 13, 181, 2563229]
    ⟨p2, p3, p3, p13, p181, p2563229⟩ (by decide +kernel)

theorem p108567282251 : Nat.Prime 108567282251 :=
  certified 108567282251 2 37 [2, 5, 5, 5, 7, 509, 121883]
    ⟨p2, p5, p5, p5, p7, p509, p121883⟩ (by decide +kernel)

theorem p108572225999 : Nat.Prime 108572225999 :=
  certified 108572225999 23 37 [2, 29, 53, 977, 36151]
    ⟨p2, p29, p53, p977, p36151⟩ (by decide +kernel)

theorem p108613536599 : Nat.Prime 108613536599 :=
  certified 108613536599 7 37 [2, 7, 13591, 570827]
    ⟨p2, p7, p13591, p570827⟩ (by decide +kernel)

theorem p108627590329 : Nat.Prime 108627590329 :=
  certified 108627590329 7 37 [2, 2, 2, 3, 53, 85399049]
    ⟨p2, p2, p2, p3, p53, p85399049⟩ (by decide +kernel)

theorem p108647366521 : Nat.Prime 108647366521 :=
  certified 108647366521 39 37 [2, 2, 2, 3, 5, 7, 11, 11, 17, 227, 277]
    ⟨p2, p2, p2, p3, p5, p7, p11, p11, p17, p227, p277⟩ (by decide +kernel)

theorem p108677693329 : Nat.Prime 108677693329 :=
  certified 108677693329 11 37 [2, 2, 2, 2, 3, 2264118611]
    ⟨p2, p2, p2, p2, p3, p2264118611⟩ (by decide +kernel)

theorem p108682968217 : Nat.Prime 108682968217 :=
  certified 108682968217 5 37 [2, 2, 2, 3, 83, 191, 331, 863]
    ⟨p2, p2, p2, p3, p83, p191, p331, p863⟩ (by decide +kernel)

theorem p108693517943 : Nat.Prime 108693517943 :=
  certified 108693517943 5 37 [2, 109, 1021, 488339]
    ⟨p2, p109, p1021, p488339⟩ (by decide +kernel)

theorem p108712750561 : Nat.Prime 108712750561 :=
  certified 108712750561 11 37 [2, 2, 2, 2, 2, 3, 5, 17, 431, 30911]
    ⟨p2, p2, p2, p2, p2, p3, p5, p17, p431, p30911⟩ (by decide +kernel)

theorem p108750231521 : Nat.Prime 108750231521 :=
  certified 108750231521 6 37 [2, 2, 2, 2, 2, 5, 7, 7, 673, 20611]
    ⟨p2, p2, p2, p2, p2, p5, p7, p7, p673, p20611⟩ (by decide +kernel)

theorem p108770018639 : Nat.Prime 108770018639 :=
  certified 108770018639 7 37 [2, 67, 1319, 615403]
    ⟨p2, p67, p1319, p615403⟩ (by decide +kernel)

theorem p108805310587 : Nat.Prime 108805310587 :=
  certified 108805310587 2 37 [2, 3, 3, 3, 7, 19, 643, 23561]
    ⟨p2, p3, p3, p3, p7, p19, p643, p23561⟩ (by decide +kernel)

theorem p108895379597 : Nat.Prime 108895379597 :=
  certified 108895379597 2 37 [2, 2, 107, 757, 336101]
    ⟨p2, p2, p107, p757, p336101⟩ (by decide +kernel)

theorem p108904290037 : Nat.Prime 108904290037 :=
  certified 108904290037 2 37 [2, 2, 3, 17, 23, 41, 211, 2683]
    ⟨p2, p2, p3, p17, p23, p41, p211, p2683⟩ (by decide +kernel)

theorem p108911220287 : Nat.Prime 108911220287 :=
  certified 108911220287 5 37 [2, 11, 4950510013]
    ⟨p2, p11, p4950510013⟩ (by decide +kernel)

theorem p108920265611 : Nat.Prime 108920265611 :=
  certified 108920265611 2 37 [2, 5, 13, 401, 2089397]
    ⟨p2, p5, p13, p401, p2089397⟩ (by decide +kernel)

theorem p108921862901 : Nat.Prime 108921862901 :=
  certified 108921862901 2 37 [2, 2, 5, 5, 1089218629]
    ⟨p2, p2, p5, p5, p1089218629⟩ (by decide +kernel)

theorem p108927061637 : Nat.Prime 108927061637 :=
  certified 108927061637 2 37 [2, 2, 19, 1433250811]
    ⟨p2, p2, p19, p1433250811⟩ (by decide +kernel)

theorem p108930912193 : Nat.Prime 108930912193 :=
  certified 108930912193 15 37 [2, 2, 2, 2, 2, 2, 3, 3, 191, 990137]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p191, p990137⟩ (by decide +kernel)

theorem p108964029313 : Nat.Prime 108964029313 :=
  certified 108964029313 7 37 [2, 2, 2, 2, 2, 2, 2, 3, 3, 1367, 69193]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p1367, p69193⟩ (by decide +kernel)

theorem p108967990531 : Nat.Prime 108967990531 :=
  certified 108967990531 7 37 [2, 3, 5, 7, 71, 1049, 6967]
    ⟨p2, p3, p5, p7, p71, p1049, p6967⟩ (by decide +kernel)

theorem p108998362147 : Nat.Prime 108998362147 :=
  certified 108998362147 2 37 [2, 3, 131, 138674761]
    ⟨p2, p3, p131, p138674761⟩ (by decide +kernel)

theorem p109010247887 : Nat.Prime 109010247887 :=
  certified 109010247887 5 37 [2, 1093, 49867451]
    ⟨p2, p1093, p49867451⟩ (by decide +kernel)

theorem p109034021207 : Nat.Prime 109034021207 :=
  certified 109034021207 5 37 [2, 11, 37, 133948429]
    ⟨p2, p11, p37, p133948429⟩ (by decide +kernel)

theorem p109049871517 : Nat.Prime 109049871517 :=
  certified 109049871517 2 37 [2, 2, 3, 9087489293]
    ⟨p2, p2, p3, p9087489293⟩ (by decide +kernel)

theorem p109059117071 : Nat.Prime 109059117071 :=
  certified 109059117071 11 37 [2, 5, 19, 53, 10830101]
    ⟨p2, p5, p19, p53, p10830101⟩ (by decide +kernel)

theorem p109063080913 : Nat.Prime 109063080913 :=
  certified 109063080913 7 37 [2, 2, 2, 2, 3, 79, 1217, 23633]
    ⟨p2, p2, p2, p2, p3, p79, p1217, p23633⟩ (by decide +kernel)

theorem p109089502349 : Nat.Prime 109089502349 :=
  certified 109089502349 2 37 [2, 2, 27272375587]
    ⟨p2, p2, p27272375587⟩ (by decide +kernel)

theorem p109090823477 : Nat.Prime 109090823477 :=
  certified 109090823477 2 37 [2, 2, 27272705869]
    ⟨p2, p2, p27272705869⟩ (by decide +kernel)

theorem p109105356713 : Nat.Prime 109105356713 :=
  certified 109105356713 3 37 [2, 2, 2, 11, 317, 521, 7507]
    ⟨p2, p2, p2, p11, p317, p521, p7507⟩ (by decide +kernel)

theorem p109125506617 : Nat.Prime 109125506617 :=
  certified 109125506617 10 37 [2, 2, 2, 3, 7, 17, 29, 347, 3797]
    ⟨p2, p2, p2, p3, p7, p17, p29, p347, p3797⟩ (by decide +kernel)

theorem p109127886149 : Nat.Prime 109127886149 :=
  certified 109127886149 2 37 [2, 2, 47681, 572177]
    ⟨p2, p2, p47681, p572177⟩ (by decide +kernel)

theorem p109147722433 : Nat.Prime 109147722433 :=
  certified 109147722433 11 37 [2, 2, 2, 2, 2, 2, 3, 7, 31, 293, 8941]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p31, p293, p8941⟩ (by decide +kernel)

theorem p109184645749 : Nat.Prime 109184645749 :=
  certified 109184645749 2 37 [2, 2, 3, 5119, 1777441]
    ⟨p2, p2, p3, p5119, p1777441⟩ (by decide +kernel)

theorem p109185967249 : Nat.Prime 109185967249 :=
  certified 109185967249 17 37 [2, 2, 2, 2, 3, 24499, 92849]
    ⟨p2, p2, p2, p2, p3, p24499, p92849⟩ (by decide +kernel)

theorem p109236199069 : Nat.Prime 109236199069 :=
  certified 109236199069 2 37 [2, 2, 3, 3, 173, 433, 40507]
    ⟨p2, p2, p3, p3, p173, p433, p40507⟩ (by decide +kernel)

theorem p109275863581 : Nat.Prime 109275863581 :=
  certified 109275863581 7 37 [2, 2, 3, 3, 5, 13, 3617, 12911]
    ⟨p2, p2, p3, p3, p5, p13, p3617, p12911⟩ (by decide +kernel)

theorem p109287764473 : Nat.Prime 109287764473 :=
  certified 109287764473 7 37 [2, 2, 2, 3, 73, 1543, 40427]
    ⟨p2, p2, p2, p3, p73, p1543, p40427⟩ (by decide +kernel)

theorem p109303633133 : Nat.Prime 109303633133 :=
  certified 109303633133 2 37 [2, 2, 1093, 1217, 20543]
    ⟨p2, p2, p1093, p1217, p20543⟩ (by decide +kernel)

theorem p109324793429 : Nat.Prime 109324793429 :=
  certified 109324793429 2 37 [2, 2, 27331198357]
    ⟨p2, p2, p27331198357⟩ (by decide +kernel)

theorem p109336696901 : Nat.Prime 109336696901 :=
  certified 109336696901 3 37 [2, 2, 5, 5, 47, 3671, 6337]
    ⟨p2, p2, p5, p5, p47, p3671, p6337⟩ (by decide +kernel)

theorem p109338350227 : Nat.Prime 109338350227 :=
  certified 109338350227 2 37 [2, 3, 7, 7873, 330661]
    ⟨p2, p3, p7, p7873, p330661⟩ (by decide +kernel)

theorem p109349593069 : Nat.Prime 109349593069 :=
  certified 109349593069 2 37 [2, 2, 3, 17, 31, 1621, 10667]
    ⟨p2, p2, p3, p17, p31, p1621, p10667⟩ (by decide +kernel)

theorem p109394900981 : Nat.Prime 109394900981 :=
  certified 109394900981 2 37 [2, 2, 5, 131, 509, 82031]
    ⟨p2, p2, p5, p131, p509, p82031⟩ (by decide +kernel)

theorem p109406808067 : Nat.Prime 109406808067 :=
  certified 109406808067 2 37 [2, 3, 23, 29, 691, 39563]
    ⟨p2, p3, p23, p29, p691, p39563⟩ (by decide +kernel)

theorem p109424008033 : Nat.Prime 109424008033 :=
  certified 109424008033 5 37 [2, 2, 2, 2, 2, 3, 1361, 837497]
    ⟨p2, p2, p2, p2, p2, p3, p1361, p837497⟩ (by decide +kernel)

theorem p109443857251 : Nat.Prime 109443857251 :=
  certified 109443857251 10 37 [2, 3, 5, 5, 5, 7, 13, 1603573]
    ⟨p2, p3, p5, p5, p5, p7, p13, p1603573⟩ (by decide +kernel)

theorem p109454443393 : Nat.Prime 109454443393 :=
  certified 109454443393 10 37 [2, 2, 2, 2, 2, 2, 2, 3, 7, 1723, 23633]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p7, p1723, p23633⟩ (by decide +kernel)

theorem p109475728931 : Nat.Prime 109475728931 :=
  certified 109475728931 6 37 [2, 5, 19, 41, 89, 269, 587]
    ⟨p2, p5, p19, p41, p89, p269, p587⟩ (by decide +kernel)

theorem p109506060217 : Nat.Prime 109506060217 :=
  certified 109506060217 5 37 [2, 2, 2, 3, 3, 3, 7, 72424643]
    ⟨p2, p2, p2, p3, p3, p3, p7, p72424643⟩ (by decide +kernel)

theorem p109523269241 : Nat.Prime 109523269241 :=
  certified 109523269241 12 37 [2, 2, 2, 5, 7, 7, 11, 307, 16547]
    ⟨p2, p2, p2, p5, p7, p7, p11, p307, p16547⟩ (by decide +kernel)

theorem p109525572419 : Nat.Prime 109525572419 :=
  certified 109525572419 2 37 [2, 1721, 2309, 13781]
    ⟨p2, p1721, p2309, p13781⟩ (by decide +kernel)

theorem p109576125371 : Nat.Prime 109576125371 :=
  certified 109576125371 2 37 [2, 5, 10957612537]
    ⟨p2, p5, p10957612537⟩ (by decide +kernel)

theorem p109589467609 : Nat.Prime 109589467609 :=
  certified 109589467609 7 37 [2, 2, 2, 3, 3, 3079, 494341]
    ⟨p2, p2, p2, p3, p3, p3079, p494341⟩ (by decide +kernel)

theorem p109602709967 : Nat.Prime 109602709967 :=
  certified 109602709967 5 37 [2, 229, 9371, 25537]
    ⟨p2, p229, p9371, p25537⟩ (by decide +kernel)

theorem p109614696143 : Nat.Prime 109614696143 :=
  certified 109614696143 5 37 [2, 7, 23, 53, 167, 38461]
    ⟨p2, p7, p23, p53, p167, p38461⟩ (by decide +kernel)

theorem p109626547739 : Nat.Prime 109626547739 :=
  certified 109626547739 6 37 [2, 19, 12451, 231701]
    ⟨p2, p19, p12451, p231701⟩ (by decide +kernel)

theorem p109639225979 : Nat.Prime 109639225979 :=
  certified 109639225979 2 37 [2, 17, 37369, 86293]
    ⟨p2, p17, p37369, p86293⟩ (by decide +kernel)

theorem p109654361701 : Nat.Prime 109654361701 :=
  certified 109654361701 2 37 [2, 2, 3, 5, 5, 13, 139, 202277]
    ⟨p2, p2, p3, p5, p5, p13, p139, p202277⟩ (by decide +kernel)

theorem p109666283261 : Nat.Prime 109666283261 :=
  certified 109666283261 3 37 [2, 2, 5, 227, 503, 48023]
    ⟨p2, p2, p5, p227, p503, p48023⟩ (by decide +kernel)

theorem p109682179463 : Nat.Prime 109682179463 :=
  certified 109682179463 5 37 [2, 3767, 14558293]
    ⟨p2, p3767, p14558293⟩ (by decide +kernel)

theorem p109704701081 : Nat.Prime 109704701081 :=
  certified 109704701081 3 37 [2, 2, 2, 5, 13, 12739, 16561]
    ⟨p2, p2, p2, p5, p13, p12739, p16561⟩ (by decide +kernel)

theorem p109713975353 : Nat.Prime 109713975353 :=
  certified 109713975353 3 37 [2, 2, 2, 17, 4871, 165617]
    ⟨p2, p2, p2, p17, p4871, p165617⟩ (by decide +kernel)

theorem p109725899989 : Nat.Prime 109725899989 :=
  certified 109725899989 2 37 [2, 2, 3, 43, 523, 406591]
    ⟨p2, p2, p3, p43, p523, p406591⟩ (by decide +kernel)

theorem p109752829969 : Nat.Prime 109752829969 :=
  certified 109752829969 7 37 [2, 2, 2, 2, 3, 103, 619, 35863]
    ⟨p2, p2, p2, p2, p3, p103, p619, p35863⟩ (by decide +kernel)

theorem p109764328229 : Nat.Prime 109764328229 :=
  certified 109764328229 3 37 [2, 2, 43, 21961, 29059]
    ⟨p2, p2, p43, p21961, p29059⟩ (by decide +kernel)

theorem p109772279741 : Nat.Prime 109772279741 :=
  certified 109772279741 2 37 [2, 2, 5, 47, 151, 773371]
    ⟨p2, p2, p5, p47, p151, p773371⟩ (by decide +kernel)

theorem p109825297193 : Nat.Prime 109825297193 :=
  certified 109825297193 3 37 [2, 2, 2, 13, 6373, 165701]
    ⟨p2, p2, p2, p13, p6373, p165701⟩ (by decide +kernel)

theorem p109841204927 : Nat.Prime 109841204927 :=
  certified 109841204927 5 37 [2, 23, 2387852281]
    ⟨p2, p23, p2387852281⟩ (by decide +kernel)

theorem p109859765381 : Nat.Prime 109859765381 :=
  certified 109859765381 3 37 [2, 2, 5, 17, 323116957]
    ⟨p2, p2, p5, p17, p323116957⟩ (by decide +kernel)

theorem p109884957109 : Nat.Prime 109884957109 :=
  certified 109884957109 6 37 [2, 2, 3, 29, 315761371]
    ⟨p2, p2, p3, p29, p315761371⟩ (by decide +kernel)

theorem p109888978253 : Nat.Prime 109888978253 :=
  certified 109888978253 2 37 [2, 2, 103, 4673, 57077]
    ⟨p2, p2, p103, p4673, p57077⟩ (by decide +kernel)

theorem p109892912989 : Nat.Prime 109892912989 :=
  certified 109892912989 2 37 [2, 2, 3, 72673, 126013]
    ⟨p2, p2, p3, p72673, p126013⟩ (by decide +kernel)

theorem p109904847337 : Nat.Prime 109904847337 :=
  certified 109904847337 5 37 [2, 2, 2, 3, 3, 31, 5347, 9209]
    ⟨p2, p2, p2, p3, p3, p31, p5347, p9209⟩ (by decide +kernel)

theorem p109907499467 : Nat.Prime 109907499467 :=
  certified 109907499467 2 37 [2, 59, 223, 4176769]
    ⟨p2, p59, p223, p4176769⟩ (by decide +kernel)

theorem p109916782357 : Nat.Prime 109916782357 :=
  certified 109916782357 2 37 [2, 2, 3, 953, 1511, 6361]
    ⟨p2, p2, p3, p953, p1511, p6361⟩ (by decide +kernel)

theorem p109927391789 : Nat.Prime 109927391789 :=
  certified 109927391789 2 37 [2, 2, 17, 59, 79, 346831]
    ⟨p2, p2, p17, p59, p79, p346831⟩ (by decide +kernel)

theorem p109944633229 : Nat.Prime 109944633229 :=
  certified 109944633229 2 37 [2, 2, 3, 113, 1153, 70321]
    ⟨p2, p2, p3, p113, p1153, p70321⟩ (by decide +kernel)

theorem p109960549597 : Nat.Prime 109960549597 :=
  certified 109960549597 2 37 [2, 2, 3, 3, 3, 569, 1789373]
    ⟨p2, p2, p3, p3, p3, p569, p1789373⟩ (by decide +kernel)

theorem p109964528837 : Nat.Prime 109964528837 :=
  certified 109964528837 2 37 [2, 2, 136861, 200869]
    ⟨p2, p2, p136861, p200869⟩ (by decide +kernel)

theorem p110022899629 : Nat.Prime 110022899629 :=
  certified 110022899629 2 37 [2, 2, 3, 79, 139, 834949]
    ⟨p2, p2, p3, p79, p139, p834949⟩ (by decide +kernel)

theorem p110026935899 : Nat.Prime 110026935899 :=
  certified 110026935899 2 37 [2, 11, 521, 9599279]
    ⟨p2, p11, p521, p9599279⟩ (by decide +kernel)

theorem p110032187509 : Nat.Prime 110032187509 :=
  certified 110032187509 2 37 [2, 2, 3, 3, 3, 3, 3, 1483, 76333]
    ⟨p2, p2, p3, p3, p3, p3, p3, p1483, p76333⟩ (by decide +kernel)

theorem p110050764097 : Nat.Prime 110050764097 :=
  certified 110050764097 10 37 [2, 2, 2, 2, 2, 2, 3, 7, 13, 1481, 4253]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p13, p1481, p4253⟩ (by decide +kernel)

theorem p110060052997 : Nat.Prime 110060052997 :=
  certified 110060052997 2 37 [2, 2, 3, 9171671083]
    ⟨p2, p2, p3, p9171671083⟩ (by decide +kernel)

theorem p110078631937 : Nat.Prime 110078631937 :=
  certified 110078631937 31 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 13, 1823]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p7, p13, p1823⟩ (by decide +kernel)

theorem p110082061189 : Nat.Prime 110082061189 :=
  certified 110082061189 2 37 [2, 2, 3, 3, 11, 17, 89, 313, 587]
    ⟨p2, p2, p3, p3, p11, p17, p89, p313, p587⟩ (by decide +kernel)

theorem p110091903557 : Nat.Prime 110091903557 :=
  certified 110091903557 2 37 [2, 2, 359, 521, 147151]
    ⟨p2, p2, p359, p521, p147151⟩ (by decide +kernel)

theorem p110119776587 : Nat.Prime 110119776587 :=
  certified 110119776587 2 37 [2, 37, 1488105089]
    ⟨p2, p37, p1488105089⟩ (by decide +kernel)

theorem p110146325519 : Nat.Prime 110146325519 :=
  certified 110146325519 19 37 [2, 563, 599, 163307]
    ⟨p2, p563, p599, p163307⟩ (by decide +kernel)

theorem p110155618439 : Nat.Prime 110155618439 :=
  certified 110155618439 11 37 [2, 4591, 11996909]
    ⟨p2, p4591, p11996909⟩ (by decide +kernel)

theorem p110163583841 : Nat.Prime 110163583841 :=
  certified 110163583841 6 37 [2, 2, 2, 2, 2, 5, 19, 1747, 20743]
    ⟨p2, p2, p2, p2, p2, p5, p19, p1747, p20743⟩ (by decide +kernel)

theorem p110195449829 : Nat.Prime 110195449829 :=
  certified 110195449829 2 37 [2, 2, 17, 15493, 104597]
    ⟨p2, p2, p17, p15493, p104597⟩ (by decide +kernel)

theorem p110202088921 : Nat.Prime 110202088921 :=
  certified 110202088921 26 37 [2, 2, 2, 3, 5, 7, 11, 131, 181, 503]
    ⟨p2, p2, p2, p3, p5, p7, p11, p131, p181, p503⟩ (by decide +kernel)

theorem p110225571607 : Nat.Prime 110225571607 :=
  certified 110225571607 3 37 [2, 3, 3, 3, 3, 19, 3089, 11593]
    ⟨p2, p3, p3, p3, p3, p19, p3089, p11593⟩ (by decide +kernel)

theorem p110229975913 : Nat.Prime 110229975913 :=
  certified 110229975913 5 37 [2, 2, 2, 3, 7, 71, 167, 55337]
    ⟨p2, p2, p2, p3, p7, p71, p167, p55337⟩ (by decide +kernel)

theorem p110269820699 : Nat.Prime 110269820699 :=
  certified 110269820699 2 37 [2, 199, 277059851]
    ⟨p2, p199, p277059851⟩ (by decide +kernel)

theorem p110321629601 : Nat.Prime 110321629601 :=
  certified 110321629601 6 37 [2, 2, 2, 2, 2, 5, 5, 7, 13, 73, 20759]
    ⟨p2, p2, p2, p2, p2, p5, p5, p7, p13, p73, p20759⟩ (by decide +kernel)

theorem p110327220673 : Nat.Prime 110327220673 :=
  certified 110327220673 7 37 [2, 2, 2, 2, 2, 2, 3, 2213, 259657]
    ⟨p2, p2, p2, p2, p2, p2, p3, p2213, p259657⟩ (by decide +kernel)

theorem p110329601269 : Nat.Prime 110329601269 :=
  certified 110329601269 2 37 [2, 2, 3, 61, 2131, 70729]
    ⟨p2, p2, p3, p61, p2131, p70729⟩ (by decide +kernel)

theorem p110330929913 : Nat.Prime 110330929913 :=
  certified 110330929913 5 37 [2, 2, 2, 7, 19, 8741, 11863]
    ⟨p2, p2, p2, p7, p19, p8741, p11863⟩ (by decide +kernel)

theorem p110370792787 : Nat.Prime 110370792787 :=
  certified 110370792787 5 37 [2, 3, 19, 211, 4588459]
    ⟨p2, p3, p19, p211, p4588459⟩ (by decide +kernel)

theorem p110381431187 : Nat.Prime 110381431187 :=
  certified 110381431187 2 37 [2, 13, 4245439661]
    ⟨p2, p13, p4245439661⟩ (by decide +kernel)

theorem p110390726923 : Nat.Prime 110390726923 :=
  certified 110390726923 2 37 [2, 3, 7, 7, 7, 281, 190889]
    ⟨p2, p3, p7, p7, p7, p281, p190889⟩ (by decide +kernel)

theorem p110398701073 : Nat.Prime 110398701073 :=
  certified 110398701073 10 37 [2, 2, 2, 2, 3, 11, 1213, 172373]
    ⟨p2, p2, p2, p2, p3, p11, p1213, p172373⟩ (by decide +kernel)

theorem p110406293831 : Nat.Prime 110406293831 :=
  certified 110406293831 7 37 [2, 5, 7, 7, 19, 11858893]
    ⟨p2, p5, p7, p7, p19, p11858893⟩ (by decide +kernel)

theorem p110410554097 : Nat.Prime 110410554097 :=
  certified 110410554097 5 37 [2, 2, 2, 2, 3, 3, 19031, 40289]
    ⟨p2, p2, p2, p2, p3, p3, p19031, p40289⟩ (by decide +kernel)

theorem p110410773721 : Nat.Prime 110410773721 :=
  certified 110410773721 7 37 [2, 2, 2, 3, 5, 13, 71, 996847]
    ⟨p2, p2, p2, p3, p5, p13, p71, p996847⟩ (by decide +kernel)

theorem p110414650273 : Nat.Prime 110414650273 :=
  certified 110414650273 5 37 [2, 2, 2, 2, 2, 3, 31, 89, 416873]
    ⟨p2, p2, p2, p2, p2, p3, p31, p89, p416873⟩ (by decide +kernel)

theorem p110429271097 : Nat.Prime 110429271097 :=
  certified 110429271097 5 37 [2, 2, 2, 3, 41, 112224869]
    ⟨p2, p2, p2, p3, p41, p112224869⟩ (by decide +kernel)

theorem p110434588463 : Nat.Prime 110434588463 :=
  certified 110434588463 5 37 [2, 11, 5019754021]
    ⟨p2, p11, p5019754021⟩ (by decide +kernel)

theorem p110451094183 : Nat.Prime 110451094183 :=
  certified 110451094183 3 37 [2, 3, 3, 3, 11, 13, 31, 373, 1237]
    ⟨p2, p3, p3, p3, p11, p13, p31, p373, p1237⟩ (by decide +kernel)

theorem p110457505751 : Nat.Prime 110457505751 :=
  certified 110457505751 13 37 [2, 5, 5, 5, 23, 19210001]
    ⟨p2, p5, p5, p5, p23, p19210001⟩ (by decide +kernel)

theorem p110485106441 : Nat.Prime 110485106441 :=
  certified 110485106441 3 37 [2, 2, 2, 5, 23, 43, 773, 3613]
    ⟨p2, p2, p2, p5, p23, p43, p773, p3613⟩ (by decide +kernel)

theorem p110497072537 : Nat.Prime 110497072537 :=
  certified 110497072537 5 37 [2, 2, 2, 3, 3, 3, 103, 587, 8461]
    ⟨p2, p2, p2, p3, p3, p3, p103, p587, p8461⟩ (by decide +kernel)

theorem p110501059853 : Nat.Prime 110501059853 :=
  certified 110501059853 2 37 [2, 2, 349, 79155487]
    ⟨p2, p2, p349, p79155487⟩ (by decide +kernel)

theorem p110530316497 : Nat.Prime 110530316497 :=
  certified 110530316497 5 37 [2, 2, 2, 2, 3, 29, 1433, 55411]
    ⟨p2, p2, p2, p2, p3, p29, p1433, p55411⟩ (by decide +kernel)

theorem p110534305103 : Nat.Prime 110534305103 :=
  certified 110534305103 5 37 [2, 13, 347, 12251641]
    ⟨p2, p13, p347, p12251641⟩ (by decide +kernel)

theorem p110536965401 : Nat.Prime 110536965401 :=
  certified 110536965401 3 37 [2, 2, 2, 5, 5, 61, 101, 109, 823]
    ⟨p2, p2, p2, p5, p5, p61, p101, p109, p823⟩ (by decide +kernel)

theorem p110544918713 : Nat.Prime 110544918713 :=
  certified 110544918713 3 37 [2, 2, 2, 7499, 1842661]
    ⟨p2, p2, p2, p7499, p1842661⟩ (by decide +kernel)

theorem p110606784493 : Nat.Prime 110606784493 :=
  certified 110606784493 2 37 [2, 2, 3, 16001, 576041]
    ⟨p2, p2, p3, p16001, p576041⟩ (by decide +kernel)

theorem p110634068687 : Nat.Prime 110634068687 :=
  certified 110634068687 5 37 [2, 5651, 9788893]
    ⟨p2, p5651, p9788893⟩ (by decide +kernel)

theorem p110650034857 : Nat.Prime 110650034857 :=
  certified 110650034857 11 37 [2, 2, 2, 3, 137, 607, 55441]
    ⟨p2, p2, p2, p3, p137, p607, p55441⟩ (by decide +kernel)

theorem p110680639873 : Nat.Prime 110680639873 :=
  certified 110680639873 5 37 [2, 2, 2, 2, 2, 2, 2, 3, 11, 11, 2382073]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p11, p11, p2382073⟩ (by decide +kernel)

theorem p110693207143 : Nat.Prime 110693207143 :=
  certified 110693207143 3 37 [2, 3, 3, 7, 17, 17, 997, 3049]
    ⟨p2, p3, p3, p7, p17, p17, p997, p3049⟩ (by decide +kernel)

theorem p110716643099 : Nat.Prime 110716643099 :=
  certified 110716643099 2 37 [2, 19, 53, 5437, 10111]
    ⟨p2, p19, p53, p5437, p10111⟩ (by decide +kernel)

theorem p110718469993 : Nat.Prime 110718469993 :=
  certified 110718469993 10 37 [2, 2, 2, 3, 13, 17, 107, 195089]
    ⟨p2, p2, p2, p3, p13, p17, p107, p195089⟩ (by decide +kernel)

theorem p110757836797 : Nat.Prime 110757836797 :=
  certified 110757836797 2 37 [2, 2, 3, 4133, 2233201]
    ⟨p2, p2, p3, p4133, p2233201⟩ (by decide +kernel)

theorem p110804434109 : Nat.Prime 110804434109 :=
  certified 110804434109 2 37 [2, 2, 67, 413449381]
    ⟨p2, p2, p67, p413449381⟩ (by decide +kernel)

theorem p110813754743 : Nat.Prime 110813754743 :=
  certified 110813754743 5 37 [2, 829, 2939, 22741]
    ⟨p2, p829, p2939, p22741⟩ (by decide +kernel)

theorem p110824407347 : Nat.Prime 110824407347 :=
  certified 110824407347 2 37 [2, 55412203673]
    ⟨p2, p55412203673⟩ (by decide +kernel)

theorem p110844382487 : Nat.Prime 110844382487 :=
  certified 110844382487 5 37 [2, 184321, 300683]
    ⟨p2, p184321, p300683⟩ (by decide +kernel)

theorem p110849945183 : Nat.Prime 110849945183 :=
  certified 110849945183 5 37 [2, 23, 2409781417]
    ⟨p2, p23, p2409781417⟩ (by decide +kernel)

theorem p110880342091 : Nat.Prime 110880342091 :=
  certified 110880342091 3 37 [2, 3, 3, 5, 7, 3583, 49121]
    ⟨p2, p3, p3, p5, p7, p3583, p49121⟩ (by decide +kernel)

theorem p110895538373 : Nat.Prime 110895538373 :=
  certified 110895538373 3 37 [2, 2, 73, 5507, 68963]
    ⟨p2, p2, p73, p5507, p68963⟩ (by decide +kernel)

theorem p110908306921 : Nat.Prime 110908306921 :=
  certified 110908306921 19 37 [2, 2, 2, 3, 5, 31, 179, 193, 863]
    ⟨p2, p2, p2, p3, p5, p31, p179, p193, p863⟩ (by decide +kernel)

theorem p110925549719 : Nat.Prime 110925549719 :=
  certified 110925549719 17 37 [2, 1997, 4021, 6907]
    ⟨p2, p1997, p4021, p6907⟩ (by decide +kernel)

theorem p110928447499 : Nat.Prime 110928447499 :=
  certified 110928447499 2 37 [2, 3, 11, 17, 19, 19, 47, 5827]
    ⟨p2, p3, p11, p17, p19, p19, p47, p5827⟩ (by decide +kernel)

theorem p110960273387 : Nat.Prime 110960273387 :=
  certified 110960273387 2 37 [2, 113, 490974661]
    ⟨p2, p113, p490974661⟩ (by decide +kernel)

theorem p110997699119 : Nat.Prime 110997699119 :=
  certified 110997699119 13 37 [2, 37, 107, 3083, 4547]
    ⟨p2, p37, p107, p3083, p4547⟩ (by decide +kernel)

theorem p111039695003 : Nat.Prime 111039695003 :=
  certified 111039695003 2 37 [2, 1901, 29205601]
    ⟨p2, p1901, p29205601⟩ (by decide +kernel)

theorem p111044232281 : Nat.Prime 111044232281 :=
  certified 111044232281 6 37 [2, 2, 2, 5, 47, 227, 367, 709]
    ⟨p2, p2, p2, p5, p47, p227, p367, p709⟩ (by decide +kernel)

theorem p111069559421 : Nat.Prime 111069559421 :=
  certified 111069559421 2 37 [2, 2, 5, 127, 163, 268271]
    ⟨p2, p2, p5, p127, p163, p268271⟩ (by decide +kernel)

theorem p111113555543 : Nat.Prime 111113555543 :=
  certified 111113555543 5 37 [2, 11, 23, 1621, 135467]
    ⟨p2, p11, p23, p1621, p135467⟩ (by decide +kernel)

theorem p111116222279 : Nat.Prime 111116222279 :=
  certified 111116222279 17 37 [2, 83, 683, 983, 997]
    ⟨p2, p83, p683, p983, p997⟩ (by decide +kernel)

theorem p111121555799 : Nat.Prime 111121555799 :=
  certified 111121555799 7 37 [2, 11, 5050979809]
    ⟨p2, p11, p5050979809⟩ (by decide +kernel)

theorem p111133553653 : Nat.Prime 111133553653 :=
  certified 111133553653 2 37 [2, 2, 3, 3, 11, 67, 1733, 2417]
    ⟨p2, p2, p3, p3, p11, p67, p1733, p2417⟩ (by decide +kernel)

theorem p111188235217 : Nat.Prime 111188235217 :=
  certified 111188235217 5 37 [2, 2, 2, 2, 3, 41, 43, 101, 13009]
    ⟨p2, p2, p2, p2, p3, p41, p43, p101, p13009⟩ (by decide +kernel)

theorem p111189569399 : Nat.Prime 111189569399 :=
  certified 111189569399 17 37 [2, 36373, 1528463]
    ⟨p2, p36373, p1528463⟩ (by decide +kernel)

theorem p111193570837 : Nat.Prime 111193570837 :=
  certified 111193570837 5 37 [2, 2, 3, 3, 3088710301]
    ⟨p2, p2, p3, p3, p3088710301⟩ (by decide +kernel)

theorem p111208242989 : Nat.Prime 111208242989 :=
  certified 111208242989 2 37 [2, 2, 104917, 264991]
    ⟨p2, p2, p104917, p264991⟩ (by decide +kernel)

theorem p111215448847 : Nat.Prime 111215448847 :=
  certified 111215448847 5 37 [2, 3, 3, 3, 227, 383, 23689]
    ⟨p2, p3, p3, p3, p227, p383, p23689⟩ (by decide +kernel)

theorem p111216247019 : Nat.Prime 111216247019 :=
  certified 111216247019 2 37 [2, 37, 383, 3924079]
    ⟨p2, p37, p383, p3924079⟩ (by decide +kernel)

theorem p111217581047 : Nat.Prime 111217581047 :=
  certified 111217581047 5 37 [2, 11, 13, 23, 23, 735109]
    ⟨p2, p11, p13, p23, p23, p735109⟩ (by decide +kernel)

theorem p111248264509 : Nat.Prime 111248264509 :=
  certified 111248264509 2 37 [2, 2, 3, 29, 113, 751, 3767]
    ⟨p2, p2, p3, p29, p113, p751, p3767⟩ (by decide +kernel)

theorem p111249197363 : Nat.Prime 111249197363 :=
  certified 111249197363 2 37 [2, 3253, 17099477]
    ⟨p2, p3253, p17099477⟩ (by decide +kernel)

theorem p111264274943 : Nat.Prime 111264274943 :=
  certified 111264274943 5 37 [2, 37, 433, 3472451]
    ⟨p2, p37, p433, p3472451⟩ (by decide +kernel)

theorem p111276283483 : Nat.Prime 111276283483 :=
  certified 111276283483 2 37 [2, 3, 3, 7, 13, 1087, 62497]
    ⟨p2, p3, p3, p7, p13, p1087, p62497⟩ (by decide +kernel)

theorem p111304306121 : Nat.Prime 111304306121 :=
  certified 111304306121 11 37 [2, 2, 2, 5, 7, 107, 1559, 2383]
    ⟨p2, p2, p2, p5, p7, p107, p1559, p2383⟩ (by decide +kernel)

theorem p111305274389 : Nat.Prime 111305274389 :=
  certified 111305274389 3 37 [2, 2, 7, 7, 11, 23, 571, 3931]
    ⟨p2, p2, p7, p7, p11, p23, p571, p3931⟩ (by decide +kernel)

theorem p111309644141 : Nat.Prime 111309644141 :=
  certified 111309644141 3 37 [2, 2, 5, 131, 42484597]
    ⟨p2, p2, p5, p131, p42484597⟩ (by decide +kernel)

theorem p111319795703 : Nat.Prime 111319795703 :=
  certified 111319795703 5 37 [2, 79, 3701, 190369]
    ⟨p2, p79, p3701, p190369⟩ (by decide +kernel)

theorem p111337669943 : Nat.Prime 111337669943 :=
  certified 111337669943 5 37 [2, 29, 3137, 611927]
    ⟨p2, p29, p3137, p611927⟩ (by decide +kernel)

theorem p111344678171 : Nat.Prime 111344678171 :=
  certified 111344678171 6 37 [2, 5, 11, 6067, 166841]
    ⟨p2, p5, p11, p6067, p166841⟩ (by decide +kernel)

theorem p111356357381 : Nat.Prime 111356357381 :=
  certified 111356357381 2 37 [2, 2, 5, 83, 67082143]
    ⟨p2, p2, p5, p83, p67082143⟩ (by decide +kernel)

theorem p111369705787 : Nat.Prime 111369705787 :=
  certified 111369705787 2 37 [2, 3, 3, 3, 2069, 996811]
    ⟨p2, p3, p3, p3, p2069, p996811⟩ (by decide +kernel)

theorem p111380384641 : Nat.Prime 111380384641 :=
  certified 111380384641 17 37 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 149, 55619]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p7, p149, p55619⟩ (by decide +kernel)

theorem p111408420839 : Nat.Prime 111408420839 :=
  certified 111408420839 7 37 [2, 11, 13, 421, 925273]
    ⟨p2, p11, p13, p421, p925273⟩ (by decide +kernel)

theorem p111413761201 : Nat.Prime 111413761201 :=
  certified 111413761201 11 37 [2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 883, 1669]
    ⟨p2, p2, p2, p2, p3, p3, p3, p5, p5, p7, p883, p1669⟩ (by decide +kernel)

theorem p111417766847 : Nat.Prime 111417766847 :=
  certified 111417766847 5 37 [2, 125821, 442763]
    ⟨p2, p125821, p442763⟩ (by decide +kernel)

theorem p111469844639 : Nat.Prime 111469844639 :=
  certified 111469844639 17 37 [2, 1283, 1753, 24781]
    ⟨p2, p1283, p1753, p24781⟩ (by decide +kernel)

theorem p111482865979 : Nat.Prime 111482865979 :=
  certified 111482865979 3 37 [2, 3, 11, 19, 5059, 17573]
    ⟨p2, p3, p11, p19, p5059, p17573⟩ (by decide +kernel)

theorem p111496555897 : Nat.Prime 111496555897 :=
  certified 111496555897 5 37 [2, 2, 2, 3, 11, 19, 29, 101, 7589]
    ⟨p2, p2, p2, p3, p11, p19, p29, p101, p7589⟩ (by decide +kernel)

theorem p111504569927 : Nat.Prime 111504569927 :=
  certified 111504569927 5 37 [2, 47, 73, 947, 17159]
    ⟨p2, p47, p73, p947, p17159⟩ (by decide +kernel)

theorem p111509558969 : Nat.Prime 111509558969 :=
  certified 111509558969 3 37 [2, 2, 2, 37, 643, 585881]
    ⟨p2, p2, p2, p37, p643, p585881⟩ (by decide +kernel)

theorem p111520893251 : Nat.Prime 111520893251 :=
  certified 111520893251 2 37 [2, 5, 5, 5, 13, 179, 191699]
    ⟨p2, p5, p5, p5, p13, p179, p191699⟩ (by decide +kernel)

theorem p111528613619 : Nat.Prime 111528613619 :=
  certified 111528613619 2 37 [2, 1289, 43261681]
    ⟨p2, p1289, p43261681⟩ (by decide +kernel)

theorem p111537963913 : Nat.Prime 111537963913 :=
  certified 111537963913 5 37 [2, 2, 2, 3, 1723, 2697281]
    ⟨p2, p2, p2, p3, p1723, p2697281⟩ (by decide +kernel)

theorem p111567297503 : Nat.Prime 111567297503 :=
  certified 111567297503 5 37 [2, 17, 43, 76311421]
    ⟨p2, p17, p43, p76311421⟩ (by decide +kernel)

theorem p111572342969 : Nat.Prime 111572342969 :=
  certified 111572342969 3 37 [2, 2, 2, 83, 137, 1226501]
    ⟨p2, p2, p2, p83, p137, p1226501⟩ (by decide +kernel)

theorem p111594079027 : Nat.Prime 111594079027 :=
  certified 111594079027 2 37 [2, 3, 3, 3, 107, 19313617]
    ⟨p2, p3, p3, p3, p107, p19313617⟩ (by decide +kernel)

theorem p111613119811 : Nat.Prime 111613119811 :=
  certified 111613119811 7 37 [2, 3, 5, 47, 1733, 45677]
    ⟨p2, p3, p5, p47, p1733, p45677⟩ (by decide +kernel)

theorem p111622141739 : Nat.Prime 111622141739 :=
  certified 111622141739 2 37 [2, 53, 193, 233, 23417]
    ⟨p2, p53, p193, p233, p23417⟩ (by decide +kernel)

theorem p111640852121 : Nat.Prime 111640852121 :=
  certified 111640852121 6 37 [2, 2, 2, 5, 7, 11933, 33413]
    ⟨p2, p2, p2, p5, p7, p11933, p33413⟩ (by decide +kernel)

theorem p111644861677 : Nat.Prime 111644861677 :=
  certified 111644861677 2 37 [2, 2, 3, 43, 216366011]
    ⟨p2, p2, p3, p43, p216366011⟩ (by decide +kernel)

theorem p111674267267 : Nat.Prime 111674267267 :=
  certified 111674267267 2 37 [2, 19, 3761, 781387]
    ⟨p2, p19, p3761, p781387⟩ (by decide +kernel)

theorem p111710361193 : Nat.Prime 111710361193 :=
  certified 111710361193 5 37 [2, 2, 2, 3, 53, 1051, 83561]
    ⟨p2, p2, p2, p3, p53, p1051, p83561⟩ (by decide +kernel)

theorem p111721056787 : Nat.Prime 111721056787 :=
  certified 111721056787 7 37 [2, 3, 3, 3, 3, 29, 563, 42239]
    ⟨p2, p3, p3, p3, p3, p29, p563, p42239⟩ (by decide +kernel)

theorem p111798615767 : Nat.Prime 111798615767 :=
  certified 111798615767 5 37 [2, 109, 512837687]
    ⟨p2, p109, p512837687⟩ (by decide +kernel)

theorem p111818678281 : Nat.Prime 111818678281 :=
  certified 111818678281 11 37 [2, 2, 2, 3, 5, 37, 4519, 5573]
    ⟨p2, p2, p2, p3, p5, p37, p4519, p5573⟩ (by decide +kernel)

theorem p111838742927 : Nat.Prime 111838742927 :=
  certified 111838742927 5 37 [2, 59, 947785957]
    ⟨p2, p59, p947785957⟩ (by decide +kernel)

theorem p111842756021 : Nat.Prime 111842756021 :=
  certified 111842756021 2 37 [2, 2, 5, 89, 101, 622109]
    ⟨p2, p2, p5, p89, p101, p622109⟩ (by decide +kernel)

theorem p111854795641 : Nat.Prime 111854795641 :=
  certified 111854795641 11 37 [2, 2, 2, 3, 5, 7, 139, 401, 2389]
    ⟨p2, p2, p2, p3, p5, p7, p139, p401, p2389⟩ (by decide +kernel)

theorem p111866544221 : Nat.Prime 111866544221 :=
  certified 111866544221 2 37 [2, 2, 5, 43, 130077377]
    ⟨p2, p2, p5, p43, p130077377⟩ (by decide +kernel)

theorem p111894932953 : Nat.Prime 111894932953 :=
  certified 111894932953 5 37 [2, 2, 2, 3, 3, 3, 11, 11, 1237, 3461]
    ⟨p2, p2, p2, p3, p3, p3, p11, p11, p1237, p3461⟩ (by decide +kernel)

theorem p111897609059 : Nat.Prime 111897609059 :=
  certified 111897609059 2 37 [2, 389, 2203, 65287]
    ⟨p2, p389, p2203, p65287⟩ (by decide +kernel)

theorem p111921695189 : Nat.Prime 111921695189 :=
  certified 111921695189 2 37 [2, 2, 27980423797]
    ⟨p2, p2, p27980423797⟩ (by decide +kernel)

theorem p111923033393 : Nat.Prime 111923033393 :=
  certified 111923033393 3 37 [2, 2, 2, 2, 19, 31, 47, 71, 3559]
    ⟨p2, p2, p2, p2, p19, p31, p47, p71, p3559⟩ (by decide +kernel)

theorem p111969874633 : Nat.Prime 111969874633 :=
  certified 111969874633 10 37 [2, 2, 2, 3, 7, 11, 41, 53, 27883]
    ⟨p2, p2, p2, p3, p7, p11, p41, p53, p27883⟩ (by decide +kernel)

theorem p111985937353 : Nat.Prime 111985937353 :=
  certified 111985937353 7 37 [2, 2, 2, 3, 3, 31, 31, 1618481]
    ⟨p2, p2, p2, p3, p3, p31, p31, p1618481⟩ (by decide +kernel)

theorem p111991291757 : Nat.Prime 111991291757 :=
  certified 111991291757 2 37 [2, 2, 27997822939]
    ⟨p2, p2, p27997822939⟩ (by decide +kernel)

theorem p111994303669 : Nat.Prime 111994303669 :=
  certified 111994303669 2 37 [2, 2, 3, 13, 8581, 83663]
    ⟨p2, p2, p3, p13, p8581, p83663⟩ (by decide +kernel)

theorem p112031917453 : Nat.Prime 112031917453 :=
  certified 112031917453 14 37 [2, 2, 3, 3, 3, 3, 7, 13, 19, 227, 881]
    ⟨p2, p2, p3, p3, p3, p3, p7, p13, p19, p227, p881⟩ (by decide +kernel)

theorem p112042164467 : Nat.Prime 112042164467 :=
  certified 112042164467 2 37 [2, 137, 2797, 146197]
    ⟨p2, p137, p2797, p146197⟩ (by decide +kernel)

theorem p112058231821 : Nat.Prime 112058231821 :=
  certified 112058231821 2 37 [2, 2, 3, 5, 37, 50476681]
    ⟨p2, p2, p3, p5, p37, p50476681⟩ (by decide +kernel)

theorem p112063588079 : Nat.Prime 112063588079 :=
  certified 112063588079 7 37 [2, 13, 17509, 246167]
    ⟨p2, p13, p17509, p246167⟩ (by decide +kernel)

theorem p112075639057 : Nat.Prime 112075639057 :=
  certified 112075639057 5 37 [2, 2, 2, 2, 3, 3, 23, 907, 37309]
    ⟨p2, p2, p2, p2, p3, p3, p23, p907, p37309⟩ (by decide +kernel)

theorem p112082335349 : Nat.Prime 112082335349 :=
  certified 112082335349 2 37 [2, 2, 1873, 14960269]
    ⟨p2, p2, p1873, p14960269⟩ (by decide +kernel)

theorem p112086352823 : Nat.Prime 112086352823 :=
  certified 112086352823 5 37 [2, 347, 5147, 31379]
    ⟨p2, p347, p5147, p31379⟩ (by decide +kernel)

theorem p112131889319 : Nat.Prime 112131889319 :=
  certified 112131889319 7 37 [2, 1523, 36812833]
    ⟨p2, p1523, p36812833⟩ (by decide +kernel)

theorem p112142605117 : Nat.Prime 112142605117 :=
  certified 112142605117 2 37 [2, 2, 3, 2731, 3421903]
    ⟨p2, p2, p3, p2731, p3421903⟩ (by decide +kernel)

theorem p112177224293 : Nat.Prime 112177224293 :=
  certified 112177224293 3 37 [2, 2, 7, 7, 29, 1667, 11839]
    ⟨p2, p2, p7, p7, p29, p1667, p11839⟩ (by decide +kernel)

theorem p112194628373 : Nat.Prime 112194628373 :=
  certified 112194628373 2 37 [2, 2, 43, 3373, 193387]
    ⟨p2, p2, p43, p3373, p193387⟩ (by decide +kernel)

theorem p112201203599 : Nat.Prime 112201203599 :=
  certified 112201203599 7 37 [2, 11, 263, 1103, 17581]
    ⟨p2, p11, p263, p1103, p17581⟩ (by decide +kernel)

theorem p112206910727 : Nat.Prime 112206910727 :=
  certified 112206910727 5 37 [2, 71807, 781309]
    ⟨p2, p71807, p781309⟩ (by decide +kernel)

theorem p112215285199 : Nat.Prime 112215285199 :=
  certified 112215285199 3 37 [2, 3, 3, 3, 19, 653, 167491]
    ⟨p2, p3, p3, p3, p19, p653, p167491⟩ (by decide +kernel)

theorem p112216290143 : Nat.Prime 112216290143 :=
  certified 112216290143 5 37 [2, 11, 73, 69873157]
    ⟨p2, p11, p73, p69873157⟩ (by decide +kernel)

theorem p112231030073 : Nat.Prime 112231030073 :=
  certified 112231030073 3 37 [2, 2, 2, 7, 61, 1373, 23929]
    ⟨p2, p2, p2, p7, p61, p1373, p23929⟩ (by decide +kernel)

theorem p112259172577 : Nat.Prime 112259172577 :=
  certified 112259172577 5 37 [2, 2, 2, 2, 2, 3, 19, 43, 487, 2939]
    ⟨p2, p2, p2, p2, p2, p3, p19, p43, p487, p2939⟩ (by decide +kernel)

theorem p112338166789 : Nat.Prime 112338166789 :=
  certified 112338166789 2 37 [2, 2, 3, 3, 3, 3, 2389, 145133]
    ⟨p2, p2, p3, p3, p3, p3, p2389, p145133⟩ (by decide +kernel)

theorem p112339599221 : Nat.Prime 112339599221 :=
  certified 112339599221 2 37 [2, 2, 5, 7351, 764111]
    ⟨p2, p2, p5, p7351, p764111⟩ (by decide +kernel)

theorem p112358382893 : Nat.Prime 112358382893 :=
  certified 112358382893 2 37 [2, 2, 7, 383, 10477283]
    ⟨p2, p2, p7, p383, p10477283⟩ (by decide +kernel)

theorem p112373118829 : Nat.Prime 112373118829 :=
  certified 112373118829 2 37 [2, 2, 3, 3, 3, 29, 35879029]
    ⟨p2, p2, p3, p3, p3, p29, p35879029⟩ (by decide +kernel)

theorem p112391891617 : Nat.Prime 112391891617 :=
  certified 112391891617 5 37 [2, 2, 2, 2, 2, 3, 25667, 45613]
    ⟨p2, p2, p2, p2, p2, p3, p25667, p45613⟩ (by decide +kernel)

theorem p112407984289 : Nat.Prime 112407984289 :=
  certified 112407984289 7 37 [2, 2, 2, 2, 2, 3, 3, 643, 607007]
    ⟨p2, p2, p2, p2, p2, p3, p3, p643, p607007⟩ (by decide +kernel)

theorem p112409585399 : Nat.Prime 112409585399 :=
  certified 112409585399 13 37 [2, 11, 11, 31, 14983949]
    ⟨p2, p11, p11, p31, p14983949⟩ (by decide +kernel)

theorem p112413348937 : Nat.Prime 112413348937 :=
  certified 112413348937 5 37 [2, 2, 2, 3, 3, 3, 7, 79, 887, 1061]
    ⟨p2, p2, p2, p3, p3, p3, p7, p79, p887, p1061⟩ (by decide +kernel)

theorem p112425419389 : Nat.Prime 112425419389 :=
  certified 112425419389 2 37 [2, 2, 3, 17, 17, 32417941]
    ⟨p2, p2, p3, p17, p17, p32417941⟩ (by decide +kernel)

theorem p112463311379 : Nat.Prime 112463311379 :=
  certified 112463311379 2 37 [2, 11, 43, 709, 167677]
    ⟨p2, p11, p43, p709, p167677⟩ (by decide +kernel)

theorem p112480415149 : Nat.Prime 112480415149 :=
  certified 112480415149 6 37 [2, 2, 3, 9373367929]
    ⟨p2, p2, p3, p9373367929⟩ (by decide +kernel)

theorem p112481756687 : Nat.Prime 112481756687 :=
  certified 112481756687 11 37 [2, 13, 37, 73, 1601711]
    ⟨p2, p13, p37, p73, p1601711⟩ (by decide +kernel)

theorem p112517298731 : Nat.Prime 112517298731 :=
  certified 112517298731 2 37 [2, 5, 173, 2371, 27431]
    ⟨p2, p5, p173, p2371, p27431⟩ (by decide +kernel)

theorem p112526031581 : Nat.Prime 112526031581 :=
  certified 112526031581 2 37 [2, 2, 5, 9199, 611621]
    ⟨p2, p2, p5, p9199, p611621⟩ (by decide +kernel)

theorem p112528711199 : Nat.Prime 112528711199 :=
  certified 112528711199 7 37 [2, 137, 347, 1183541]
    ⟨p2, p137, p347, p1183541⟩ (by decide +kernel)

theorem p112532740673 : Nat.Prime 112532740673 :=
  certified 112532740673 3 37 [2, 2, 2, 2, 2, 2, 11, 41, 953, 4091]
    ⟨p2, p2, p2, p2, p2, p2, p11, p41, p953, p4091⟩ (by decide +kernel)

theorem p112544817503 : Nat.Prime 112544817503 :=
  certified 112544817503 5 37 [2, 13, 239, 839, 21587]
    ⟨p2, p13, p239, p839, p21587⟩ (by decide +kernel)

theorem p112565953567 : Nat.Prime 112565953567 :=
  certified 112565953567 3 37 [2, 3, 3, 11, 227, 739, 3389]
    ⟨p2, p3, p3, p11, p227, p739, p3389⟩ (by decide +kernel)

theorem p112638434959 : Nat.Prime 112638434959 :=
  certified 112638434959 6 37 [2, 3, 3, 7, 19, 4549, 10343]
    ⟨p2, p3, p3, p7, p19, p4549, p10343⟩ (by decide +kernel)

theorem p112654880879 : Nat.Prime 112654880879 :=
  certified 112654880879 7 37 [2, 107, 193, 839, 3251]
    ⟨p2, p107, p193, p839, p3251⟩ (by decide +kernel)

theorem p112657381103 : Nat.Prime 112657381103 :=
  certified 112657381103 5 37 [2, 7, 3583, 2245871]
    ⟨p2, p7, p3583, p2245871⟩ (by decide +kernel)

theorem p112669649549 : Nat.Prime 112669649549 :=
  certified 112669649549 2 37 [2, 2, 17, 4951, 334661]
    ⟨p2, p2, p17, p4951, p334661⟩ (by decide +kernel)

theorem p112705748653 : Nat.Prime 112705748653 :=
  certified 112705748653 2 37 [2, 2, 3, 7, 19, 1093, 64609]
    ⟨p2, p2, p3, p7, p19, p1093, p64609⟩ (by decide +kernel)

theorem p112713961417 : Nat.Prime 112713961417 :=
  certified 112713961417 5 37 [2, 2, 2, 3, 7, 101, 277, 23981]
    ⟨p2, p2, p2, p3, p7, p101, p277, p23981⟩ (by decide +kernel)

theorem p112718325913 : Nat.Prime 112718325913 :=
  certified 112718325913 5 37 [2, 2, 2, 3, 139, 293, 115319]
    ⟨p2, p2, p2, p3, p139, p293, p115319⟩ (by decide +kernel)

theorem p112723362029 : Nat.Prime 112723362029 :=
  certified 112723362029 2 37 [2, 2, 86857, 324451]
    ⟨p2, p2, p86857, p324451⟩ (by decide +kernel)

theorem p112729466891 : Nat.Prime 112729466891 :=
  certified 112729466891 2 37 [2, 5, 43319, 260231]
    ⟨p2, p5, p43319, p260231⟩ (by decide +kernel)

theorem p112741803203 : Nat.Prime 112741803203 :=
  certified 112741803203 2 37 [2, 7, 53, 61, 227, 10973]
    ⟨p2, p7, p53, p61, p227, p10973⟩ (by decide +kernel)

theorem p112742164429 : Nat.Prime 112742164429 :=
  certified 112742164429 2 37 [2, 2, 3, 23, 408486103]
    ⟨p2, p2, p3, p23, p408486103⟩ (by decide +kernel)

theorem p112775443811 : Nat.Prime 112775443811 :=
  certified 112775443811 2 37 [2, 5, 19597, 575473]
    ⟨p2, p5, p19597, p575473⟩ (by decide +kernel)

theorem p112799924437 : Nat.Prime 112799924437 :=
  certified 112799924437 2 37 [2, 2, 3, 9399993703]
    ⟨p2, p2, p3, p9399993703⟩ (by decide +kernel)

theorem p112804425143 : Nat.Prime 112804425143 :=
  certified 112804425143 5 37 [2, 131, 430551241]
    ⟨p2, p131, p430551241⟩ (by decide +kernel)

theorem p112814702639 : Nat.Prime 112814702639 :=
  certified 112814702639 7 37 [2, 11, 12671, 404699]
    ⟨p2, p11, p12671, p404699⟩ (by decide +kernel)

theorem p112826794513 : Nat.Prime 112826794513 :=
  certified 112826794513 5 37 [2, 2, 2, 2, 3, 47, 293, 170689]
    ⟨p2, p2, p2, p2, p3, p47, p293, p170689⟩ (by decide +kernel)

theorem p112840226879 : Nat.Prime 112840226879 :=
  certified 112840226879 7 37 [2, 223, 253004993]
    ⟨p2, p223, p253004993⟩ (by decide +kernel)

theorem p112842631463 : Nat.Prime 112842631463 :=
  certified 112842631463 5 37 [2, 11, 53, 499, 193943]
    ⟨p2, p11, p53, p499, p193943⟩ (by decide +kernel)

theorem p112864418201 : Nat.Prime 112864418201 :=
  certified 112864418201 3 37 [2, 2, 2, 5, 5, 47, 1787, 6719]
    ⟨p2, p2, p2, p5, p5, p47, p1787, p6719⟩ (by decide +kernel)

theorem p112890259751 : Nat.Prime 112890259751 :=
  certified 112890259751 11 37 [2, 5, 5, 5, 67, 149, 45233]
    ⟨p2, p5, p5, p5, p67, p149, p45233⟩ (by decide +kernel)

theorem p112895327977 : Nat.Prime 112895327977 :=
  certified 112895327977 5 37 [2, 2, 2, 3, 29, 167, 503, 1931]
    ⟨p2, p2, p2, p3, p29, p167, p503, p1931⟩ (by decide +kernel)

theorem p112916832907 : Nat.Prime 112916832907 :=
  certified 112916832907 3 37 [2, 3, 18819472151]
    ⟨p2, p3, p18819472151⟩ (by decide +kernel)

theorem p112963882021 : Nat.Prime 112963882021 :=
  certified 112963882021 6 37 [2, 2, 3, 5, 11, 1319, 129763]
    ⟨p2, p2, p3, p5, p11, p1319, p129763⟩ (by decide +kernel)

theorem p112969259713 : Nat.Prime 112969259713 :=
  certified 112969259713 10 37 [2, 2, 2, 2, 2, 2, 3, 3, 3, 23, 389, 7307]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p23, p389, p7307⟩ (by decide +kernel)

theorem p112977326633 : Nat.Prime 112977326633 :=
  certified 112977326633 3 37 [2, 2, 2, 17, 41, 4099, 4943]
    ⟨p2, p2, p2, p17, p41, p4099, p4943⟩ (by decide +kernel)

theorem p112992116441 : Nat.Prime 112992116441 :=
  certified 112992116441 3 37 [2, 2, 2, 5, 7, 7, 7, 7, 7, 131, 1283]
    ⟨p2, p2, p2, p5, p7, p7, p7, p7, p7, p131, p1283⟩ (by decide +kernel)

theorem p113005562557 : Nat.Prime 113005562557 :=
  certified 113005562557 2 37 [2, 2, 3, 101, 93238913]
    ⟨p2, p2, p3, p101, p93238913⟩ (by decide +kernel)

theorem p113017664581 : Nat.Prime 113017664581 :=
  certified 113017664581 10 37 [2, 2, 3, 5, 251, 479, 15667]
    ⟨p2, p2, p3, p5, p251, p479, p15667⟩ (by decide +kernel)

theorem p113029767593 : Nat.Prime 113029767593 :=
  certified 113029767593 3 37 [2, 2, 2, 7, 97, 1733, 12007]
    ⟨p2, p2, p2, p7, p97, p1733, p12007⟩ (by decide +kernel)

theorem p113063059199 : Nat.Prime 113063059199 :=
  certified 113063059199 17 37 [2, 31, 113, 859, 18787]
    ⟨p2, p31, p113, p859, p18787⟩ (by decide +kernel)

theorem p113066553623 : Nat.Prime 113066553623 :=
  certified 113066553623 5 37 [2, 11, 23, 83, 1151, 2339]
    ⟨p2, p11, p23, p83, p1151, p2339⟩ (by decide +kernel)

theorem p113122909871 : Nat.Prime 113122909871 :=
  certified 113122909871 22 37 [2, 5, 227, 647, 77023]
    ⟨p2, p5, p227, p647, p77023⟩ (by decide +kernel)

theorem p113124414023 : Nat.Prime 113124414023 :=
  certified 113124414023 5 37 [2, 47, 26399, 45587]
    ⟨p2, p47, p26399, p45587⟩ (by decide +kernel)

theorem p113133340601 : Nat.Prime 113133340601 :=
  certified 113133340601 3 37 [2, 2, 2, 5, 5, 7, 31, 31, 84089]
    ⟨p2, p2, p2, p5, p5, p7, p31, p31, p84089⟩ (by decide +kernel)

theorem p113138722297 : Nat.Prime 113138722297 :=
  certified 113138722297 7 37 [2, 2, 2, 3, 3, 3, 6229, 84089]
    ⟨p2, p2, p2, p3, p3, p3, p6229, p84089⟩ (by decide +kernel)

theorem p113166977881 : Nat.Prime 113166977881 :=
  certified 113166977881 7 37 [2, 2, 2, 3, 5, 11, 11, 47, 139, 1193]
    ⟨p2, p2, p2, p3, p5, p11, p11, p47, p139, p1193⟩ (by decide +kernel)

theorem p113207350349 : Nat.Prime 113207350349 :=
  certified 113207350349 2 37 [2, 2, 28301837587]
    ⟨p2, p2, p28301837587⟩ (by decide +kernel)

theorem p113231576993 : Nat.Prime 113231576993 :=
  certified 113231576993 3 37 [2, 2, 2, 2, 2, 311, 541, 21031]
    ⟨p2, p2, p2, p2, p2, p311, p541, p21031⟩ (by decide +kernel)

theorem p113234268947 : Nat.Prime 113234268947 :=
  certified 113234268947 2 37 [2, 809, 2411, 29027]
    ⟨p2, p809, p2411, p29027⟩ (by decide +kernel)

theorem p113246383363 : Nat.Prime 113246383363 :=
  certified 113246383363 2 37 [2, 3, 7, 127, 2389, 8887]
    ⟨p2, p3, p7, p127, p2389, p8887⟩ (by decide +kernel)

theorem p113253450487 : Nat.Prime 113253450487 :=
  certified 113253450487 3 37 [2, 3, 11, 5099, 336529]
    ⟨p2, p3, p11, p5099, p336529⟩ (by decide +kernel)

theorem p113264659213 : Nat.Prime 113264659213 :=
  certified 113264659213 2 37 [2, 2, 3, 61, 239, 271, 2389]
    ⟨p2, p2, p3, p61, p239, p271, p2389⟩ (by decide +kernel)

theorem p113290808557 : Nat.Prime 113290808557 :=
  certified 113290808557 2 37 [2, 2, 3, 9440900713]
    ⟨p2, p2, p3, p9440900713⟩ (by decide +kernel)

theorem p113308311749 : Nat.Prime 113308311749 :=
  certified 113308311749 2 37 [2, 2, 37, 383, 1998947]
    ⟨p2, p2, p37, p383, p1998947⟩ (by decide +kernel)

theorem p113318533481 : Nat.Prime 113318533481 :=
  certified 113318533481 3 37 [2, 2, 2, 5, 23, 883, 139493]
    ⟨p2, p2, p2, p5, p23, p883, p139493⟩ (by decide +kernel)

theorem p113320430149 : Nat.Prime 113320430149 :=
  certified 113320430149 2 37 [2, 2, 3, 337, 4943, 5669]
    ⟨p2, p2, p3, p337, p4943, p5669⟩ (by decide +kernel)

theorem p113332549199 : Nat.Prime 113332549199 :=
  certified 113332549199 7 37 [2, 11, 11, 47, 9964177]
    ⟨p2, p11, p11, p47, p9964177⟩ (by decide +kernel)

theorem p113355442427 : Nat.Prime 113355442427 :=
  certified 113355442427 2 37 [2, 83, 337, 2026303]
    ⟨p2, p83, p337, p2026303⟩ (by decide +kernel)

theorem p113359482667 : Nat.Prime 113359482667 :=
  certified 113359482667 2 37 [2, 3, 3, 3, 3, 6211, 112663]
    ⟨p2, p3, p3, p3, p3, p6211, p112663⟩ (by decide +kernel)

theorem p113400225739 : Nat.Prime 113400225739 :=
  certified 113400225739 3 37 [2, 3, 3, 17, 31, 71, 137, 1229]
    ⟨p2, p3, p3, p17, p31, p71, p137, p1229⟩ (by decide +kernel)

theorem p113405276987 : Nat.Prime 113405276987 :=
  certified 113405276987 2 37 [2, 113, 227, 1117, 1979]
    ⟨p2, p113, p227, p1117, p1979⟩ (by decide +kernel)

theorem p113407970881 : Nat.Prime 113407970881 :=
  certified 113407970881 17 37 [2, 2, 2, 2, 2, 2, 3, 5, 10613, 11131]
    ⟨p2, p2, p2, p2, p2, p2, p3, p5, p10613, p11131⟩ (by decide +kernel)

theorem p113413359337 : Nat.Prime 113413359337 :=
  certified 113413359337 7 37 [2, 2, 2, 3, 37, 37, 41, 84191]
    ⟨p2, p2, p2, p3, p37, p37, p41, p84191⟩ (by decide +kernel)

theorem p113433566231 : Nat.Prime 113433566231 :=
  certified 113433566231 13 37 [2, 5, 929, 12210287]
    ⟨p2, p5, p929, p12210287⟩ (by decide +kernel)

theorem p113472638387 : Nat.Prime 113472638387 :=
  certified 113472638387 2 37 [2, 27673, 2050241]
    ⟨p2, p27673, p2050241⟩ (by decide +kernel)

theorem p113500936147 : Nat.Prime 113500936147 :=
  certified 113500936147 5 37 [2, 3, 13, 12269, 118603]
    ⟨p2, p3, p13, p12269, p118603⟩ (by decide +kernel)

theorem p113502283781 : Nat.Prime 113502283781 :=
  certified 113502283781 7 37 [2, 2, 5, 823, 6895643]
    ⟨p2, p2, p5, p823, p6895643⟩ (by decide +kernel)

theorem p113542715513 : Nat.Prime 113542715513 :=
  certified 113542715513 3 37 [2, 2, 2, 61, 331, 509, 1381]
    ⟨p2, p2, p2, p61, p331, p509, p1381⟩ (by decide +kernel)

theorem p113553498349 : Nat.Prime 113553498349 :=
  certified 113553498349 10 37 [2, 2, 3, 3, 3, 1051421281]
    ⟨p2, p2, p3, p3, p3, p1051421281⟩ (by decide +kernel)

theorem p113557542277 : Nat.Prime 113557542277 :=
  certified 113557542277 2 37 [2, 2, 3, 17, 79, 7046261]
    ⟨p2, p2, p3, p17, p79, p7046261⟩ (by decide +kernel)

theorem p113561586067 : Nat.Prime 113561586067 :=
  certified 113561586067 2 37 [2, 3, 17, 491, 727, 3119]
    ⟨p2, p3, p17, p491, p727, p3119⟩ (by decide +kernel)

theorem p113577762073 : Nat.Prime 113577762073 :=
  certified 113577762073 5 37 [2, 2, 2, 3, 43, 110055971]
    ⟨p2, p2, p2, p3, p43, p110055971⟩ (by decide +kernel)

theorem p113589894793 : Nat.Prime 113589894793 :=
  certified 113589894793 5 37 [2, 2, 2, 3, 11, 15319, 28087]
    ⟨p2, p2, p2, p3, p11, p15319, p28087⟩ (by decide +kernel)

theorem p113596181273 : Nat.Prime 113596181273 :=
  certified 113596181273 5 37 [2, 2, 2, 7, 7013, 289249]
    ⟨p2, p2, p2, p7, p7013, p289249⟩ (by decide +kernel)

theorem p113630679367 : Nat.Prime 113630679367 :=
  certified 113630679367 3 37 [2, 3, 31, 5437, 112363]
    ⟨p2, p3, p31, p5437, p112363⟩ (by decide +kernel)

theorem p113652114757 : Nat.Prime 113652114757 :=
  certified 113652114757 5 37 [2, 2, 3, 79, 119886197]
    ⟨p2, p2, p3, p79, p119886197⟩ (by decide +kernel)

theorem p113672145383 : Nat.Prime 113672145383 :=
  certified 113672145383 5 37 [2, 56836072691]
    ⟨p2, p56836072691⟩ (by decide +kernel)

theorem p113712512939 : Nat.Prime 113712512939 :=
  certified 113712512939 2 37 [2, 19, 2992434551]
    ⟨p2, p19, p2992434551⟩ (by decide +kernel)

theorem p113715305063 : Nat.Prime 113715305063 :=
  certified 113715305063 5 37 [2, 3251, 17489281]
    ⟨p2, p3251, p17489281⟩ (by decide +kernel)

theorem p113716649773 : Nat.Prime 113716649773 :=
  certified 113716649773 2 37 [2, 2, 3, 3, 11, 23, 12485359]
    ⟨p2, p2, p3, p3, p11, p23, p12485359⟩ (by decide +kernel)

theorem p113719351721 : Nat.Prime 113719351721 :=
  certified 113719351721 3 37 [2, 2, 2, 5, 13, 23, 1297, 7331]
    ⟨p2, p2, p2, p5, p13, p23, p1297, p7331⟩ (by decide +kernel)

theorem p113800299647 : Nat.Prime 113800299647 :=
  certified 113800299647 5 37 [2, 11, 1873, 2761741]
    ⟨p2, p11, p1873, p2761741⟩ (by decide +kernel)

theorem p113816492501 : Nat.Prime 113816492501 :=
  certified 113816492501 2 37 [2, 2, 5, 5, 5, 5, 47, 883, 1097]
    ⟨p2, p2, p5, p5, p5, p5, p47, p883, p1097⟩ (by decide +kernel)

theorem p113846182909 : Nat.Prime 113846182909 :=
  certified 113846182909 6 37 [2, 2, 3, 5381, 1763089]
    ⟨p2, p2, p3, p5381, p1763089⟩ (by decide +kernel)

theorem p113856980309 : Nat.Prime 113856980309 :=
  certified 113856980309 2 37 [2, 2, 37, 373, 2062477]
    ⟨p2, p2, p37, p373, p2062477⟩ (by decide +kernel)

theorem p113865860929 : Nat.Prime 113865860929 :=
  certified 113865860929 13 37 [2, 2, 2, 2, 2, 2, 3, 31, 31, 617119]
    ⟨p2, p2, p2, p2, p2, p2, p3, p31, p31, p617119⟩ (by decide +kernel)

theorem p113897475157 : Nat.Prime 113897475157 :=
  certified 113897475157 2 37 [2, 2, 3, 43, 797, 276953]
    ⟨p2, p2, p3, p43, p797, p276953⟩ (by decide +kernel)

theorem p113921740643 : Nat.Prime 113921740643 :=
  certified 113921740643 2 37 [2, 181, 314700941]
    ⟨p2, p181, p314700941⟩ (by decide +kernel)

theorem p113925825401 : Nat.Prime 113925825401 :=
  certified 113925825401 3 37 [2, 2, 2, 5, 5, 43, 157, 84377]
    ⟨p2, p2, p2, p5, p5, p43, p157, p84377⟩ (by decide +kernel)

theorem p113931226349 : Nat.Prime 113931226349 :=
  certified 113931226349 2 37 [2, 2, 17, 4877, 343543]
    ⟨p2, p2, p17, p4877, p343543⟩ (by decide +kernel)

theorem p113935276753 : Nat.Prime 113935276753 :=
  certified 113935276753 5 37 [2, 2, 2, 2, 3, 11, 1163, 185543]
    ⟨p2, p2, p2, p2, p3, p11, p1163, p185543⟩ (by decide +kernel)

theorem p113979836857 : Nat.Prime 113979836857 :=
  certified 113979836857 7 37 [2, 2, 2, 3, 56269, 84401]
    ⟨p2, p2, p2, p3, p56269, p84401⟩ (by decide +kernel)

theorem p114000094319 : Nat.Prime 114000094319 :=
  certified 114000094319 11 37 [2, 11, 5181822469]
    ⟨p2, p11, p5181822469⟩ (by decide +kernel)

theorem p114001692503 : Nat.Prime 114001692503 :=
  certified 114001692503 5 37 [2, 1531, 37231121]
    ⟨p2, p1531, p37231121⟩ (by decide +kernel)

theorem p114020353537 : Nat.Prime 114020353537 :=
  certified 114020353537 7 37 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 167, 337, 1319]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p167, p337, p1319⟩ (by decide +kernel)

theorem p114028457717 : Nat.Prime 114028457717 :=
  certified 114028457717 2 37 [2, 2, 59, 13829, 34939]
    ⟨p2, p2, p59, p13829, p34939⟩ (by decide +kernel)

theorem p114035211457 : Nat.Prime 114035211457 :=
  certified 114035211457 5 37 [2, 2, 2, 2, 2, 2, 3, 23, 61, 173, 2447]
    ⟨p2, p2, p2, p2, p2, p2, p3, p23, p61, p173, p2447⟩ (by decide +kernel)

theorem p114039263797 : Nat.Prime 114039263797 :=
  certified 114039263797 11 37 [2, 2, 3, 17, 8863, 63073]
    ⟨p2, p2, p3, p17, p8863, p63073⟩ (by decide +kernel)

theorem p114043653907 : Nat.Prime 114043653907 :=
  certified 114043653907 2 37 [2, 3, 7, 13, 19, 1237, 8887]
    ⟨p2, p3, p7, p13, p19, p1237, p8887⟩ (by decide +kernel)

theorem p114056798393 : Nat.Prime 114056798393 :=
  certified 114056798393 3 37 [2, 2, 2, 29, 53, 269, 34483]
    ⟨p2, p2, p2, p29, p53, p269, p34483⟩ (by decide +kernel)

theorem p114068983073 : Nat.Prime 114068983073 :=
  certified 114068983073 3 37 [2, 2, 2, 2, 2, 11, 19, 101, 168869]
    ⟨p2, p2, p2, p2, p2, p11, p19, p101, p168869⟩ (by decide +kernel)

theorem p114081142069 : Nat.Prime 114081142069 :=
  certified 114081142069 2 37 [2, 2, 3, 3, 3, 919, 1149409]
    ⟨p2, p2, p3, p3, p3, p919, p1149409⟩ (by decide +kernel)

theorem p114096003739 : Nat.Prime 114096003739 :=
  certified 114096003739 3 37 [2, 3, 50119, 379417]
    ⟨p2, p3, p50119, p379417⟩ (by decide +kernel)

theorem p114133838473 : Nat.Prime 114133838473 :=
  certified 114133838473 10 37 [2, 2, 2, 3, 3, 241, 6577561]
    ⟨p2, p2, p2, p3, p3, p241, p6577561⟩ (by decide +kernel)

theorem p114148703827 : Nat.Prime 114148703827 :=
  certified 114148703827 2 37 [2, 3, 3, 2069, 3065053]
    ⟨p2, p3, p3, p2069, p3065053⟩ (by decide +kernel)

theorem p114150055297 : Nat.Prime 114150055297 :=
  certified 114150055297 5 37 [2, 2, 2, 2, 2, 2, 2, 3, 5279, 56311]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5279, p56311⟩ (by decide +kernel)

theorem p114156812639 : Nat.Prime 114156812639 :=
  certified 114156812639 7 37 [2, 11, 47, 61, 1809887]
    ⟨p2, p11, p47, p61, p1809887⟩ (by decide +kernel)

theorem p114158164121 : Nat.Prime 114158164121 :=
  certified 114158164121 19 37 [2, 2, 2, 5, 7, 11, 13, 23, 113, 1097]
    ⟨p2, p2, p2, p5, p7, p11, p13, p23, p113, p1097⟩ (by decide +kernel)

theorem p114171119599 : Nat.Prime 114171119599 :=
  certified 114171119599 3 37 [2, 3, 59, 71, 227, 20011]
    ⟨p2, p3, p59, p71, p227, p20011⟩ (by decide +kernel)

theorem p114223044953 : Nat.Prime 114223044953 :=
  certified 114223044953 3 37 [2, 2, 2, 19, 29, 4447, 5827]
    ⟨p2, p2, p2, p19, p29, p4447, p5827⟩ (by decide +kernel)

theorem p114242042087 : Nat.Prime 114242042087 :=
  certified 114242042087 5 37 [2, 26399, 2163757]
    ⟨p2, p26399, p2163757⟩ (by decide +kernel)

theorem p114243323617 : Nat.Prime 114243323617 :=
  certified 114243323617 5 37 [2, 2, 2, 2, 2, 3, 3, 3, 71, 101, 18439]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p71, p101, p18439⟩ (by decide +kernel)

theorem p114262252277 : Nat.Prime 114262252277 :=
  certified 114262252277 2 37 [2, 2, 23, 487, 2550269]
    ⟨p2, p2, p23, p487, p2550269⟩ (by decide +kernel)

theorem p114296041973 : Nat.Prime 114296041973 :=
  certified 114296041973 2 37 [2, 2, 7, 6971, 585569]
    ⟨p2, p2, p7, p6971, p585569⟩ (by decide +kernel)

theorem p114338321459 : Nat.Prime 114338321459 :=
  certified 114338321459 2 37 [2, 169069, 338141]
    ⟨p2, p169069, p338141⟩ (by decide +kernel)

theorem p114347451331 : Nat.Prime 114347451331 :=
  certified 114347451331 11 37 [2, 3, 3, 3, 3, 5, 7, 20167099]
    ⟨p2, p3, p3, p3, p3, p5, p7, p20167099⟩ (by decide +kernel)

theorem p114367741487 : Nat.Prime 114367741487 :=
  certified 114367741487 5 37 [2, 57183870743]
    ⟨p2, p57183870743⟩ (by decide +kernel)

theorem p114377210797 : Nat.Prime 114377210797 :=
  certified 114377210797 2 37 [2, 2, 3, 11527, 826879]
    ⟨p2, p2, p3, p11527, p826879⟩ (by decide +kernel)

theorem p114383974841 : Nat.Prime 114383974841 :=
  certified 114383974841 6 37 [2, 2, 2, 5, 31, 1091, 84551]
    ⟨p2, p2, p2, p5, p31, p1091, p84551⟩ (by decide +kernel)

theorem p114388033129 : Nat.Prime 114388033129 :=
  certified 114388033129 7 37 [2, 2, 2, 3, 53, 7013, 12823]
    ⟨p2, p2, p2, p3, p53, p7013, p12823⟩ (by decide +kernel)

theorem p114400209349 : Nat.Prime 114400209349 :=
  certified 114400209349 2 37 [2, 2, 3, 3, 53, 61, 439, 2239]
    ⟨p2, p2, p3, p3, p53, p61, p439, p2239⟩ (by decide +kernel)

theorem p114404268001 : Nat.Prime 114404268001 :=
  certified 114404268001 29 37 [2, 2, 2, 2, 2, 3, 5, 5, 5, 11, 41, 21139]
    ⟨p2, p2, p2, p2, p2, p3, p5, p5, p5, p11, p41, p21139⟩ (by decide +kernel)

theorem p114421857161 : Nat.Prime 114421857161 :=
  certified 114421857161 3 37 [2, 2, 2, 5, 13, 17, 1301, 9949]
    ⟨p2, p2, p2, p5, p13, p17, p1301, p9949⟩ (by decide +kernel)

theorem p114424563277 : Nat.Prime 114424563277 :=
  certified 114424563277 2 37 [2, 2, 3, 3, 3, 23, 46064639]
    ⟨p2, p2, p3, p3, p3, p23, p46064639⟩ (by decide +kernel)

theorem p114425915977 : Nat.Prime 114425915977 :=
  certified 114425915977 5 37 [2, 2, 2, 3, 3, 3, 1249, 424139]
    ⟨p2, p2, p2, p3, p3, p3, p1249, p424139⟩ (by decide +kernel)

theorem p114432681829 : Nat.Prime 114432681829 :=
  certified 114432681829 2 37 [2, 2, 3, 727, 13116997]
    ⟨p2, p2, p3, p727, p13116997⟩ (by decide +kernel)

theorem p114438094349 : Nat.Prime 114438094349 :=
  certified 114438094349 2 37 [2, 2, 28609523587]
    ⟨p2, p2, p28609523587⟩ (by decide +kernel)

theorem p114462452317 : Nat.Prime 114462452317 :=
  certified 114462452317 2 37 [2, 2, 3, 857, 1699, 6551]
    ⟨p2, p2, p3, p857, p1699, p6551⟩ (by decide +kernel)

theorem p114478692407 : Nat.Prime 114478692407 :=
  certified 114478692407 5 37 [2, 13, 277, 15895403]
    ⟨p2, p13, p277, p15895403⟩ (by decide +kernel)

theorem p114503051653 : Nat.Prime 114503051653 :=
  certified 114503051653 2 37 [2, 2, 3, 11, 11, 78858851]
    ⟨p2, p2, p3, p11, p11, p78858851⟩ (by decide +kernel)

theorem p114522004901 : Nat.Prime 114522004901 :=
  certified 114522004901 2 37 [2, 2, 5, 5, 89, 709, 18149]
    ⟨p2, p2, p5, p5, p89, p709, p18149⟩ (by decide +kernel)

theorem p114523357583 : Nat.Prime 114523357583 :=
  certified 114523357583 5 37 [2, 8377, 6835583]
    ⟨p2, p8377, p6835583⟩ (by decide +kernel)

theorem p114527262373 : Nat.Prime 114527262373 :=
  certified 114527262373 2 37 [2, 2, 3, 65129, 146539]
    ⟨p2, p2, p3, p65129, p146539⟩ (by decide +kernel)

theorem p114530126927 : Nat.Prime 114530126927 :=
  certified 114530126927 5 37 [2, 97, 107, 5517397]
    ⟨p2, p97, p107, p5517397⟩ (by decide +kernel)

theorem p114555845497 : Nat.Prime 114555845497 :=
  certified 114555845497 10 37 [2, 2, 2, 3, 56401, 84629]
    ⟨p2, p2, p2, p3, p56401, p84629⟩ (by decide +kernel)

theorem p114560783101 : Nat.Prime 114560783101 :=
  certified 114560783101 2 37 [2, 2, 3, 3, 5, 5, 19, 211, 31751]
    ⟨p2, p2, p3, p3, p5, p5, p19, p211, p31751⟩ (by decide +kernel)

theorem p114575141599 : Nat.Prime 114575141599 :=
  certified 114575141599 7 37 [2, 3, 112831, 169243]
    ⟨p2, p3, p112831, p169243⟩ (by decide +kernel)

theorem p114580218787 : Nat.Prime 114580218787 :=
  certified 114580218787 2 37 [2, 3, 11, 1736063921]
    ⟨p2, p3, p11, p1736063921⟩ (by decide +kernel)

theorem p114689918237 : Nat.Prime 114689918237 :=
  certified 114689918237 2 37 [2, 2, 28672479559]
    ⟨p2, p2, p28672479559⟩ (by decide +kernel)

theorem p114703126357 : Nat.Prime 114703126357 :=
  certified 114703126357 14 37 [2, 2, 3, 7, 13, 13, 167, 48383]
    ⟨p2, p2, p3, p7, p13, p13, p167, p48383⟩ (by decide +kernel)

theorem p114729206069 : Nat.Prime 114729206069 :=
  certified 114729206069 2 37 [2, 2, 57179, 501623]
    ⟨p2, p2, p57179, p501623⟩ (by decide +kernel)

theorem p114768670013 : Nat.Prime 114768670013 :=
  certified 114768670013 2 37 [2, 2, 17, 47, 53, 307, 2207]
    ⟨p2, p2, p17, p47, p53, p307, p2207⟩ (by decide +kernel)

theorem p114790647791 : Nat.Prime 114790647791 :=
  certified 114790647791 14 37 [2, 5, 7, 13, 23, 5484503]
    ⟨p2, p5, p7, p13, p23, p5484503⟩ (by decide +kernel)

theorem p114811867427 : Nat.Prime 114811867427 :=
  certified 114811867427 2 37 [2, 3727, 15402719]
    ⟨p2, p3727, p15402719⟩ (by decide +kernel)

theorem p114820494143 : Nat.Prime 114820494143 :=
  certified 114820494143 5 37 [2, 34403, 1668757]
    ⟨p2, p34403, p1668757⟩ (by decide +kernel)

theorem p114848465371 : Nat.Prime 114848465371 :=
  certified 114848465371 2 37 [2, 3, 5, 311, 12309589]
    ⟨p2, p3, p5, p311, p12309589⟩ (by decide +kernel)

theorem p114859310113 : Nat.Prime 114859310113 :=
  certified 114859310113 5 37 [2, 2, 2, 2, 2, 3, 3, 19, 59, 359, 991]
    ⟨p2, p2, p2, p2, p2, p3, p3, p19, p59, p359, p991⟩ (by decide +kernel)

theorem p114861616393 : Nat.Prime 114861616393 :=
  certified 114861616393 5 37 [2, 2, 2, 3, 31, 131, 263, 4481]
    ⟨p2, p2, p2, p3, p31, p131, p263, p4481⟩ (by decide +kernel)

theorem p114954224389 : Nat.Prime 114954224389 :=
  certified 114954224389 2 37 [2, 2, 3, 23, 23, 29, 601, 1039]
    ⟨p2, p2, p3, p23, p23, p29, p601, p1039⟩ (by decide +kernel)

theorem p114993557387 : Nat.Prime 114993557387 :=
  certified 114993557387 2 37 [2, 19, 53, 57097099]
    ⟨p2, p19, p53, p57097099⟩ (by decide +kernel)

theorem p115013904589 : Nat.Prime 115013904589 :=
  certified 115013904589 2 37 [2, 2, 3, 3, 3, 3, 11, 32271017]
    ⟨p2, p2, p3, p3, p3, p3, p11, p32271017⟩ (by decide +kernel)

theorem p115023400799 : Nat.Prime 115023400799 :=
  certified 115023400799 13 37 [2, 23, 83, 1259, 23929]
    ⟨p2, p23, p83, p1259, p23929⟩ (by decide +kernel)

theorem p115030183913 : Nat.Prime 115030183913 :=
  certified 115030183913 3 37 [2, 2, 2, 7, 23, 73, 101, 12113]
    ⟨p2, p2, p2, p7, p23, p73, p101, p12113⟩ (by decide +kernel)

theorem p115057016819 : Nat.Prime 115057016819 :=
  certified 115057016819 2 37 [2, 231463, 248543]
    ⟨p2, p231463, p248543⟩ (by decide +kernel)

theorem p115072243651 : Nat.Prime 115072243651 :=
  certified 115072243651 3 37 [2, 3, 3, 3, 5, 5, 7, 13, 13, 72053]
    ⟨p2, p3, p3, p3, p5, p5, p7, p13, p13, p72053⟩ (by decide +kernel)

theorem p115083099113 : Nat.Prime 115083099113 :=
  certified 115083099113 3 37 [2, 2, 2, 29, 5849, 84809]
    ⟨p2, p2, p2, p29, p5849, p84809⟩ (by decide +kernel)

theorem p115109509309 : Nat.Prime 115109509309 :=
  certified 115109509309 6 37 [2, 2, 3, 191, 331, 151729]
    ⟨p2, p2, p3, p191, p331, p151729⟩ (by decide +kernel)

theorem p115110253183 : Nat.Prime 115110253183 :=
  certified 115110253183 7 37 [2, 3, 19, 157, 197, 32647]
    ⟨p2, p3, p19, p157, p197, p32647⟩ (by decide +kernel)

theorem p115117025509 : Nat.Prime 115117025509 :=
  certified 115117025509 6 37 [2, 2, 3, 3, 3197695153]
    ⟨p2, p2, p3, p3, p3197695153⟩ (by decide +kernel)

theorem p115122732929 : Nat.Prime 115122732929 :=
  certified 115122732929 3 37 [2, 2, 2, 2, 2, 2, 2, 7, 131, 980803]
    ⟨p2, p2, p2, p2, p2, p2, p2, p7, p131, p980803⟩ (by decide +kernel)

theorem p115145527507 : Nat.Prime 115145527507 :=
  certified 115145527507 2 37 [2, 3, 5527, 3472213]
    ⟨p2, p3, p5527, p3472213⟩ (by decide +kernel)

theorem p115154141161 : Nat.Prime 115154141161 :=
  certified 115154141161 14 37 [2, 2, 2, 3, 5, 6029, 159167]
    ⟨p2, p2, p2, p3, p5, p6029, p159167⟩ (by decide +kernel)

theorem p115168691497 : Nat.Prime 115168691497 :=
  certified 115168691497 5 37 [2, 2, 2, 3, 61, 311, 252949]
    ⟨p2, p2, p2, p3, p61, p311, p252949⟩ (by decide +kernel)

theorem p115178101349 : Nat.Prime 115178101349 :=
  certified 115178101349 2 37 [2, 2, 28794525337]
    ⟨p2, p2, p28794525337⟩ (by decide +kernel)

theorem p115204208111 : Nat.Prime 115204208111 :=
  certified 115204208111 11 37 [2, 5, 743, 1723, 8999]
    ⟨p2, p5, p743, p1723, p8999⟩ (by decide +kernel)

theorem p115214761469 : Nat.Prime 115214761469 :=
  certified 115214761469 2 37 [2, 2, 193, 149241919]
    ⟨p2, p2, p193, p149241919⟩ (by decide +kernel)

theorem p115232746793 : Nat.Prime 115232746793 :=
  certified 115232746793 3 37 [2, 2, 2, 277, 491, 105907]
    ⟨p2, p2, p2, p277, p491, p105907⟩ (by decide +kernel)

theorem p115286731849 : Nat.Prime 115286731849 :=
  certified 115286731849 29 37 [2, 2, 2, 3, 3, 1601204609]
    ⟨p2, p2, p2, p3, p3, p1601204609⟩ (by decide +kernel)

theorem p115298956237 : Nat.Prime 115298956237 :=
  certified 115298956237 5 37 [2, 2, 3, 9608246353]
    ⟨p2, p2, p3, p9608246353⟩ (by decide +kernel)

theorem p115320688909 : Nat.Prime 115320688909 :=
  certified 115320688909 7 37 [2, 2, 3, 23, 7901, 52883]
    ⟨p2, p2, p3, p23, p7901, p52883⟩ (by decide +kernel)

theorem p115349216141 : Nat.Prime 115349216141 :=
  certified 115349216141 2 37 [2, 2, 5, 59, 79, 1237387]
    ⟨p2, p2, p5, p59, p79, p1237387⟩ (by decide +kernel)

theorem p115353291743 : Nat.Prime 115353291743 :=
  certified 115353291743 5 37 [2, 13, 59, 8171, 9203]
    ⟨p2, p13, p59, p8171, p9203⟩ (by decide +kernel)

theorem p115361443193 : Nat.Prime 115361443193 :=
  certified 115361443193 3 37 [2, 2, 2, 84913, 169823]
    ⟨p2, p2, p2, p84913, p169823⟩ (by decide +kernel)

theorem p115365826099 : Nat.Prime 115365826099 :=
  certified 115365826099 2 37 [2, 3, 3, 3, 3, 3, 3, 269, 294149]
    ⟨p2, p3, p3, p3, p3, p3, p3, p269, p294149⟩ (by decide +kernel)

theorem p115376388233 : Nat.Prime 115376388233 :=
  certified 115376388233 3 37 [2, 2, 2, 7, 7, 1733, 169837]
    ⟨p2, p2, p2, p7, p7, p1733, p169837⟩ (by decide +kernel)

theorem p115377746921 : Nat.Prime 115377746921 :=
  certified 115377746921 3 37 [2, 2, 2, 5, 33967, 84919]
    ⟨p2, p2, p2, p5, p33967, p84919⟩ (by decide +kernel)

theorem p115381823033 : Nat.Prime 115381823033 :=
  certified 115381823033 3 37 [2, 2, 2, 7, 19, 1277, 84919]
    ⟨p2, p2, p2, p7, p19, p1277, p84919⟩ (by decide +kernel)

theorem p115400845841 : Nat.Prime 115400845841 :=
  certified 115400845841 3 37 [2, 2, 2, 2, 5, 7, 23, 211, 42463]
    ⟨p2, p2, p2, p2, p5, p7, p23, p211, p42463⟩ (by decide +kernel)

theorem p115429382557 : Nat.Prime 115429382557 :=
  certified 115429382557 5 37 [2, 2, 3, 4831, 1991123]
    ⟨p2, p2, p3, p4831, p1991123⟩ (by decide +kernel)

theorem p115463360393 : Nat.Prime 115463360393 :=
  certified 115463360393 3 37 [2, 2, 2, 17, 19, 23, 83, 89, 263]
    ⟨p2, p2, p2, p17, p19, p23, p83, p89, p263⟩ (by decide +kernel)

theorem p115475593411 : Nat.Prime 115475593411 :=
  certified 115475593411 3 37 [2, 3, 3, 3, 3, 5, 631, 225931]
    ⟨p2, p3, p3, p3, p3, p5, p631, p225931⟩ (by decide +kernel)

theorem p115523172761 : Nat.Prime 115523172761 :=
  certified 115523172761 3 37 [2, 2, 2, 5, 31, 41, 829, 2741]
    ⟨p2, p2, p2, p5, p31, p41, p829, p2741⟩ (by decide +kernel)

theorem p115586740333 : Nat.Prime 115586740333 :=
  certified 115586740333 5 37 [2, 2, 3, 3, 7, 7, 157, 487, 857]
    ⟨p2, p2, p3, p3, p7, p7, p157, p487, p857⟩ (by decide +kernel)

theorem p115649645159 : Nat.Prime 115649645159 :=
  certified 115649645159 11 37 [2, 1033, 55977563]
    ⟨p2, p1033, p55977563⟩ (by decide +kernel)

theorem p115679573687 : Nat.Prime 115679573687 :=
  certified 115679573687 5 37 [2, 23, 167, 2399, 6277]
    ⟨p2, p23, p167, p2399, p6277⟩ (by decide +kernel)

theorem p115682294639 : Nat.Prime 115682294639 :=
  certified 115682294639 7 37 [2, 83, 479, 911, 1597]
    ⟨p2, p83, p479, p911, p1597⟩ (by decide +kernel)

theorem p115714948499 : Nat.Prime 115714948499 :=
  certified 115714948499 2 37 [2, 83, 439, 1587877]
    ⟨p2, p83, p439, p1587877⟩ (by decide +kernel)

theorem p115724473411 : Nat.Prime 115724473411 :=
  certified 115724473411 2 37 [2, 3, 5, 7, 13, 42389917]
    ⟨p2, p3, p5, p7, p13, p42389917⟩ (by decide +kernel)

theorem p115736720381 : Nat.Prime 115736720381 :=
  certified 115736720381 2 37 [2, 2, 5, 25321, 228539]
    ⟨p2, p2, p5, p25321, p228539⟩ (by decide +kernel)

theorem p115739670551 : Nat.Prime 115739670551 :=
  certified 115739670551 7 37 [2, 5, 5, 7, 557, 593689]
    ⟨p2, p5, p5, p7, p557, p593689⟩ (by decide +kernel)

theorem p115743524443 : Nat.Prime 115743524443 :=
  certified 115743524443 2 37 [2, 3, 7, 13, 457, 463861]
    ⟨p2, p3, p7, p13, p457, p463861⟩ (by decide +kernel)

theorem p115754071297 : Nat.Prime 115754071297 :=
  certified 115754071297 5 37 [2, 2, 2, 2, 2, 2, 2, 2, 3, 397, 443, 857]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p397, p443, p857⟩ (by decide +kernel)

theorem p115761216157 : Nat.Prime 115761216157 :=
  certified 115761216157 5 37 [2, 2, 3, 2311, 4174283]
    ⟨p2, p2, p3, p2311, p4174283⟩ (by decide +kernel)

theorem p115766621813 : Nat.Prime 115766621813 :=
  certified 115766621813 2 37 [2, 2, 379, 733, 104179]
    ⟨p2, p2, p379, p733, p104179⟩ (by decide +kernel)

theorem p115777548109 : Nat.Prime 115777548109 :=
  certified 115777548109 2 37 [2, 2, 3, 3, 3216043003]
    ⟨p2, p2, p3, p3, p3216043003⟩ (by decide +kernel)

theorem p115781630617 : Nat.Prime 115781630617 :=
  certified 115781630617 5 37 [2, 2, 2, 3, 3, 479, 3357157]
    ⟨p2, p2, p2, p3, p3, p479, p3357157⟩ (by decide +kernel)

theorem p115829273557 : Nat.Prime 115829273557 :=
  certified 115829273557 2 37 [2, 2, 3, 3, 23, 911, 153557]
    ⟨p2, p2, p3, p3, p23, p911, p153557⟩ (by decide +kernel)

theorem p115859224973 : Nat.Prime 115859224973 :=
  certified 115859224973 2 37 [2, 2, 79, 366643117]
    ⟨p2, p2, p79, p366643117⟩ (by decide +kernel)

theorem p115866721871 : Nat.Prime 115866721871 :=
  certified 115866721871 17 37 [2, 5, 11586672187]
    ⟨p2, p5, p11586672187⟩ (by decide +kernel)

theorem p115908245197 : Nat.Prime 115908245197 :=
  certified 115908245197 2 37 [2, 2, 3, 107, 127, 607, 1171]
    ⟨p2, p2, p3, p107, p127, p607, p1171⟩ (by decide +kernel)

theorem p115921606499 : Nat.Prime 115921606499 :=
  certified 115921606499 2 37 [2, 4231, 13699079]
    ⟨p2, p4231, p13699079⟩ (by decide +kernel)

theorem p115924587517 : Nat.Prime 115924587517 :=
  certified 115924587517 2 37 [2, 2, 3, 3, 3220127431]
    ⟨p2, p2, p3, p3, p3220127431⟩ (by decide +kernel)

theorem p115971237559 : Nat.Prime 115971237559 :=
  certified 115971237559 3 37 [2, 3, 3, 11, 83, 373, 18919]
    ⟨p2, p3, p3, p11, p83, p373, p18919⟩ (by decide +kernel)

theorem p116002229279 : Nat.Prime 116002229279 :=
  certified 116002229279 17 37 [2, 13, 23, 9323, 20807]
    ⟨p2, p13, p23, p9323, p20807⟩ (by decide +kernel)

theorem p116009041177 : Nat.Prime 116009041177 :=
  certified 116009041177 10 37 [2, 2, 2, 3, 3, 7, 9461, 24329]
    ⟨p2, p2, p2, p3, p3, p7, p9461, p24329⟩ (by decide +kernel)

theorem p116082622511 : Nat.Prime 116082622511 :=
  certified 116082622511 7 37 [2, 5, 733, 15836647]
    ⟨p2, p5, p733, p15836647⟩ (by decide +kernel)

theorem p116092162721 : Nat.Prime 116092162721 :=
  certified 116092162721 3 37 [2, 2, 2, 2, 2, 5, 4259, 170363]
    ⟨p2, p2, p2, p2, p2, p5, p4259, p170363⟩ (by decide +kernel)

theorem p116137142501 : Nat.Prime 116137142501 :=
  certified 116137142501 3 37 [2, 2, 5, 5, 5, 5, 293, 331, 479]
    ⟨p2, p2, p5, p5, p5, p5, p293, p331, p479⟩ (by decide +kernel)

theorem p116152137719 : Nat.Prime 116152137719 :=
  certified 116152137719 7 37 [2, 83, 2351, 297623]
    ⟨p2, p83, p2351, p297623⟩ (by decide +kernel)

theorem p116157590749 : Nat.Prime 116157590749 :=
  certified 116157590749 2 37 [2, 2, 3, 3, 2791, 1156073]
    ⟨p2, p2, p3, p3, p2791, p1156073⟩ (by decide +kernel)

theorem p116177906543 : Nat.Prime 116177906543 :=
  certified 116177906543 5 37 [2, 58088953271]
    ⟨p2, p58088953271⟩ (by decide +kernel)

theorem p116205310153 : Nat.Prime 116205310153 :=
  certified 116205310153 5 37 [2, 2, 2, 3, 3, 3, 31, 59, 107, 2749]
    ⟨p2, p2, p2, p3, p3, p3, p31, p59, p107, p2749⟩ (by decide +kernel)

theorem p116214855389 : Nat.Prime 116214855389 :=
  certified 116214855389 2 37 [2, 2, 17, 41, 89, 468359]
    ⟨p2, p2, p17, p41, p89, p468359⟩ (by decide +kernel)

theorem p116218946219 : Nat.Prime 116218946219 :=
  certified 116218946219 2 37 [2, 53, 1096405153]
    ⟨p2, p53, p1096405153⟩ (by decide +kernel)

theorem p116221673549 : Nat.Prime 116221673549 :=
  certified 116221673549 2 37 [2, 2, 67, 433662961]
    ⟨p2, p2, p67, p433662961⟩ (by decide +kernel)

theorem p116233946749 : Nat.Prime 116233946749 :=
  certified 116233946749 2 37 [2, 2, 3, 3, 54577, 59159]
    ⟨p2, p2, p3, p3, p54577, p59159⟩ (by decide +kernel)

theorem p116237270689 : Nat.Prime 116237270689 :=
  certified 116237270689 13 37 [2, 2, 2, 2, 2, 3, 7, 11, 59, 266521]
    ⟨p2, p2, p2, p2, p2, p3, p7, p11, p59, p266521⟩ (by decide +kernel)

theorem p116238037943 : Nat.Prime 116238037943 :=
  certified 116238037943 5 37 [2, 13, 887, 5040241]
    ⟨p2, p13, p887, p5040241⟩ (by decide +kernel)

theorem p116239401697 : Nat.Prime 116239401697 :=
  certified 116239401697 5 37 [2, 2, 2, 2, 2, 3, 11, 7103, 15497]
    ⟨p2, p2, p2, p2, p2, p3, p11, p7103, p15497⟩ (by decide +kernel)

theorem p116251675669 : Nat.Prime 116251675669 :=
  certified 116251675669 2 37 [2, 2, 3, 3, 10597, 304729]
    ⟨p2, p2, p3, p3, p10597, p304729⟩ (by decide +kernel)

theorem p116266678417 : Nat.Prime 116266678417 :=
  certified 116266678417 11 37 [2, 2, 2, 2, 3, 3, 7, 19, 997, 6089]
    ⟨p2, p2, p2, p2, p3, p3, p7, p19, p997, p6089⟩ (by decide +kernel)

theorem p116292594269 : Nat.Prime 116292594269 :=
  certified 116292594269 2 37 [2, 2, 29073148567]
    ⟨p2, p2, p29073148567⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
