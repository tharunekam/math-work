import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S008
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
import SquareAdjacentStripPrimesD02S011
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S013
import SquareAdjacentStripPrimesD02S015
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S021
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S044
import SquareAdjacentStripPrimesD02S051
import SquareAdjacentStripPrimesD02S059
import SquareAdjacentStripPrimesD02S074
import SquareAdjacentStripPrimesD02S077
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S003
import SquareAdjacentStripPrimesD03S004
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S007
import SquareAdjacentStripPrimesD03S009
import SquareAdjacentStripPrimesD03S014
import SquareAdjacentStripPrimesD03S016
import SquareAdjacentStripPrimesD03S021
import SquareAdjacentStripPrimesD03S025
import SquareAdjacentStripPrimesD03S031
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
import SquareAdjacentStripPrimesD04S053
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S061
import SquareAdjacentStripPrimesD04S062
import SquareAdjacentStripPrimesD04S067
import SquareAdjacentStripPrimesD04S068
import SquareAdjacentStripPrimesD04S079
import SquareAdjacentStripPrimesD04S080
import SquareAdjacentStripPrimesD04S081

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p1265060312939 : Nat.Prime 1265060312939 :=
  certified 1265060312939 2 41 [2, 197, 3210812977]
    ⟨p2, p197, p3210812977⟩ (by decide +kernel)

theorem p1265181788747 : Nat.Prime 1265181788747 :=
  certified 1265181788747 2 41 [2, 31, 1621, 12588623]
    ⟨p2, p31, p1621, p12588623⟩ (by decide +kernel)

theorem p1265330266777 : Nat.Prime 1265330266777 :=
  certified 1265330266777 5 41 [2, 2, 2, 3, 3, 17574031483]
    ⟨p2, p2, p2, p3, p3, p17574031483⟩ (by decide +kernel)

theorem p1265897264579 : Nat.Prime 1265897264579 :=
  certified 1265897264579 2 41 [2, 632948632289]
    ⟨p2, p632948632289⟩ (by decide +kernel)

theorem p1266000777869 : Nat.Prime 1266000777869 :=
  certified 1266000777869 2 41 [2, 2, 43717, 7239751]
    ⟨p2, p2, p43717, p7239751⟩ (by decide +kernel)

theorem p1266005278507 : Nat.Prime 1266005278507 :=
  certified 1266005278507 2 41 [2, 3, 193, 1093268807]
    ⟨p2, p3, p193, p1093268807⟩ (by decide +kernel)

theorem p1266365358163 : Nat.Prime 1266365358163 :=
  certified 1266365358163 3 41 [2, 3, 3, 257, 273749537]
    ⟨p2, p3, p3, p257, p273749537⟩ (by decide +kernel)

theorem p1266437380277 : Nat.Prime 1266437380277 :=
  certified 1266437380277 2 41 [2, 2, 1559, 203084891]
    ⟨p2, p2, p1559, p203084891⟩ (by decide +kernel)

theorem p1267409875813 : Nat.Prime 1267409875813 :=
  certified 1267409875813 6 41 [2, 2, 3, 233, 453293947]
    ⟨p2, p2, p3, p233, p453293947⟩ (by decide +kernel)

theorem p1267450407701 : Nat.Prime 1267450407701 :=
  certified 1267450407701 2 41 [2, 2, 5, 5, 59, 214822103]
    ⟨p2, p2, p5, p5, p59, p214822103⟩ (by decide +kernel)

theorem p1267680082583 : Nat.Prime 1267680082583 :=
  certified 1267680082583 5 41 [2, 633840041291]
    ⟨p2, p633840041291⟩ (by decide +kernel)

theorem p1268770201597 : Nat.Prime 1268770201597 :=
  certified 1268770201597 2 41 [2, 2, 3, 3, 3, 127, 92502931]
    ⟨p2, p2, p3, p3, p3, p127, p92502931⟩ (by decide +kernel)

theorem p1268864820499 : Nat.Prime 1268864820499 :=
  certified 1268864820499 2 41 [2, 3, 11, 2069, 9292037]
    ⟨p2, p3, p11, p2069, p9292037⟩ (by decide +kernel)

theorem p1268921674859 : Nat.Prime 1268921674859 :=
  certified 1268921674859 2 41 [2, 659, 962763031]
    ⟨p2, p659, p962763031⟩ (by decide +kernel)

theorem p1269337969189 : Nat.Prime 1269337969189 :=
  certified 1269337969189 2 41 [2, 2, 3, 3, 17, 23, 90177463]
    ⟨p2, p2, p3, p3, p17, p23, p90177463⟩ (by decide +kernel)

theorem p1269477677459 : Nat.Prime 1269477677459 :=
  certified 1269477677459 2 41 [2, 634738838729]
    ⟨p2, p634738838729⟩ (by decide +kernel)

theorem p1269514362713 : Nat.Prime 1269514362713 :=
  certified 1269514362713 3 41 [2, 2, 2, 269, 589923031]
    ⟨p2, p2, p2, p269, p589923031⟩ (by decide +kernel)

theorem p1269585843629 : Nat.Prime 1269585843629 :=
  certified 1269585843629 2 41 [2, 2, 317396460907]
    ⟨p2, p2, p317396460907⟩ (by decide +kernel)

theorem p1269811205713 : Nat.Prime 1269811205713 :=
  certified 1269811205713 11 41 [2, 2, 2, 2, 3, 3, 3, 3, 7, 37, 47, 80489]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p7, p37, p47, p80489⟩ (by decide +kernel)

theorem p1269944626103 : Nat.Prime 1269944626103 :=
  certified 1269944626103 5 41 [2, 187469, 3387079]
    ⟨p2, p187469, p3387079⟩ (by decide +kernel)

theorem p1270243956523 : Nat.Prime 1270243956523 :=
  certified 1270243956523 2 41 [2, 3, 107, 1978573141]
    ⟨p2, p3, p107, p1978573141⟩ (by decide +kernel)

theorem p1270379206301 : Nat.Prime 1270379206301 :=
  certified 1270379206301 3 41 [2, 2, 5, 5, 739, 17190517]
    ⟨p2, p2, p5, p5, p739, p17190517⟩ (by decide +kernel)

theorem p1270406257103 : Nat.Prime 1270406257103 :=
  certified 1270406257103 7 41 [2, 37, 17167652123]
    ⟨p2, p37, p17167652123⟩ (by decide +kernel)

theorem p1270541515319 : Nat.Prime 1270541515319 :=
  certified 1270541515319 13 41 [2, 635270757659]
    ⟨p2, p635270757659⟩ (by decide +kernel)

theorem p1270762452781 : Nat.Prime 1270762452781 :=
  certified 1270762452781 2 41 [2, 2, 3, 5, 21179374213]
    ⟨p2, p2, p3, p5, p21179374213⟩ (by decide +kernel)

theorem p1270830090709 : Nat.Prime 1270830090709 :=
  certified 1270830090709 2 41 [2, 2, 3, 3, 43, 4729, 173599]
    ⟨p2, p2, p3, p3, p43, p4729, p173599⟩ (by decide +kernel)

theorem p1270879692811 : Nat.Prime 1270879692811 :=
  certified 1270879692811 3 41 [2, 3, 5, 7, 13, 421, 1105757]
    ⟨p2, p3, p5, p7, p13, p421, p1105757⟩ (by decide +kernel)

theorem p1271136737587 : Nat.Prime 1271136737587 :=
  certified 1271136737587 2 41 [2, 3, 619, 342255449]
    ⟨p2, p3, p619, p342255449⟩ (by decide +kernel)

theorem p1271272035029 : Nat.Prime 1271272035029 :=
  certified 1271272035029 2 41 [2, 2, 211, 1506246487]
    ⟨p2, p2, p211, p1506246487⟩ (by decide +kernel)

theorem p1271420870327 : Nat.Prime 1271420870327 :=
  certified 1271420870327 5 41 [2, 635710435163]
    ⟨p2, p635710435163⟩ (by decide +kernel)

theorem p1271704683131 : Nat.Prime 1271704683131 :=
  certified 1271704683131 2 41 [2, 5, 7, 9203, 1974053]
    ⟨p2, p5, p7, p9203, p1974053⟩ (by decide +kernel)

theorem p1272326734391 : Nat.Prime 1272326734391 :=
  certified 1272326734391 11 41 [2, 5, 1901, 66929339]
    ⟨p2, p5, p1901, p66929339⟩ (by decide +kernel)

theorem p1272505402709 : Nat.Prime 1272505402709 :=
  certified 1272505402709 2 41 [2, 2, 13781, 23084417]
    ⟨p2, p2, p13781, p23084417⟩ (by decide +kernel)

theorem p1272950318947 : Nat.Prime 1272950318947 :=
  certified 1272950318947 5 41 [2, 3, 73, 2689, 1080803]
    ⟨p2, p3, p73, p2689, p1080803⟩ (by decide +kernel)

theorem p1273361035487 : Nat.Prime 1273361035487 :=
  certified 1273361035487 5 41 [2, 23, 93047, 297503]
    ⟨p2, p23, p93047, p297503⟩ (by decide +kernel)

theorem p1273509992999 : Nat.Prime 1273509992999 :=
  certified 1273509992999 17 41 [2, 636754996499]
    ⟨p2, p636754996499⟩ (by decide +kernel)

theorem p1273519020989 : Nat.Prime 1273519020989 :=
  certified 1273519020989 2 41 [2, 2, 318379755247]
    ⟨p2, p2, p318379755247⟩ (by decide +kernel)

theorem p1273970462113 : Nat.Prime 1273970462113 :=
  certified 1273970462113 5 41 [2, 2, 2, 2, 2, 3, 3, 36277, 121937]
    ⟨p2, p2, p2, p2, p2, p3, p3, p36277, p121937⟩ (by decide +kernel)

theorem p1274119455359 : Nat.Prime 1274119455359 :=
  certified 1274119455359 7 41 [2, 637059727679]
    ⟨p2, p637059727679⟩ (by decide +kernel)

theorem p1274128485503 : Nat.Prime 1274128485503 :=
  certified 1274128485503 5 41 [2, 23, 27698445337]
    ⟨p2, p23, p27698445337⟩ (by decide +kernel)

theorem p1274525844577 : Nat.Prime 1274525844577 :=
  certified 1274525844577 5 41 [2, 2, 2, 2, 2, 3, 37, 1907, 188159]
    ⟨p2, p2, p2, p2, p2, p3, p37, p1907, p188159⟩ (by decide +kernel)

theorem p1274887133879 : Nat.Prime 1274887133879 :=
  certified 1274887133879 7 41 [2, 23, 23, 1204997291]
    ⟨p2, p23, p23, p1204997291⟩ (by decide +kernel)

theorem p1274891650141 : Nat.Prime 1274891650141 :=
  certified 1274891650141 6 41 [2, 2, 3, 5, 73, 291071153]
    ⟨p2, p2, p3, p5, p73, p291071153⟩ (by decide +kernel)

theorem p1275022630507 : Nat.Prime 1275022630507 :=
  certified 1275022630507 5 41 [2, 3, 60041, 3539311]
    ⟨p2, p3, p60041, p3539311⟩ (by decide +kernel)

theorem p1275448852703 : Nat.Prime 1275448852703 :=
  certified 1275448852703 5 41 [2, 637724426351]
    ⟨p2, p637724426351⟩ (by decide +kernel)

theorem p1275469820663 : Nat.Prime 1275469820663 :=
  certified 1275469820663 5 41 [2, 23, 1583, 17515859]
    ⟨p2, p23, p1583, p17515859⟩ (by decide +kernel)

theorem p1275740883167 : Nat.Prime 1275740883167 :=
  certified 1275740883167 5 41 [2, 637870441583]
    ⟨p2, p637870441583⟩ (by decide +kernel)

theorem p1275903534427 : Nat.Prime 1275903534427 :=
  certified 1275903534427 2 41 [2, 3, 212650589071]
    ⟨p2, p3, p212650589071⟩ (by decide +kernel)

theorem p1276039084993 : Nat.Prime 1276039084993 :=
  certified 1276039084993 10 41 [2, 2, 2, 2, 2, 2, 3, 7, 41, 41, 277, 2039]
    ⟨p2, p2, p2, p2, p2, p2, p3, p7, p41, p41, p277, p2039⟩ (by decide +kernel)

theorem p1276287613429 : Nat.Prime 1276287613429 :=
  certified 1276287613429 2 41 [2, 2, 3, 12451, 8542069]
    ⟨p2, p2, p3, p12451, p8542069⟩ (by decide +kernel)

theorem p1276314727003 : Nat.Prime 1276314727003 :=
  certified 1276314727003 2 41 [2, 3, 7, 30388445881]
    ⟨p2, p3, p7, p30388445881⟩ (by decide +kernel)

theorem p1276567801429 : Nat.Prime 1276567801429 :=
  certified 1276567801429 6 41 [2, 2, 3, 106380650119]
    ⟨p2, p2, p3, p106380650119⟩ (by decide +kernel)

theorem p1276988141069 : Nat.Prime 1276988141069 :=
  certified 1276988141069 2 41 [2, 2, 319247035267]
    ⟨p2, p2, p319247035267⟩ (by decide +kernel)

theorem p1277083066507 : Nat.Prime 1277083066507 :=
  certified 1277083066507 2 41 [2, 3, 13, 16372859827]
    ⟨p2, p3, p13, p16372859827⟩ (by decide +kernel)

theorem p1277548701553 : Nat.Prime 1277548701553 :=
  certified 1277548701553 5 41 [2, 2, 2, 2, 3, 3, 3, 3, 3, 449, 731821]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p3, p449, p731821⟩ (by decide +kernel)

theorem p1277575829381 : Nat.Prime 1277575829381 :=
  certified 1277575829381 2 41 [2, 2, 5, 63878791469]
    ⟨p2, p2, p5, p63878791469⟩ (by decide +kernel)

theorem p1277616520469 : Nat.Prime 1277616520469 :=
  certified 1277616520469 2 41 [2, 2, 41, 7790344637]
    ⟨p2, p2, p41, p7790344637⟩ (by decide +kernel)

theorem p1277711468827 : Nat.Prime 1277711468827 :=
  certified 1277711468827 2 41 [2, 3, 13, 33637, 486991]
    ⟨p2, p3, p13, p33637, p486991⟩ (by decide +kernel)

theorem p1277734076159 : Nat.Prime 1277734076159 :=
  certified 1277734076159 7 41 [2, 638867038079]
    ⟨p2, p638867038079⟩ (by decide +kernel)

theorem p1277910419783 : Nat.Prime 1277910419783 :=
  certified 1277910419783 5 41 [2, 38303, 16681597]
    ⟨p2, p38303, p16681597⟩ (by decide +kernel)

theorem p1278226957781 : Nat.Prime 1278226957781 :=
  certified 1278226957781 2 41 [2, 2, 5, 63911347889]
    ⟨p2, p2, p5, p63911347889⟩ (by decide +kernel)

theorem p1278507365519 : Nat.Prime 1278507365519 :=
  certified 1278507365519 13 41 [2, 115861, 5517419]
    ⟨p2, p115861, p5517419⟩ (by decide +kernel)

theorem p1278566161133 : Nat.Prime 1278566161133 :=
  certified 1278566161133 2 41 [2, 2, 13, 24587810791]
    ⟨p2, p2, p13, p24587810791⟩ (by decide +kernel)

theorem p1279000403039 : Nat.Prime 1279000403039 :=
  certified 1279000403039 7 41 [2, 639500201519]
    ⟨p2, p639500201519⟩ (by decide +kernel)

theorem p1279348752887 : Nat.Prime 1279348752887 :=
  certified 1279348752887 5 41 [2, 73, 8762662691]
    ⟨p2, p73, p8762662691⟩ (by decide +kernel)

theorem p1279416618757 : Nat.Prime 1279416618757 :=
  certified 1279416618757 2 41 [2, 2, 3, 3, 35539350521]
    ⟨p2, p2, p3, p3, p35539350521⟩ (by decide +kernel)

theorem p1279733349997 : Nat.Prime 1279733349997 :=
  certified 1279733349997 2 41 [2, 2, 3, 3, 179, 198593009]
    ⟨p2, p2, p3, p3, p179, p198593009⟩ (by decide +kernel)

theorem p1279905306061 : Nat.Prime 1279905306061 :=
  certified 1279905306061 6 41 [2, 2, 3, 5, 229, 233, 399793]
    ⟨p2, p2, p3, p5, p229, p233, p399793⟩ (by decide +kernel)

theorem p1280095376557 : Nat.Prime 1280095376557 :=
  certified 1280095376557 6 41 [2, 2, 3, 103, 1035675871]
    ⟨p2, p2, p3, p103, p1035675871⟩ (by decide +kernel)

theorem p1280113478747 : Nat.Prime 1280113478747 :=
  certified 1280113478747 2 41 [2, 89, 7191648757]
    ⟨p2, p89, p7191648757⟩ (by decide +kernel)

theorem p1280181365347 : Nat.Prime 1280181365347 :=
  certified 1280181365347 2 41 [2, 3, 13, 43753, 375119]
    ⟨p2, p3, p13, p43753, p375119⟩ (by decide +kernel)

theorem p1280271883069 : Nat.Prime 1280271883069 :=
  certified 1280271883069 6 41 [2, 2, 3, 3, 23, 23, 67227047]
    ⟨p2, p2, p3, p3, p23, p23, p67227047⟩ (by decide +kernel)

theorem p1280344299467 : Nat.Prime 1280344299467 :=
  certified 1280344299467 2 41 [2, 1559, 410629987]
    ⟨p2, p1559, p410629987⟩ (by decide +kernel)

theorem p1280356824371 : Nat.Prime 1280356824371 :=
  certified 1280356824371 2 41 [2, 5, 13, 9848898649]
    ⟨p2, p5, p13, p9848898649⟩ (by decide +kernel)

theorem p1280412190823 : Nat.Prime 1280412190823 :=
  certified 1280412190823 5 41 [2, 17, 2729, 13799627]
    ⟨p2, p17, p2729, p13799627⟩ (by decide +kernel)

theorem p1281032357909 : Nat.Prime 1281032357909 :=
  certified 1281032357909 2 41 [2, 2, 433351, 739027]
    ⟨p2, p2, p433351, p739027⟩ (by decide +kernel)

theorem p1281113850707 : Nat.Prime 1281113850707 :=
  certified 1281113850707 2 41 [2, 19, 33713522387]
    ⟨p2, p19, p33713522387⟩ (by decide +kernel)

theorem p1281362872703 : Nat.Prime 1281362872703 :=
  certified 1281362872703 5 41 [2, 11, 58243766941]
    ⟨p2, p11, p58243766941⟩ (by decide +kernel)

theorem p1281444375587 : Nat.Prime 1281444375587 :=
  certified 1281444375587 2 41 [2, 640722187793]
    ⟨p2, p640722187793⟩ (by decide +kernel)

theorem p1281702487127 : Nat.Prime 1281702487127 :=
  certified 1281702487127 5 41 [2, 71, 109, 359, 230663]
    ⟨p2, p71, p109, p359, p230663⟩ (by decide +kernel)

theorem p1281743243819 : Nat.Prime 1281743243819 :=
  certified 1281743243819 2 41 [2, 133439, 4802731]
    ⟨p2, p133439, p4802731⟩ (by decide +kernel)

theorem p1281987797557 : Nat.Prime 1281987797557 :=
  certified 1281987797557 5 41 [2, 2, 3, 106832316463]
    ⟨p2, p2, p3, p106832316463⟩ (by decide +kernel)

theorem p1282526804729 : Nat.Prime 1282526804729 :=
  certified 1282526804729 3 41 [2, 2, 2, 13, 29, 751, 566233]
    ⟨p2, p2, p2, p13, p29, p751, p566233⟩ (by decide +kernel)

theorem p1282789555583 : Nat.Prime 1282789555583 :=
  certified 1282789555583 5 41 [2, 641394777791]
    ⟨p2, p641394777791⟩ (by decide +kernel)

theorem p1282920940537 : Nat.Prime 1282920940537 :=
  certified 1282920940537 5 41 [2, 2, 2, 3, 103, 518980963]
    ⟨p2, p2, p2, p3, p103, p518980963⟩ (by decide +kernel)

theorem p1283056863833 : Nat.Prime 1283056863833 :=
  certified 1283056863833 3 41 [2, 2, 2, 37, 15307, 283181]
    ⟨p2, p2, p2, p37, p15307, p283181⟩ (by decide +kernel)

theorem p1283129358947 : Nat.Prime 1283129358947 :=
  certified 1283129358947 2 41 [2, 641564679473]
    ⟨p2, p641564679473⟩ (by decide +kernel)

theorem p1283641414439 : Nat.Prime 1283641414439 :=
  certified 1283641414439 13 41 [2, 641820707219]
    ⟨p2, p641820707219⟩ (by decide +kernel)

theorem p1284026656123 : Nat.Prime 1284026656123 :=
  certified 1284026656123 2 41 [2, 3, 3, 7, 10190687747]
    ⟨p2, p3, p3, p7, p10190687747⟩ (by decide +kernel)

theorem p1284103710503 : Nat.Prime 1284103710503 :=
  certified 1284103710503 5 41 [2, 1019, 7687, 81967]
    ⟨p2, p1019, p7687, p81967⟩ (by decide +kernel)

theorem p1284230631097 : Nat.Prime 1284230631097 :=
  certified 1284230631097 5 41 [2, 2, 2, 3, 3, 3, 7, 1499, 566617]
    ⟨p2, p2, p2, p3, p3, p3, p7, p1499, p566617⟩ (by decide +kernel)

theorem p1284285027149 : Nat.Prime 1284285027149 :=
  certified 1284285027149 2 41 [2, 2, 12511, 25663117]
    ⟨p2, p2, p12511, p25663117⟩ (by decide +kernel)

theorem p1284375689801 : Nat.Prime 1284375689801 :=
  certified 1284375689801 3 41 [2, 2, 2, 5, 5, 7, 1619, 566653]
    ⟨p2, p2, p2, p5, p5, p7, p1619, p566653⟩ (by decide +kernel)

theorem p1284774643429 : Nat.Prime 1284774643429 :=
  certified 1284774643429 2 41 [2, 2, 3, 68639, 1559821]
    ⟨p2, p2, p3, p68639, p1559821⟩ (by decide +kernel)

theorem p1284824516473 : Nat.Prime 1284824516473 :=
  certified 1284824516473 5 41 [2, 2, 2, 3, 3, 7, 40483, 62971]
    ⟨p2, p2, p2, p3, p3, p7, p40483, p62971⟩ (by decide +kernel)

theorem p1284865323349 : Nat.Prime 1284865323349 :=
  certified 1284865323349 2 41 [2, 2, 3, 148201, 722479]
    ⟨p2, p2, p3, p148201, p722479⟩ (by decide +kernel)

theorem p1285001349239 : Nat.Prime 1285001349239 :=
  certified 1285001349239 11 41 [2, 10067, 63822457]
    ⟨p2, p10067, p63822457⟩ (by decide +kernel)

theorem p1285028555269 : Nat.Prime 1285028555269 :=
  certified 1285028555269 6 41 [2, 2, 3, 29, 58679, 62929]
    ⟨p2, p2, p3, p29, p58679, p62929⟩ (by decide +kernel)

theorem p1285450285727 : Nat.Prime 1285450285727 :=
  certified 1285450285727 5 41 [2, 9421, 68222603]
    ⟨p2, p9421, p68222603⟩ (by decide +kernel)

theorem p1285545524267 : Nat.Prime 1285545524267 :=
  certified 1285545524267 2 41 [2, 642772762133]
    ⟨p2, p642772762133⟩ (by decide +kernel)

theorem p1285835798789 : Nat.Prime 1285835798789 :=
  certified 1285835798789 2 41 [2, 2, 251, 503, 2546149]
    ⟨p2, p2, p251, p503, p2546149⟩ (by decide +kernel)

theorem p1286325709583 : Nat.Prime 1286325709583 :=
  certified 1286325709583 5 41 [2, 50593, 12712487]
    ⟨p2, p50593, p12712487⟩ (by decide +kernel)

theorem p1287183280679 : Nat.Prime 1287183280679 :=
  certified 1287183280679 7 41 [2, 181, 3555754919]
    ⟨p2, p181, p3555754919⟩ (by decide +kernel)

theorem p1287287660507 : Nat.Prime 1287287660507 :=
  certified 1287287660507 2 41 [2, 643643830253]
    ⟨p2, p643643830253⟩ (by decide +kernel)

theorem p1287469200869 : Nat.Prime 1287469200869 :=
  certified 1287469200869 2 41 [2, 2, 17, 79, 239662919]
    ⟨p2, p2, p17, p79, p239662919⟩ (by decide +kernel)

theorem p1287550898197 : Nat.Prime 1287550898197 :=
  certified 1287550898197 2 41 [2, 2, 3, 1187, 90392509]
    ⟨p2, p2, p3, p1187, p90392509⟩ (by decide +kernel)

theorem p1287741535349 : Nat.Prime 1287741535349 :=
  certified 1287741535349 2 41 [2, 2, 321935383837]
    ⟨p2, p2, p321935383837⟩ (by decide +kernel)

theorem p1287796005701 : Nat.Prime 1287796005701 :=
  certified 1287796005701 2 41 [2, 2, 5, 5, 12877960057]
    ⟨p2, p2, p5, p5, p12877960057⟩ (by decide +kernel)

theorem p1287818701987 : Nat.Prime 1287818701987 :=
  certified 1287818701987 2 41 [2, 3, 73, 2940225347]
    ⟨p2, p3, p73, p2940225347⟩ (by decide +kernel)

theorem p1288363473533 : Nat.Prime 1288363473533 :=
  certified 1288363473533 2 41 [2, 2, 857, 375835319]
    ⟨p2, p2, p857, p375835319⟩ (by decide +kernel)

theorem p1288422497567 : Nat.Prime 1288422497567 :=
  certified 1288422497567 5 41 [2, 644211248783]
    ⟨p2, p644211248783⟩ (by decide +kernel)

theorem p1288517846639 : Nat.Prime 1288517846639 :=
  certified 1288517846639 7 41 [2, 11, 73, 563, 1425071]
    ⟨p2, p11, p73, p563, p1425071⟩ (by decide +kernel)

theorem p1288585955257 : Nat.Prime 1288585955257 :=
  certified 1288585955257 5 41 [2, 2, 2, 3, 53, 10709, 94597]
    ⟨p2, p2, p2, p3, p53, p10709, p94597⟩ (by decide +kernel)

theorem p1288744881989 : Nat.Prime 1288744881989 :=
  certified 1288744881989 2 41 [2, 2, 31, 10393103887]
    ⟨p2, p2, p31, p10393103887⟩ (by decide +kernel)

theorem p1288785750997 : Nat.Prime 1288785750997 :=
  certified 1288785750997 5 41 [2, 2, 3, 108007, 994369]
    ⟨p2, p2, p3, p108007, p994369⟩ (by decide +kernel)

theorem p1288885654669 : Nat.Prime 1288885654669 :=
  certified 1288885654669 6 41 [2, 2, 3, 107, 1003805027]
    ⟨p2, p2, p3, p107, p1003805027⟩ (by decide +kernel)

theorem p1288967396903 : Nat.Prime 1288967396903 :=
  certified 1288967396903 5 41 [2, 644483698451]
    ⟨p2, p644483698451⟩ (by decide +kernel)

theorem p1289248973399 : Nat.Prime 1289248973399 :=
  certified 1289248973399 7 41 [2, 644624486699]
    ⟨p2, p644624486699⟩ (by decide +kernel)

theorem p1289616885743 : Nat.Prime 1289616885743 :=
  certified 1289616885743 5 41 [2, 61, 10570630211]
    ⟨p2, p61, p10570630211⟩ (by decide +kernel)

theorem p1289989393709 : Nat.Prime 1289989393709 :=
  certified 1289989393709 2 41 [2, 2, 59, 1277, 4280389]
    ⟨p2, p2, p59, p1277, p4280389⟩ (by decide +kernel)

theorem p1290148407397 : Nat.Prime 1290148407397 :=
  certified 1290148407397 2 41 [2, 2, 3, 3, 3, 3, 17, 234231737]
    ⟨p2, p2, p3, p3, p3, p3, p17, p234231737⟩ (by decide +kernel)

theorem p1290221102189 : Nat.Prime 1290221102189 :=
  certified 1290221102189 2 41 [2, 2, 322555275547]
    ⟨p2, p2, p322555275547⟩ (by decide +kernel)

theorem p1290311974537 : Nat.Prime 1290311974537 :=
  certified 1290311974537 5 41 [2, 2, 2, 3, 13, 23, 12347, 14563]
    ⟨p2, p2, p2, p3, p13, p23, p12347, p14563⟩ (by decide +kernel)

theorem p1290761837593 : Nat.Prime 1290761837593 :=
  certified 1290761837593 5 41 [2, 2, 2, 3, 31, 31, 227, 246539]
    ⟨p2, p2, p2, p3, p31, p31, p227, p246539⟩ (by decide +kernel)

theorem p1291266322909 : Nat.Prime 1291266322909 :=
  certified 1291266322909 6 41 [2, 2, 3, 17, 199, 31807723]
    ⟨p2, p2, p3, p17, p199, p31807723⟩ (by decide +kernel)

theorem p1291366322509 : Nat.Prime 1291366322509 :=
  certified 1291366322509 2 41 [2, 2, 3, 727, 148024567]
    ⟨p2, p2, p3, p727, p148024567⟩ (by decide +kernel)

theorem p1291880018827 : Nat.Prime 1291880018827 :=
  certified 1291880018827 2 41 [2, 3, 3, 71771112157]
    ⟨p2, p3, p3, p71771112157⟩ (by decide +kernel)

theorem p1291898204687 : Nat.Prime 1291898204687 :=
  certified 1291898204687 5 41 [2, 191, 3381932473]
    ⟨p2, p191, p3381932473⟩ (by decide +kernel)

theorem p1292071527833 : Nat.Prime 1292071527833 :=
  certified 1292071527833 3 41 [2, 2, 2, 8971, 18003449]
    ⟨p2, p2, p2, p8971, p18003449⟩ (by decide +kernel)

theorem p1292239212227 : Nat.Prime 1292239212227 :=
  certified 1292239212227 2 41 [2, 646119606113]
    ⟨p2, p646119606113⟩ (by decide +kernel)

theorem p1292389269881 : Nat.Prime 1292389269881 :=
  certified 1292389269881 3 41 [2, 2, 2, 5, 47, 6047, 113683]
    ⟨p2, p2, p2, p5, p47, p6047, p113683⟩ (by decide +kernel)

theorem p1292630289553 : Nat.Prime 1292630289553 :=
  certified 1292630289553 13 41 [2, 2, 2, 2, 3, 3, 7, 17, 17, 281, 15791]
    ⟨p2, p2, p2, p2, p3, p3, p7, p17, p17, p281, p15791⟩ (by decide +kernel)

theorem p1293230663147 : Nat.Prime 1293230663147 :=
  certified 1293230663147 2 41 [2, 31, 20858559083]
    ⟨p2, p31, p20858559083⟩ (by decide +kernel)

theorem p1293289798439 : Nat.Prime 1293289798439 :=
  certified 1293289798439 7 41 [2, 11, 1439, 5413, 7547]
    ⟨p2, p11, p1439, p5413, p7547⟩ (by decide +kernel)

theorem p1294026826823 : Nat.Prime 1294026826823 :=
  certified 1294026826823 5 41 [2, 29, 105137, 212207]
    ⟨p2, p29, p105137, p212207⟩ (by decide +kernel)

theorem p1294841443919 : Nat.Prime 1294841443919 :=
  certified 1294841443919 7 41 [2, 11, 11, 109, 49087931]
    ⟨p2, p11, p11, p109, p49087931⟩ (by decide +kernel)

theorem p1294900615907 : Nat.Prime 1294900615907 :=
  certified 1294900615907 2 41 [2, 131, 4942368763]
    ⟨p2, p131, p4942368763⟩ (by decide +kernel)

theorem p1295182839677 : Nat.Prime 1295182839677 :=
  certified 1295182839677 2 41 [2, 2, 11, 29435973629]
    ⟨p2, p2, p11, p29435973629⟩ (by decide +kernel)

theorem p1295310305687 : Nat.Prime 1295310305687 :=
  certified 1295310305687 5 41 [2, 47, 383, 35978843]
    ⟨p2, p47, p383, p35978843⟩ (by decide +kernel)

theorem p1295460541481 : Nat.Prime 1295460541481 :=
  certified 1295460541481 3 41 [2, 2, 2, 5, 7, 56909, 81299]
    ⟨p2, p2, p2, p5, p7, p56909, p81299⟩ (by decide +kernel)

theorem p1295938622269 : Nat.Prime 1295938622269 :=
  certified 1295938622269 6 41 [2, 2, 3, 3, 101, 356418763]
    ⟨p2, p2, p3, p3, p101, p356418763⟩ (by decide +kernel)

theorem p1296016034251 : Nat.Prime 1296016034251 :=
  certified 1296016034251 11 41 [2, 3, 5, 5, 5, 7, 246860197]
    ⟨p2, p3, p5, p5, p5, p7, p246860197⟩ (by decide +kernel)

theorem p1296047910097 : Nat.Prime 1296047910097 :=
  certified 1296047910097 5 41 [2, 2, 2, 2, 3, 3, 3, 43, 69770021]
    ⟨p2, p2, p2, p2, p3, p3, p3, p43, p69770021⟩ (by decide +kernel)

theorem p1296494217757 : Nat.Prime 1296494217757 :=
  certified 1296494217757 5 41 [2, 2, 3, 3, 29, 53, 23431183]
    ⟨p2, p2, p3, p3, p29, p53, p23431183⟩ (by decide +kernel)

theorem p1296589865029 : Nat.Prime 1296589865029 :=
  certified 1296589865029 2 41 [2, 2, 3, 1153, 93711323]
    ⟨p2, p2, p3, p1153, p93711323⟩ (by decide +kernel)

theorem p1296594419717 : Nat.Prime 1296594419717 :=
  certified 1296594419717 2 41 [2, 2, 19, 29, 588291479]
    ⟨p2, p2, p19, p29, p588291479⟩ (by decide +kernel)

theorem p1296767505037 : Nat.Prime 1296767505037 :=
  certified 1296767505037 2 41 [2, 2, 3, 19423, 5563711]
    ⟨p2, p2, p3, p19423, p5563711⟩ (by decide +kernel)

theorem p1296813055651 : Nat.Prime 1296813055651 :=
  certified 1296813055651 3 41 [2, 3, 5, 5, 7, 191, 6466283]
    ⟨p2, p3, p5, p5, p7, p191, p6466283⟩ (by decide +kernel)

theorem p1296908271959 : Nat.Prime 1296908271959 :=
  certified 1296908271959 11 41 [2, 13, 163, 306018941]
    ⟨p2, p13, p163, p306018941⟩ (by decide +kernel)

theorem p1297018043669 : Nat.Prime 1297018043669 :=
  certified 1297018043669 2 41 [2, 2, 151, 2147380867]
    ⟨p2, p2, p151, p2147380867⟩ (by decide +kernel)

theorem p1297095487789 : Nat.Prime 1297095487789 :=
  certified 1297095487789 2 41 [2, 2, 3, 108091290649]
    ⟨p2, p2, p3, p108091290649⟩ (by decide +kernel)

theorem p1297642216727 : Nat.Prime 1297642216727 :=
  certified 1297642216727 5 41 [2, 31, 137, 173, 883073]
    ⟨p2, p31, p137, p173, p883073⟩ (by decide +kernel)

theorem p1297933854359 : Nat.Prime 1297933854359 :=
  certified 1297933854359 7 41 [2, 131, 1439, 3442631]
    ⟨p2, p131, p1439, p3442631⟩ (by decide +kernel)

theorem p1298216408227 : Nat.Prime 1298216408227 :=
  certified 1298216408227 2 41 [2, 3, 23, 1283, 7332319]
    ⟨p2, p3, p23, p1283, p7332319⟩ (by decide +kernel)

theorem p1298284769893 : Nat.Prime 1298284769893 :=
  certified 1298284769893 2 41 [2, 2, 3, 11, 9835490681]
    ⟨p2, p2, p3, p11, p9835490681⟩ (by decide +kernel)

theorem p1298549132351 : Nat.Prime 1298549132351 :=
  certified 1298549132351 7 41 [2, 5, 5, 613, 757, 55967]
    ⟨p2, p5, p5, p613, p757, p55967⟩ (by decide +kernel)

theorem p1298845429549 : Nat.Prime 1298845429549 :=
  certified 1298845429549 2 41 [2, 2, 3, 108237119129]
    ⟨p2, p2, p3, p108237119129⟩ (by decide +kernel)

theorem p1299082491527 : Nat.Prime 1299082491527 :=
  certified 1299082491527 5 41 [2, 59, 27143, 405599]
    ⟨p2, p59, p27143, p405599⟩ (by decide +kernel)

theorem p1299283099313 : Nat.Prime 1299283099313 :=
  certified 1299283099313 3 41 [2, 2, 2, 2, 11, 193, 2953, 12953]
    ⟨p2, p2, p2, p2, p11, p193, p2953, p12953⟩ (by decide +kernel)

theorem p1299410766793 : Nat.Prime 1299410766793 :=
  certified 1299410766793 5 41 [2, 2, 2, 3, 3, 3, 3, 2005263529]
    ⟨p2, p2, p2, p3, p3, p3, p3, p2005263529⟩ (by decide +kernel)

theorem p1299807488269 : Nat.Prime 1299807488269 :=
  certified 1299807488269 2 41 [2, 2, 3, 3, 3, 3, 4011751507]
    ⟨p2, p2, p3, p3, p3, p3, p4011751507⟩ (by decide +kernel)

theorem p1300176903997 : Nat.Prime 1300176903997 :=
  certified 1300176903997 5 41 [2, 2, 3, 3, 3, 3, 4012891679]
    ⟨p2, p2, p3, p3, p3, p3, p4012891679⟩ (by decide +kernel)

theorem p1300327421737 : Nat.Prime 1300327421737 :=
  certified 1300327421737 5 41 [2, 2, 2, 3, 7, 47, 1733, 95027]
    ⟨p2, p2, p2, p3, p7, p47, p1733, p95027⟩ (by decide +kernel)

theorem p1300395806819 : Nat.Prime 1300395806819 :=
  certified 1300395806819 2 41 [2, 41, 2803, 5657683]
    ⟨p2, p41, p2803, p5657683⟩ (by decide +kernel)

theorem p1300623921581 : Nat.Prime 1300623921581 :=
  certified 1300623921581 2 41 [2, 2, 5, 65031196079]
    ⟨p2, p2, p5, p65031196079⟩ (by decide +kernel)

theorem p1300915892921 : Nat.Prime 1300915892921 :=
  certified 1300915892921 3 41 [2, 2, 2, 5, 7, 383, 1489, 8147]
    ⟨p2, p2, p2, p5, p7, p383, p1489, p8147⟩ (by decide +kernel)

theorem p1301144018303 : Nat.Prime 1301144018303 :=
  certified 1301144018303 5 41 [2, 650572009151]
    ⟨p2, p650572009151⟩ (by decide +kernel)

theorem p1301655091747 : Nat.Prime 1301655091747 :=
  certified 1301655091747 2 41 [2, 3, 239, 907709269]
    ⟨p2, p3, p239, p907709269⟩ (by decide +kernel)

theorem p1301677909867 : Nat.Prime 1301677909867 :=
  certified 1301677909867 11 41 [2, 3, 3, 3, 47, 512875457]
    ⟨p2, p3, p3, p3, p47, p512875457⟩ (by decide +kernel)

theorem p1301682473557 : Nat.Prime 1301682473557 :=
  certified 1301682473557 14 41 [2, 2, 3, 17, 17, 181, 2073707]
    ⟨p2, p2, p3, p17, p17, p181, p2073707⟩ (by decide +kernel)

theorem p1301718982547 : Nat.Prime 1301718982547 :=
  certified 1301718982547 5 41 [2, 23, 1321, 21421831]
    ⟨p2, p23, p1321, p21421831⟩ (by decide +kernel)

theorem p1301901538061 : Nat.Prime 1301901538061 :=
  certified 1301901538061 2 41 [2, 2, 5, 65095076903]
    ⟨p2, p2, p5, p65095076903⟩ (by decide +kernel)

theorem p1301951738951 : Nat.Prime 1301951738951 :=
  certified 1301951738951 13 41 [2, 5, 5, 29, 53, 199, 85133]
    ⟨p2, p5, p5, p29, p53, p199, p85133⟩ (by decide +kernel)

theorem p1301969999501 : Nat.Prime 1301969999501 :=
  certified 1301969999501 3 41 [2, 2, 5, 5, 5, 2603939999]
    ⟨p2, p2, p5, p5, p5, p2603939999⟩ (by decide +kernel)

theorem p1302020205709 : Nat.Prime 1302020205709 :=
  certified 1302020205709 2 41 [2, 2, 3, 127, 854343967]
    ⟨p2, p2, p3, p127, p854343967⟩ (by decide +kernel)

theorem p1302102363347 : Nat.Prime 1302102363347 :=
  certified 1302102363347 2 41 [2, 19, 727, 47133221]
    ⟨p2, p19, p727, p47133221⟩ (by decide +kernel)

theorem p1302116056421 : Nat.Prime 1302116056421 :=
  certified 1302116056421 2 41 [2, 2, 5, 15377, 4233973]
    ⟨p2, p2, p5, p15377, p4233973⟩ (by decide +kernel)

theorem p1302271251221 : Nat.Prime 1302271251221 :=
  certified 1302271251221 2 41 [2, 2, 5, 4409, 14768329]
    ⟨p2, p2, p5, p4409, p14768329⟩ (by decide +kernel)

theorem p1302732325117 : Nat.Prime 1302732325117 :=
  certified 1302732325117 2 41 [2, 2, 3, 3, 599, 60412369]
    ⟨p2, p2, p3, p3, p599, p60412369⟩ (by decide +kernel)

theorem p1303243710397 : Nat.Prime 1303243710397 :=
  certified 1303243710397 2 41 [2, 2, 3, 108603642533]
    ⟨p2, p2, p3, p108603642533⟩ (by decide +kernel)

theorem p1303791734543 : Nat.Prime 1303791734543 :=
  certified 1303791734543 5 41 [2, 11, 11, 23, 234242137]
    ⟨p2, p11, p11, p23, p234242137⟩ (by decide +kernel)

theorem p1303869380621 : Nat.Prime 1303869380621 :=
  certified 1303869380621 2 41 [2, 2, 5, 17, 3834909943]
    ⟨p2, p2, p5, p17, p3834909943⟩ (by decide +kernel)

theorem p1304079493349 : Nat.Prime 1304079493349 :=
  certified 1304079493349 2 41 [2, 2, 326019873337]
    ⟨p2, p2, p326019873337⟩ (by decide +kernel)

theorem p1304353578863 : Nat.Prime 1304353578863 :=
  certified 1304353578863 5 41 [2, 3851, 169352581]
    ⟨p2, p3851, p169352581⟩ (by decide +kernel)

theorem p1304554593239 : Nat.Prime 1304554593239 :=
  certified 1304554593239 7 41 [2, 13, 50175176663]
    ⟨p2, p13, p50175176663⟩ (by decide +kernel)

theorem p1304719071037 : Nat.Prime 1304719071037 :=
  certified 1304719071037 2 41 [2, 2, 3, 23, 4111, 1149901]
    ⟨p2, p2, p3, p23, p4111, p1149901⟩ (by decide +kernel)

theorem p1304979515387 : Nat.Prime 1304979515387 :=
  certified 1304979515387 2 41 [2, 29, 271, 83024527]
    ⟨p2, p29, p271, p83024527⟩ (by decide +kernel)

theorem p1305395366519 : Nat.Prime 1305395366519 :=
  certified 1305395366519 17 41 [2, 37441, 17432699]
    ⟨p2, p37441, p17432699⟩ (by decide +kernel)

theorem p1305779286863 : Nat.Prime 1305779286863 :=
  certified 1305779286863 5 41 [2, 17, 38405273143]
    ⟨p2, p17, p38405273143⟩ (by decide +kernel)

theorem p1306039837987 : Nat.Prime 1306039837987 :=
  certified 1306039837987 2 41 [2, 3, 3, 13, 23, 242668123]
    ⟨p2, p3, p3, p13, p23, p242668123⟩ (by decide +kernel)

theorem p1306135836589 : Nat.Prime 1306135836589 :=
  certified 1306135836589 2 41 [2, 2, 3, 11, 9894968459]
    ⟨p2, p2, p3, p11, p9894968459⟩ (by decide +kernel)

theorem p1306588449713 : Nat.Prime 1306588449713 :=
  certified 1306588449713 11 41 [2, 2, 2, 2, 7, 13, 29, 379, 81647]
    ⟨p2, p2, p2, p2, p7, p13, p29, p379, p81647⟩ (by decide +kernel)

theorem p1306611310871 : Nat.Prime 1306611310871 :=
  certified 1306611310871 22 41 [2, 5, 179, 15031, 48563]
    ⟨p2, p5, p179, p15031, p48563⟩ (by decide +kernel)

theorem p1306945109087 : Nat.Prime 1306945109087 :=
  certified 1306945109087 5 41 [2, 601, 1087308743]
    ⟨p2, p601, p1087308743⟩ (by decide +kernel)

theorem p1306995411077 : Nat.Prime 1306995411077 :=
  certified 1306995411077 2 41 [2, 2, 139, 2350711171]
    ⟨p2, p2, p139, p2350711171⟩ (by decide +kernel)

theorem p1307750398499 : Nat.Prime 1307750398499 :=
  certified 1307750398499 2 41 [2, 19, 599, 57453229]
    ⟨p2, p19, p599, p57453229⟩ (by decide +kernel)

theorem p1307960482901 : Nat.Prime 1307960482901 :=
  certified 1307960482901 2 41 [2, 2, 5, 5, 167, 78320987]
    ⟨p2, p2, p5, p5, p167, p78320987⟩ (by decide +kernel)

theorem p1308001647119 : Nat.Prime 1308001647119 :=
  certified 1308001647119 13 41 [2, 41, 123091, 129589]
    ⟨p2, p41, p123091, p129589⟩ (by decide +kernel)

theorem p1308042827797 : Nat.Prime 1308042827797 :=
  certified 1308042827797 2 41 [2, 2, 3, 9437, 11550659]
    ⟨p2, p2, p3, p9437, p11550659⟩ (by decide +kernel)

theorem p1308683376433 : Nat.Prime 1308683376433 :=
  certified 1308683376433 5 41 [2, 2, 2, 2, 3, 3, 1987, 4573769]
    ⟨p2, p2, p2, p2, p3, p3, p1987, p4573769⟩ (by decide +kernel)

theorem p1308738287981 : Nat.Prime 1308738287981 :=
  certified 1308738287981 7 41 [2, 2, 5, 151, 499, 868451]
    ⟨p2, p2, p5, p151, p499, p868451⟩ (by decide +kernel)

theorem p1308779472359 : Nat.Prime 1308779472359 :=
  certified 1308779472359 7 41 [2, 3373, 194008223]
    ⟨p2, p3373, p194008223⟩ (by decide +kernel)

theorem p1309292042987 : Nat.Prime 1309292042987 :=
  certified 1309292042987 2 41 [2, 654646021493]
    ⟨p2, p654646021493⟩ (by decide +kernel)

theorem p1309424778413 : Nat.Prime 1309424778413 :=
  certified 1309424778413 2 41 [2, 2, 37, 8847464719]
    ⟨p2, p2, p37, p8847464719⟩ (by decide +kernel)

theorem p1309520901587 : Nat.Prime 1309520901587 :=
  certified 1309520901587 2 41 [2, 4919, 133108447]
    ⟨p2, p4919, p133108447⟩ (by decide +kernel)

theorem p1309635338353 : Nat.Prime 1309635338353 :=
  certified 1309635338353 5 41 [2, 2, 2, 2, 3, 11, 503, 4931153]
    ⟨p2, p2, p2, p2, p3, p11, p503, p4931153⟩ (by decide +kernel)

theorem p1309690269869 : Nat.Prime 1309690269869 :=
  certified 1309690269869 2 41 [2, 2, 327422567467]
    ⟨p2, p2, p327422567467⟩ (by decide +kernel)

theorem p1309740624677 : Nat.Prime 1309740624677 :=
  certified 1309740624677 2 41 [2, 2, 11, 29766832379]
    ⟨p2, p2, p11, p29766832379⟩ (by decide +kernel)

theorem p1309905429101 : Nat.Prime 1309905429101 :=
  certified 1309905429101 3 41 [2, 2, 5, 5, 67, 195508273]
    ⟨p2, p2, p5, p5, p67, p195508273⟩ (by decide +kernel)

theorem p1310294591377 : Nat.Prime 1310294591377 :=
  certified 1310294591377 10 41 [2, 2, 2, 2, 3, 101, 270275287]
    ⟨p2, p2, p2, p2, p3, p101, p270275287⟩ (by decide +kernel)

theorem p1310390746667 : Nat.Prime 1310390746667 :=
  certified 1310390746667 2 41 [2, 7187, 91163959]
    ⟨p2, p7187, p91163959⟩ (by decide +kernel)

theorem p1310528116993 : Nat.Prime 1310528116993 :=
  certified 1310528116993 5 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1706416819]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p1706416819⟩ (by decide +kernel)

theorem p1310651756473 : Nat.Prime 1310651756473 :=
  certified 1310651756473 7 41 [2, 2, 2, 3, 53, 2663, 386927]
    ⟨p2, p2, p2, p3, p53, p2663, p386927⟩ (by decide +kernel)

theorem p1310981490349 : Nat.Prime 1310981490349 :=
  certified 1310981490349 7 41 [2, 2, 3, 43, 2540661803]
    ⟨p2, p2, p3, p43, p2540661803⟩ (by decide +kernel)

theorem p1311421199867 : Nat.Prime 1311421199867 :=
  certified 1311421199867 2 41 [2, 19, 19, 1816372853]
    ⟨p2, p19, p19, p1816372853⟩ (by decide +kernel)

theorem p1311462426259 : Nat.Prime 1311462426259 :=
  certified 1311462426259 3 41 [2, 3, 3, 3, 24286341227]
    ⟨p2, p3, p3, p3, p24286341227⟩ (by decide +kernel)

theorem p1311544881503 : Nat.Prime 1311544881503 :=
  certified 1311544881503 5 41 [2, 145777, 4498463]
    ⟨p2, p145777, p4498463⟩ (by decide +kernel)

theorem p1311641082359 : Nat.Prime 1311641082359 :=
  certified 1311641082359 11 41 [2, 23, 97, 293958109]
    ⟨p2, p23, p97, p293958109⟩ (by decide +kernel)

theorem p1311696055837 : Nat.Prime 1311696055837 :=
  certified 1311696055837 2 41 [2, 2, 3, 3, 157, 232076443]
    ⟨p2, p2, p3, p3, p157, p232076443⟩ (by decide +kernel)

theorem p1311709799357 : Nat.Prime 1311709799357 :=
  certified 1311709799357 3 41 [2, 2, 11, 421, 70811369]
    ⟨p2, p2, p11, p421, p70811369⟩ (by decide +kernel)

theorem p1312681192717 : Nat.Prime 1312681192717 :=
  certified 1312681192717 5 41 [2, 2, 3, 17, 6434711729]
    ⟨p2, p2, p3, p17, p6434711729⟩ (by decide +kernel)

theorem p1312956148969 : Nat.Prime 1312956148969 :=
  certified 1312956148969 14 41 [2, 2, 2, 3, 3, 18235502069]
    ⟨p2, p2, p2, p3, p3, p18235502069⟩ (by decide +kernel)

theorem p1313079934589 : Nat.Prime 1313079934589 :=
  certified 1313079934589 2 41 [2, 2, 41, 8006584967]
    ⟨p2, p2, p41, p8006584967⟩ (by decide +kernel)

theorem p1313277036277 : Nat.Prime 1313277036277 :=
  certified 1313277036277 2 41 [2, 2, 3, 29, 29, 130130503]
    ⟨p2, p2, p3, p29, p29, p130130503⟩ (by decide +kernel)

theorem p1313400805307 : Nat.Prime 1313400805307 :=
  certified 1313400805307 2 41 [2, 19, 34563179087]
    ⟨p2, p19, p34563179087⟩ (by decide +kernel)

theorem p1313524580219 : Nat.Prime 1313524580219 :=
  certified 1313524580219 6 41 [2, 29, 47, 481850543]
    ⟨p2, p29, p47, p481850543⟩ (by decide +kernel)

theorem p1313960130941 : Nat.Prime 1313960130941 :=
  certified 1313960130941 3 41 [2, 2, 5, 193, 6317, 53887]
    ⟨p2, p2, p5, p193, p6317, p53887⟩ (by decide +kernel)

theorem p1314111444397 : Nat.Prime 1314111444397 :=
  certified 1314111444397 2 41 [2, 2, 3, 109509287033]
    ⟨p2, p2, p3, p109509287033⟩ (by decide +kernel)

theorem p1314441613019 : Nat.Prime 1314441613019 :=
  certified 1314441613019 2 41 [2, 4987, 131786807]
    ⟨p2, p4987, p131786807⟩ (by decide +kernel)

theorem p1314528747839 : Nat.Prime 1314528747839 :=
  certified 1314528747839 13 41 [2, 657264373919]
    ⟨p2, p657264373919⟩ (by decide +kernel)

theorem p1314927770197 : Nat.Prime 1314927770197 :=
  certified 1314927770197 2 41 [2, 2, 3, 727, 150725329]
    ⟨p2, p2, p3, p727, p150725329⟩ (by decide +kernel)

theorem p1314982812527 : Nat.Prime 1314982812527 :=
  certified 1314982812527 5 41 [2, 23, 167, 171177143]
    ⟨p2, p23, p167, p171177143⟩ (by decide +kernel)

theorem p1315106661959 : Nat.Prime 1315106661959 :=
  certified 1315106661959 17 41 [2, 657553330979]
    ⟨p2, p657553330979⟩ (by decide +kernel)

theorem p1315143359183 : Nat.Prime 1315143359183 :=
  certified 1315143359183 5 41 [2, 6637, 99076643]
    ⟨p2, p6637, p99076643⟩ (by decide +kernel)

theorem p1315202993309 : Nat.Prime 1315202993309 :=
  certified 1315202993309 2 41 [2, 2, 41, 8019530447]
    ⟨p2, p2, p41, p8019530447⟩ (by decide +kernel)

theorem p1315308503149 : Nat.Prime 1315308503149 :=
  certified 1315308503149 2 41 [2, 2, 3, 439, 249678911]
    ⟨p2, p2, p3, p439, p249678911⟩ (by decide +kernel)

theorem p1315629646061 : Nat.Prime 1315629646061 :=
  certified 1315629646061 2 41 [2, 2, 5, 17, 3869498959]
    ⟨p2, p2, p5, p17, p3869498959⟩ (by decide +kernel)

theorem p1315707643837 : Nat.Prime 1315707643837 :=
  certified 1315707643837 2 41 [2, 2, 3, 3, 50417, 724903]
    ⟨p2, p2, p3, p3, p50417, p724903⟩ (by decide +kernel)

theorem p1315762702487 : Nat.Prime 1315762702487 :=
  certified 1315762702487 5 41 [2, 59, 109, 239, 428027]
    ⟨p2, p59, p109, p239, p428027⟩ (by decide +kernel)

theorem p1315836115793 : Nat.Prime 1315836115793 :=
  certified 1315836115793 3 41 [2, 2, 2, 2, 11, 23, 2267, 143387]
    ⟨p2, p2, p2, p2, p11, p23, p2267, p143387⟩ (by decide +kernel)

theorem p1315877411627 : Nat.Prime 1315877411627 :=
  certified 1315877411627 2 41 [2, 22123, 29740031]
    ⟨p2, p22123, p29740031⟩ (by decide +kernel)

theorem p1316038012957 : Nat.Prime 1316038012957 :=
  certified 1316038012957 2 41 [2, 2, 3, 3, 3, 3, 3, 3, 451316191]
    ⟨p2, p2, p3, p3, p3, p3, p3, p3, p451316191⟩ (by decide +kernel)

theorem p1316180267957 : Nat.Prime 1316180267957 :=
  certified 1316180267957 2 41 [2, 2, 329045066989]
    ⟨p2, p2, p329045066989⟩ (by decide +kernel)

theorem p1316368423541 : Nat.Prime 1316368423541 :=
  certified 1316368423541 2 41 [2, 2, 5, 193, 341028089]
    ⟨p2, p2, p5, p193, p341028089⟩ (by decide +kernel)

theorem p1316772314971 : Nat.Prime 1316772314971 :=
  certified 1316772314971 10 41 [2, 3, 5, 7, 59, 106277023]
    ⟨p2, p3, p5, p7, p59, p106277023⟩ (by decide +kernel)

theorem p1317681297407 : Nat.Prime 1317681297407 :=
  certified 1317681297407 5 41 [2, 37, 83, 1439, 149087]
    ⟨p2, p37, p83, p1439, p149087⟩ (by decide +kernel)

theorem p1318131313739 : Nat.Prime 1318131313739 :=
  certified 1318131313739 6 41 [2, 19, 29, 53, 22568423]
    ⟨p2, p19, p29, p53, p22568423⟩ (by decide +kernel)

theorem p1318287459649 : Nat.Prime 1318287459649 :=
  certified 1318287459649 7 41 [2, 2, 2, 2, 2, 2, 3, 6866080519]
    ⟨p2, p2, p2, p2, p2, p2, p3, p6866080519⟩ (by decide +kernel)

theorem p1319114269709 : Nat.Prime 1319114269709 :=
  certified 1319114269709 2 41 [2, 2, 329778567427]
    ⟨p2, p2, p329778567427⟩ (by decide +kernel)

theorem p1319330201639 : Nat.Prime 1319330201639 :=
  certified 1319330201639 7 41 [2, 47, 14035427677]
    ⟨p2, p47, p14035427677⟩ (by decide +kernel)

theorem p1320148146517 : Nat.Prime 1320148146517 :=
  certified 1320148146517 2 41 [2, 2, 3, 199, 607, 910751]
    ⟨p2, p2, p3, p199, p607, p910751⟩ (by decide +kernel)

theorem p1320175722101 : Nat.Prime 1320175722101 :=
  certified 1320175722101 2 41 [2, 2, 5, 5, 7727, 1708523]
    ⟨p2, p2, p5, p5, p7727, p1708523⟩ (by decide +kernel)

theorem p1320217085879 : Nat.Prime 1320217085879 :=
  certified 1320217085879 29 41 [2, 79, 8355804341]
    ⟨p2, p79, p8355804341⟩ (by decide +kernel)

theorem p1320240066227 : Nat.Prime 1320240066227 :=
  certified 1320240066227 2 41 [2, 83, 503, 15811637]
    ⟨p2, p83, p503, p15811637⟩ (by decide +kernel)

theorem p1320561810587 : Nat.Prime 1320561810587 :=
  certified 1320561810587 2 41 [2, 660280905293]
    ⟨p2, p660280905293⟩ (by decide +kernel)

theorem p1320708906169 : Nat.Prime 1320708906169 :=
  certified 1320708906169 17 41 [2, 2, 2, 3, 83, 89, 7449511]
    ⟨p2, p2, p2, p3, p83, p89, p7449511⟩ (by decide +kernel)

theorem p1320736488277 : Nat.Prime 1320736488277 :=
  certified 1320736488277 2 41 [2, 2, 3, 110061374023]
    ⟨p2, p2, p3, p110061374023⟩ (by decide +kernel)

theorem p1320851414081 : Nat.Prime 1320851414081 :=
  certified 1320851414081 3 41 [2, 2, 2, 2, 2, 2, 5, 11, 653, 574643]
    ⟨p2, p2, p2, p2, p2, p2, p5, p11, p653, p574643⟩ (by decide +kernel)

theorem p1320906580187 : Nat.Prime 1320906580187 :=
  certified 1320906580187 2 41 [2, 660453290093]
    ⟨p2, p660453290093⟩ (by decide +kernel)

theorem p1321320363157 : Nat.Prime 1321320363157 :=
  certified 1321320363157 2 41 [2, 2, 3, 3, 3, 3, 4078149269]
    ⟨p2, p2, p3, p3, p3, p3, p4078149269⟩ (by decide +kernel)

theorem p1321623845099 : Nat.Prime 1321623845099 :=
  certified 1321623845099 2 41 [2, 19, 34779574871]
    ⟨p2, p19, p34779574871⟩ (by decide +kernel)

theorem p1321720414919 : Nat.Prime 1321720414919 :=
  certified 1321720414919 7 41 [2, 76837, 8600807]
    ⟨p2, p76837, p8600807⟩ (by decide +kernel)

theorem p1321922762999 : Nat.Prime 1321922762999 :=
  certified 1321922762999 11 41 [2, 47, 131, 107351207]
    ⟨p2, p47, p131, p107351207⟩ (by decide +kernel)

theorem p1321991748821 : Nat.Prime 1321991748821 :=
  certified 1321991748821 2 41 [2, 2, 5, 66099587441]
    ⟨p2, p2, p5, p66099587441⟩ (by decide +kernel)

theorem p1322226314159 : Nat.Prime 1322226314159 :=
  certified 1322226314159 7 41 [2, 661113157079]
    ⟨p2, p661113157079⟩ (by decide +kernel)

theorem p1322460900287 : Nat.Prime 1322460900287 :=
  certified 1322460900287 5 41 [2, 661230450143]
    ⟨p2, p661230450143⟩ (by decide +kernel)

theorem p1323072761761 : Nat.Prime 1323072761761 :=
  certified 1323072761761 19 41 [2, 2, 2, 2, 2, 3, 3, 3, 5, 41, 7469923]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p5, p41, p7469923⟩ (by decide +kernel)

theorem p1323192390547 : Nat.Prime 1323192390547 :=
  certified 1323192390547 2 41 [2, 3, 13, 193, 87896399]
    ⟨p2, p3, p13, p193, p87896399⟩ (by decide +kernel)

theorem p1323195196751 : Nat.Prime 1323195196751 :=
  certified 1323195196751 7 41 [2, 5, 5, 5, 7, 107, 7066463]
    ⟨p2, p5, p5, p5, p7, p107, p7066463⟩ (by decide +kernel)

theorem p1323307423199 : Nat.Prime 1323307423199 :=
  certified 1323307423199 11 41 [2, 661653711599]
    ⟨p2, p661653711599⟩ (by decide +kernel)

theorem p1323335031589 : Nat.Prime 1323335031589 :=
  certified 1323335031589 6 41 [2, 2, 3, 3, 36759306433]
    ⟨p2, p2, p3, p3, p36759306433⟩ (by decide +kernel)

theorem p1323413257583 : Nat.Prime 1323413257583 :=
  certified 1323413257583 5 41 [2, 13, 13, 73, 53635943]
    ⟨p2, p13, p13, p73, p53635943⟩ (by decide +kernel)

theorem p1323624939067 : Nat.Prime 1323624939067 :=
  certified 1323624939067 2 41 [2, 3, 3, 1759, 41804843]
    ⟨p2, p3, p3, p1759, p41804843⟩ (by decide +kernel)

theorem p1323887263429 : Nat.Prime 1323887263429 :=
  certified 1323887263429 2 41 [2, 2, 3, 449, 709, 346559]
    ⟨p2, p2, p3, p449, p709, p346559⟩ (by decide +kernel)

theorem p1324080571949 : Nat.Prime 1324080571949 :=
  certified 1324080571949 2 41 [2, 2, 37, 48221, 185531]
    ⟨p2, p2, p37, p48221, p185531⟩ (by decide +kernel)

theorem p1324200245737 : Nat.Prime 1324200245737 :=
  certified 1324200245737 5 41 [2, 2, 2, 3, 43, 1283139773]
    ⟨p2, p2, p2, p3, p43, p1283139773⟩ (by decide +kernel)

theorem p1324241673023 : Nat.Prime 1324241673023 :=
  certified 1324241673023 5 41 [2, 23, 28787862457]
    ⟨p2, p23, p28787862457⟩ (by decide +kernel)

theorem p1324425800549 : Nat.Prime 1324425800549 :=
  certified 1324425800549 2 41 [2, 2, 83, 3989234339]
    ⟨p2, p2, p83, p3989234339⟩ (by decide +kernel)

theorem p1324481041309 : Nat.Prime 1324481041309 :=
  certified 1324481041309 2 41 [2, 2, 3, 103, 1071586603]
    ⟨p2, p2, p3, p103, p1071586603⟩ (by decide +kernel)

theorem p1324508661677 : Nat.Prime 1324508661677 :=
  certified 1324508661677 2 41 [2, 2, 1163, 7069, 40277]
    ⟨p2, p2, p1163, p7069, p40277⟩ (by decide +kernel)

theorem p1324619148221 : Nat.Prime 1324619148221 :=
  certified 1324619148221 2 41 [2, 2, 5, 66230957411]
    ⟨p2, p2, p5, p66230957411⟩ (by decide +kernel)

theorem p1324683600421 : Nat.Prime 1324683600421 :=
  certified 1324683600421 2 41 [2, 2, 3, 5, 96181, 229547]
    ⟨p2, p2, p3, p5, p96181, p229547⟩ (by decide +kernel)

theorem p1325208484801 : Nat.Prime 1325208484801 :=
  certified 1325208484801 7 41 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 31, 1439, 2063]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p5, p5, p31, p1439, p2063⟩ (by decide +kernel)

theorem p1325268347201 : Nat.Prime 1325268347201 :=
  certified 1325268347201 3 41 [2, 2, 2, 2, 2, 2, 5, 5, 7, 7, 17, 691, 1439]
    ⟨p2, p2, p2, p2, p2, p2, p5, p5, p7, p7, p17, p691, p1439⟩ (by decide +kernel)

theorem p1325360445029 : Nat.Prime 1325360445029 :=
  certified 1325360445029 2 41 [2, 2, 311, 1065402287]
    ⟨p2, p2, p311, p1065402287⟩ (by decide +kernel)

theorem p1325793347699 : Nat.Prime 1325793347699 :=
  certified 1325793347699 2 41 [2, 109, 311, 19555051]
    ⟨p2, p109, p311, p19555051⟩ (by decide +kernel)

theorem p1325816376037 : Nat.Prime 1325816376037 :=
  certified 1325816376037 2 41 [2, 2, 3, 37, 2986072919]
    ⟨p2, p2, p3, p37, p2986072919⟩ (by decide +kernel)

theorem p1325913099227 : Nat.Prime 1325913099227 :=
  certified 1325913099227 2 41 [2, 12011, 55195783]
    ⟨p2, p12011, p55195783⟩ (by decide +kernel)

theorem p1326304632347 : Nat.Prime 1326304632347 :=
  certified 1326304632347 2 41 [2, 663152316173]
    ⟨p2, p663152316173⟩ (by decide +kernel)

theorem p1326379077473 : Nat.Prime 1326379077473 :=
  certified 1326379077473 3 41 [2, 2, 2, 2, 2, 29, 1429287799]
    ⟨p2, p2, p2, p2, p2, p29, p1429287799⟩ (by decide +kernel)

theorem p1326415193399 : Nat.Prime 1326415193399 :=
  certified 1326415193399 7 41 [2, 663207596699]
    ⟨p2, p663207596699⟩ (by decide +kernel)

theorem p1326498117149 : Nat.Prime 1326498117149 :=
  certified 1326498117149 2 41 [2, 2, 331624529287]
    ⟨p2, p2, p331624529287⟩ (by decide +kernel)

theorem p1327060224349 : Nat.Prime 1327060224349 :=
  certified 1327060224349 2 41 [2, 2, 3, 110588352029]
    ⟨p2, p2, p3, p110588352029⟩ (by decide +kernel)

theorem p1327364364581 : Nat.Prime 1327364364581 :=
  certified 1327364364581 3 41 [2, 2, 5, 17, 163, 23950999]
    ⟨p2, p2, p5, p17, p163, p23950999⟩ (by decide +kernel)

theorem p1327479578567 : Nat.Prime 1327479578567 :=
  certified 1327479578567 5 41 [2, 59, 11249826937]
    ⟨p2, p59, p11249826937⟩ (by decide +kernel)

theorem p1327949702627 : Nat.Prime 1327949702627 :=
  certified 1327949702627 2 41 [2, 1847, 359488279]
    ⟨p2, p1847, p359488279⟩ (by decide +kernel)

theorem p1328539779949 : Nat.Prime 1328539779949 :=
  certified 1328539779949 2 41 [2, 2, 3, 78781, 1405309]
    ⟨p2, p2, p3, p78781, p1405309⟩ (by decide +kernel)

theorem p1328608938407 : Nat.Prime 1328608938407 :=
  certified 1328608938407 5 41 [2, 664304469203]
    ⟨p2, p664304469203⟩ (by decide +kernel)

theorem p1328664266159 : Nat.Prime 1328664266159 :=
  certified 1328664266159 19 41 [2, 31, 21430068809]
    ⟨p2, p31, p21430068809⟩ (by decide +kernel)

theorem p1328857923119 : Nat.Prime 1328857923119 :=
  certified 1328857923119 17 41 [2, 11, 6803, 8878823]
    ⟨p2, p11, p6803, p8878823⟩ (by decide +kernel)

theorem p1328931700823 : Nat.Prime 1328931700823 :=
  certified 1328931700823 10 41 [2, 11, 683, 88442147]
    ⟨p2, p11, p683, p88442147⟩ (by decide +kernel)

theorem p1329090667211 : Nat.Prime 1329090667211 :=
  certified 1329090667211 2 41 [2, 5, 132909066721]
    ⟨p2, p5, p132909066721⟩ (by decide +kernel)

theorem p1329148434707 : Nat.Prime 1329148434707 :=
  certified 1329148434707 2 41 [2, 19, 34977590387]
    ⟨p2, p19, p34977590387⟩ (by decide +kernel)

theorem p1329263725891 : Nat.Prime 1329263725891 :=
  certified 1329263725891 10 41 [2, 3, 5, 307, 144328309]
    ⟨p2, p3, p5, p307, p144328309⟩ (by decide +kernel)

theorem p1329521996381 : Nat.Prime 1329521996381 :=
  certified 1329521996381 2 41 [2, 2, 5, 257, 258661867]
    ⟨p2, p2, p5, p257, p258661867⟩ (by decide +kernel)

theorem p1329761841407 : Nat.Prime 1329761841407 :=
  certified 1329761841407 5 41 [2, 22907, 29025229]
    ⟨p2, p22907, p29025229⟩ (by decide +kernel)

theorem p1329821183063 : Nat.Prime 1329821183063 :=
  certified 1329821183063 5 41 [2, 941, 706599991]
    ⟨p2, p941, p706599991⟩ (by decide +kernel)

theorem p1330186235557 : Nat.Prime 1330186235557 :=
  certified 1330186235557 5 41 [2, 2, 3, 110848852963]
    ⟨p2, p2, p3, p110848852963⟩ (by decide +kernel)

theorem p1330476892307 : Nat.Prime 1330476892307 :=
  certified 1330476892307 2 41 [2, 665238446153]
    ⟨p2, p665238446153⟩ (by decide +kernel)

theorem p1330532259149 : Nat.Prime 1330532259149 :=
  certified 1330532259149 2 41 [2, 2, 163, 2040693649]
    ⟨p2, p2, p163, p2040693649⟩ (by decide +kernel)

theorem p1330587627077 : Nat.Prime 1330587627077 :=
  certified 1330587627077 2 41 [2, 2, 41981, 7923749]
    ⟨p2, p2, p41981, p7923749⟩ (by decide +kernel)

theorem p1331015227079 : Nat.Prime 1331015227079 :=
  certified 1331015227079 13 41 [2, 151, 4407335189]
    ⟨p2, p151, p4407335189⟩ (by decide +kernel)

theorem p1331072145779 : Nat.Prime 1331072145779 :=
  certified 1331072145779 2 41 [2, 251, 2651538139]
    ⟨p2, p251, p2651538139⟩ (by decide +kernel)

theorem p1331498216579 : Nat.Prime 1331498216579 :=
  certified 1331498216579 2 41 [2, 41, 181, 89711509]
    ⟨p2, p41, p181, p89711509⟩ (by decide +kernel)

theorem p1331639836993 : Nat.Prime 1331639836993 :=
  certified 1331639836993 10 41 [2, 2, 2, 2, 2, 2, 3, 3, 811, 2850647]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p811, p2850647⟩ (by decide +kernel)

theorem p1331990666141 : Nat.Prime 1331990666141 :=
  certified 1331990666141 2 41 [2, 2, 5, 89, 748309363]
    ⟨p2, p2, p5, p89, p748309363⟩ (by decide +kernel)

theorem p1332193798847 : Nat.Prime 1332193798847 :=
  certified 1332193798847 5 41 [2, 23773, 28019051]
    ⟨p2, p23773, p28019051⟩ (by decide +kernel)

theorem p1332239967517 : Nat.Prime 1332239967517 :=
  certified 1332239967517 2 41 [2, 2, 3, 111019997293]
    ⟨p2, p2, p3, p111019997293⟩ (by decide +kernel)

theorem p1332387712511 : Nat.Prime 1332387712511 :=
  certified 1332387712511 7 41 [2, 5, 133238771251]
    ⟨p2, p5, p133238771251⟩ (by decide +kernel)

theorem p1332461588317 : Nat.Prime 1332461588317 :=
  certified 1332461588317 5 41 [2, 2, 3, 226691, 489823]
    ⟨p2, p2, p3, p226691, p489823⟩ (by decide +kernel)

theorem p1332567788159 : Nat.Prime 1332567788159 :=
  certified 1332567788159 11 41 [2, 769, 866428991]
    ⟨p2, p769, p866428991⟩ (by decide +kernel)

theorem p1332640769849 : Nat.Prime 1332640769849 :=
  certified 1332640769849 3 41 [2, 2, 2, 37, 67, 67196489]
    ⟨p2, p2, p2, p37, p67, p67196489⟩ (by decide +kernel)

theorem p1332891031079 : Nat.Prime 1332891031079 :=
  certified 1332891031079 11 41 [2, 286633, 2325083]
    ⟨p2, p286633, p2325083⟩ (by decide +kernel)

theorem p1333052667019 : Nat.Prime 1333052667019 :=
  certified 1333052667019 2 41 [2, 3, 3, 25453, 2909617]
    ⟨p2, p3, p3, p25453, p2909617⟩ (by decide +kernel)

theorem p1333537634509 : Nat.Prime 1333537634509 :=
  certified 1333537634509 2 41 [2, 2, 3, 111128136209]
    ⟨p2, p2, p3, p111128136209⟩ (by decide +kernel)

theorem p1333606922717 : Nat.Prime 1333606922717 :=
  certified 1333606922717 2 41 [2, 2, 179, 211, 8827391]
    ⟨p2, p2, p179, p211, p8827391⟩ (by decide +kernel)

theorem p1334415418393 : Nat.Prime 1334415418393 :=
  certified 1334415418393 5 41 [2, 2, 2, 3, 7, 109, 757, 96263]
    ⟨p2, p2, p2, p3, p7, p109, p757, p96263⟩ (by decide +kernel)

theorem p1334743506643 : Nat.Prime 1334743506643 :=
  certified 1334743506643 2 41 [2, 3, 7, 13, 997, 2451941]
    ⟨p2, p3, p7, p13, p997, p2451941⟩ (by decide +kernel)

theorem p1335242647667 : Nat.Prime 1335242647667 :=
  certified 1335242647667 2 41 [2, 667621323833]
    ⟨p2, p667621323833⟩ (by decide +kernel)

theorem p1335478385621 : Nat.Prime 1335478385621 :=
  certified 1335478385621 2 41 [2, 2, 5, 66773919281]
    ⟨p2, p2, p5, p66773919281⟩ (by decide +kernel)

theorem p1335533855737 : Nat.Prime 1335533855737 :=
  certified 1335533855737 5 41 [2, 2, 2, 3, 55647243989]
    ⟨p2, p2, p2, p3, p55647243989⟩ (by decide +kernel)

theorem p1335617064701 : Nat.Prime 1335617064701 :=
  certified 1335617064701 2 41 [2, 2, 5, 5, 13356170647]
    ⟨p2, p2, p5, p5, p13356170647⟩ (by decide +kernel)

theorem p1335635555621 : Nat.Prime 1335635555621 :=
  certified 1335635555621 2 41 [2, 2, 5, 37, 1804912913]
    ⟨p2, p2, p5, p37, p1804912913⟩ (by decide +kernel)

theorem p1335644801389 : Nat.Prime 1335644801389 :=
  certified 1335644801389 6 41 [2, 2, 3, 3, 257, 144362819]
    ⟨p2, p2, p3, p3, p257, p144362819⟩ (by decide +kernel)

theorem p1335718767277 : Nat.Prime 1335718767277 :=
  certified 1335718767277 2 41 [2, 2, 3, 3, 23, 53, 233, 130633]
    ⟨p2, p2, p3, p3, p23, p53, p233, p130633⟩ (by decide +kernel)

theorem p1336107121799 : Nat.Prime 1336107121799 :=
  certified 1336107121799 7 41 [2, 5857, 114060707]
    ⟨p2, p5857, p114060707⟩ (by decide +kernel)

theorem p1336148734549 : Nat.Prime 1336148734549 :=
  certified 1336148734549 2 41 [2, 2, 3, 111345727879]
    ⟨p2, p2, p3, p111345727879⟩ (by decide +kernel)

theorem p1336204219061 : Nat.Prime 1336204219061 :=
  certified 1336204219061 2 41 [2, 2, 5, 17, 3930012409]
    ⟨p2, p2, p5, p17, p3930012409⟩ (by decide +kernel)

theorem p1336227338189 : Nat.Prime 1336227338189 :=
  certified 1336227338189 2 41 [2, 2, 2357, 141729671]
    ⟨p2, p2, p2357, p141729671⟩ (by decide +kernel)

theorem p1336268952619 : Nat.Prime 1336268952619 :=
  certified 1336268952619 3 41 [2, 3, 222711492103]
    ⟨p2, p3, p222711492103⟩ (by decide +kernel)

theorem p1336282824341 : Nat.Prime 1336282824341 :=
  certified 1336282824341 3 41 [2, 2, 5, 17, 79, 49749919]
    ⟨p2, p2, p5, p17, p79, p49749919⟩ (by decide +kernel)

theorem p1336426168849 : Nat.Prime 1336426168849 :=
  certified 1336426168849 11 41 [2, 2, 2, 2, 3, 136541, 203911]
    ⟨p2, p2, p2, p2, p3, p136541, p203911⟩ (by decide +kernel)

theorem p1336535656103 : Nat.Prime 1336535656103 :=
  certified 1336535656103 5 41 [2, 1031, 648174421]
    ⟨p2, p1031, p648174421⟩ (by decide +kernel)

theorem p1336699008641 : Nat.Prime 1336699008641 :=
  certified 1336699008641 6 41 [2, 2, 2, 2, 2, 2, 2, 5, 3613, 578077]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p3613, p578077⟩ (by decide +kernel)

theorem p1336939500101 : Nat.Prime 1336939500101 :=
  certified 1336939500101 2 41 [2, 2, 5, 5, 59971, 222931]
    ⟨p2, p2, p5, p5, p59971, p222931⟩ (by decide +kernel)

theorem p1337378915399 : Nat.Prime 1337378915399 :=
  certified 1337378915399 7 41 [2, 23293, 28707743]
    ⟨p2, p23293, p28707743⟩ (by decide +kernel)

theorem p1337452929101 : Nat.Prime 1337452929101 :=
  certified 1337452929101 2 41 [2, 2, 5, 5, 47, 284564453]
    ⟨p2, p2, p5, p5, p47, p284564453⟩ (by decide +kernel)

theorem p1337577832181 : Nat.Prime 1337577832181 :=
  certified 1337577832181 3 41 [2, 2, 5, 195931, 341339]
    ⟨p2, p2, p5, p195931, p341339⟩ (by decide +kernel)

theorem p1337753631749 : Nat.Prime 1337753631749 :=
  certified 1337753631749 2 41 [2, 2, 334438407937]
    ⟨p2, p2, p334438407937⟩ (by decide +kernel)

theorem p1337799896519 : Nat.Prime 1337799896519 :=
  certified 1337799896519 7 41 [2, 668899948259]
    ⟨p2, p668899948259⟩ (by decide +kernel)

theorem p1337980335917 : Nat.Prime 1337980335917 :=
  certified 1337980335917 3 41 [2, 2, 7, 359, 133105883]
    ⟨p2, p2, p7, p359, p133105883⟩ (by decide +kernel)

theorem p1338480083327 : Nat.Prime 1338480083327 :=
  certified 1338480083327 5 41 [2, 120503, 5553721]
    ⟨p2, p120503, p5553721⟩ (by decide +kernel)

theorem p1338785528987 : Nat.Prime 1338785528987 :=
  certified 1338785528987 2 41 [2, 1019, 656911447]
    ⟨p2, p1019, p656911447⟩ (by decide +kernel)

theorem p1338952151107 : Nat.Prime 1338952151107 :=
  certified 1338952151107 3 41 [2, 3, 3, 155119, 479543]
    ⟨p2, p3, p3, p155119, p479543⟩ (by decide +kernel)

theorem p1339063238017 : Nat.Prime 1339063238017 :=
  certified 1339063238017 11 41 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 41, 578587]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p7, p7, p41, p578587⟩ (by decide +kernel)

theorem p1339118783021 : Nat.Prime 1339118783021 :=
  certified 1339118783021 2 41 [2, 2, 5, 59833, 1119047]
    ⟨p2, p2, p5, p59833, p1119047⟩ (by decide +kernel)

theorem p1339141927199 : Nat.Prime 1339141927199 :=
  certified 1339141927199 13 41 [2, 107, 9491, 659327]
    ⟨p2, p107, p9491, p659327⟩ (by decide +kernel)

theorem p1339405784257 : Nat.Prime 1339405784257 :=
  certified 1339405784257 5 41 [2, 2, 2, 2, 2, 2, 3, 6976071793]
    ⟨p2, p2, p2, p2, p2, p2, p3, p6976071793⟩ (by decide +kernel)

theorem p1339438190261 : Nat.Prime 1339438190261 :=
  certified 1339438190261 3 41 [2, 2, 5, 17, 67, 101, 582167]
    ⟨p2, p2, p5, p17, p67, p101, p582167⟩ (by decide +kernel)

theorem p1339503002099 : Nat.Prime 1339503002099 :=
  certified 1339503002099 2 41 [2, 669751501049]
    ⟨p2, p669751501049⟩ (by decide +kernel)

theorem p1339604852557 : Nat.Prime 1339604852557 :=
  certified 1339604852557 2 41 [2, 2, 3, 111633737713]
    ⟨p2, p2, p3, p111633737713⟩ (by decide +kernel)

theorem p1339896536477 : Nat.Prime 1339896536477 :=
  certified 1339896536477 2 41 [2, 2, 29, 29, 398304559]
    ⟨p2, p2, p29, p29, p398304559⟩ (by decide +kernel)

theorem p1340378115997 : Nat.Prime 1340378115997 :=
  certified 1340378115997 5 41 [2, 2, 3, 53, 10141, 207821]
    ⟨p2, p2, p3, p53, p10141, p207821⟩ (by decide +kernel)

theorem p1340892204959 : Nat.Prime 1340892204959 :=
  certified 1340892204959 13 41 [2, 9431, 71089609]
    ⟨p2, p9431, p71089609⟩ (by decide +kernel)

theorem p1340980212029 : Nat.Prime 1340980212029 :=
  certified 1340980212029 2 41 [2, 2, 335245053007]
    ⟨p2, p2, p335245053007⟩ (by decide +kernel)

theorem p1341466619011 : Nat.Prime 1341466619011 :=
  certified 1341466619011 3 41 [2, 3, 5, 7, 607, 10523783]
    ⟨p2, p3, p5, p7, p607, p10523783⟩ (by decide +kernel)

theorem p1341753872111 : Nat.Prime 1341753872111 :=
  certified 1341753872111 7 41 [2, 5, 134175387211]
    ⟨p2, p5, p134175387211⟩ (by decide +kernel)

theorem p1341800206141 : Nat.Prime 1341800206141 :=
  certified 1341800206141 2 41 [2, 2, 3, 5, 22363336769]
    ⟨p2, p2, p3, p5, p22363336769⟩ (by decide +kernel)

theorem p1342045790087 : Nat.Prime 1342045790087 :=
  certified 1342045790087 5 41 [2, 61979, 10826617]
    ⟨p2, p61979, p10826617⟩ (by decide +kernel)

theorem p1342393352611 : Nat.Prime 1342393352611 :=
  certified 1342393352611 3 41 [2, 3, 5, 44746445087]
    ⟨p2, p3, p5, p44746445087⟩ (by decide +kernel)

theorem p1342546294393 : Nat.Prime 1342546294393 :=
  certified 1342546294393 7 41 [2, 2, 2, 3, 3, 241, 6553, 11807]
    ⟨p2, p2, p2, p3, p3, p241, p6553, p11807⟩ (by decide +kernel)

theorem p1342880015903 : Nat.Prime 1342880015903 :=
  certified 1342880015903 5 41 [2, 671440007951]
    ⟨p2, p671440007951⟩ (by decide +kernel)

theorem p1342963452707 : Nat.Prime 1342963452707 :=
  certified 1342963452707 2 41 [2, 671481726353]
    ⟨p2, p671481726353⟩ (by decide +kernel)

theorem p1343102519489 : Nat.Prime 1343102519489 :=
  certified 1343102519489 3 41 [2, 2, 2, 2, 2, 2, 36217, 579451]
    ⟨p2, p2, p2, p2, p2, p2, p36217, p579451⟩ (by decide +kernel)

theorem p1343297225861 : Nat.Prime 1343297225861 :=
  certified 1343297225861 2 41 [2, 2, 5, 3607, 18620699]
    ⟨p2, p2, p5, p3607, p18620699⟩ (by decide +kernel)

theorem p1343343585109 : Nat.Prime 1343343585109 :=
  certified 1343343585109 2 41 [2, 2, 3, 7, 547, 29236171]
    ⟨p2, p2, p3, p7, p547, p29236171⟩ (by decide +kernel)

theorem p1343394584377 : Nat.Prime 1343394584377 :=
  certified 1343394584377 5 41 [2, 2, 2, 3, 13, 44579, 96587]
    ⟨p2, p2, p2, p3, p13, p44579, p96587⟩ (by decide +kernel)

theorem p1343427037949 : Nat.Prime 1343427037949 :=
  certified 1343427037949 2 41 [2, 2, 335856759487]
    ⟨p2, p2, p335856759487⟩ (by decide +kernel)

theorem p1344066916867 : Nat.Prime 1344066916867 :=
  certified 1344066916867 2 41 [2, 3, 224011152811]
    ⟨p2, p3, p224011152811⟩ (by decide +kernel)

theorem p1344106369379 : Nat.Prime 1344106369379 :=
  certified 1344106369379 2 41 [2, 167, 263, 15301409]
    ⟨p2, p167, p263, p15301409⟩ (by decide +kernel)

theorem p1344317345783 : Nat.Prime 1344317345783 :=
  certified 1344317345783 5 41 [2, 672158672891]
    ⟨p2, p672158672891⟩ (by decide +kernel)

theorem p1344493586857 : Nat.Prime 1344493586857 :=
  certified 1344493586857 5 41 [2, 2, 2, 3, 7, 17033, 469849]
    ⟨p2, p2, p2, p3, p7, p17033, p469849⟩ (by decide +kernel)

theorem p1344535330661 : Nat.Prime 1344535330661 :=
  certified 1344535330661 2 41 [2, 2, 5, 907, 74119919]
    ⟨p2, p2, p5, p907, p74119919⟩ (by decide +kernel)

theorem p1344632733887 : Nat.Prime 1344632733887 :=
  certified 1344632733887 5 41 [2, 13, 51716643611]
    ⟨p2, p13, p51716643611⟩ (by decide +kernel)

theorem p1344674479199 : Nat.Prime 1344674479199 :=
  certified 1344674479199 7 41 [2, 672337239599]
    ⟨p2, p672337239599⟩ (by decide +kernel)

theorem p1345388888279 : Nat.Prime 1345388888279 :=
  certified 1345388888279 7 41 [2, 337, 2039, 978973]
    ⟨p2, p337, p2039, p978973⟩ (by decide +kernel)

theorem p1345523441027 : Nat.Prime 1345523441027 :=
  certified 1345523441027 2 41 [2, 563, 1194958651]
    ⟨p2, p563, p1194958651⟩ (by decide +kernel)

theorem p1345620880061 : Nat.Prime 1345620880061 :=
  certified 1345620880061 3 41 [2, 2, 5, 24407, 2756629]
    ⟨p2, p2, p5, p24407, p2756629⟩ (by decide +kernel)

theorem p1346080282829 : Nat.Prime 1346080282829 :=
  certified 1346080282829 2 41 [2, 2, 107347, 3134881]
    ⟨p2, p2, p107347, p3134881⟩ (by decide +kernel)

theorem p1346108127907 : Nat.Prime 1346108127907 :=
  certified 1346108127907 2 41 [2, 3, 467, 480409753]
    ⟨p2, p3, p467, p480409753⟩ (by decide +kernel)

theorem p1346247236441 : Nat.Prime 1346247236441 :=
  certified 1346247236441 3 41 [2, 2, 2, 5, 33656180911]
    ⟨p2, p2, p2, p5, p33656180911⟩ (by decide +kernel)

theorem p1346303051789 : Nat.Prime 1346303051789 :=
  certified 1346303051789 2 41 [2, 2, 17, 2777, 7129483]
    ⟨p2, p2, p17, p2777, p7129483⟩ (by decide +kernel)

theorem p1346442291757 : Nat.Prime 1346442291757 :=
  certified 1346442291757 5 41 [2, 2, 3, 3, 3, 3539, 3522763]
    ⟨p2, p2, p3, p3, p3, p3539, p3522763⟩ (by decide +kernel)

theorem p1346544405623 : Nat.Prime 1346544405623 :=
  certified 1346544405623 5 41 [2, 13, 51217, 1011191]
    ⟨p2, p13, p51217, p1011191⟩ (by decide +kernel)

theorem p1346665090493 : Nat.Prime 1346665090493 :=
  certified 1346665090493 2 41 [2, 2, 41, 8211372503]
    ⟨p2, p2, p41, p8211372503⟩ (by decide +kernel)

theorem p1346711509433 : Nat.Prime 1346711509433 :=
  certified 1346711509433 3 41 [2, 2, 2, 19, 30539, 290119]
    ⟨p2, p2, p2, p19, p30539, p290119⟩ (by decide +kernel)

theorem p1348183398589 : Nat.Prime 1348183398589 :=
  certified 1348183398589 6 41 [2, 2, 3, 13, 8642201273]
    ⟨p2, p2, p3, p13, p8642201273⟩ (by decide +kernel)

theorem p1348424920849 : Nat.Prime 1348424920849 :=
  certified 1348424920849 11 41 [2, 2, 2, 2, 3, 107, 262543793]
    ⟨p2, p2, p2, p2, p3, p107, p262543793⟩ (by decide +kernel)

theorem p1348647883943 : Nat.Prime 1348647883943 :=
  certified 1348647883943 5 41 [2, 7079, 95256949]
    ⟨p2, p7079, p95256949⟩ (by decide +kernel)

theorem p1348935904907 : Nat.Prime 1348935904907 :=
  certified 1348935904907 2 41 [2, 19, 1291, 27496757]
    ⟨p2, p19, p1291, p27496757⟩ (by decide +kernel)

theorem p1349354054663 : Nat.Prime 1349354054663 :=
  certified 1349354054663 10 41 [2, 23, 29333783797]
    ⟨p2, p23, p29333783797⟩ (by decide +kernel)

theorem p1349358701149 : Nat.Prime 1349358701149 :=
  certified 1349358701149 2 41 [2, 2, 3, 3, 17, 443, 4977053]
    ⟨p2, p2, p3, p3, p17, p443, p4977053⟩ (by decide +kernel)

theorem p1349525979427 : Nat.Prime 1349525979427 :=
  certified 1349525979427 2 41 [2, 3, 224920996571]
    ⟨p2, p3, p224920996571⟩ (by decide +kernel)

theorem p1349688621077 : Nat.Prime 1349688621077 :=
  certified 1349688621077 2 41 [2, 2, 337422155269]
    ⟨p2, p2, p337422155269⟩ (by decide +kernel)

theorem p1349944220189 : Nat.Prime 1349944220189 :=
  certified 1349944220189 2 41 [2, 2, 31, 37, 294233701]
    ⟨p2, p2, p31, p37, p294233701⟩ (by decide +kernel)

theorem p1349958163067 : Nat.Prime 1349958163067 :=
  certified 1349958163067 2 41 [2, 674979081533]
    ⟨p2, p674979081533⟩ (by decide +kernel)

theorem p1349995342463 : Nat.Prime 1349995342463 :=
  certified 1349995342463 5 41 [2, 13, 81967, 633461]
    ⟨p2, p13, p81967, p633461⟩ (by decide +kernel)

theorem p1350343933823 : Nat.Prime 1350343933823 :=
  certified 1350343933823 5 41 [2, 13, 22391, 2319517]
    ⟨p2, p13, p22391, p2319517⟩ (by decide +kernel)

theorem p1350887824651 : Nat.Prime 1350887824651 :=
  certified 1350887824651 3 41 [2, 3, 5, 5, 7, 13, 739, 133919]
    ⟨p2, p3, p5, p5, p7, p13, p739, p133919⟩ (by decide +kernel)

theorem p1350934316113 : Nat.Prime 1350934316113 :=
  certified 1350934316113 15 41 [2, 2, 2, 2, 3, 28144464919]
    ⟨p2, p2, p2, p2, p3, p28144464919⟩ (by decide +kernel)

theorem p1351710842159 : Nat.Prime 1351710842159 :=
  certified 1351710842159 13 41 [2, 675855421079]
    ⟨p2, p675855421079⟩ (by decide +kernel)

theorem p1352120119171 : Nat.Prime 1352120119171 :=
  certified 1352120119171 12 41 [2, 3, 5, 45070670639]
    ⟨p2, p3, p5, p45070670639⟩ (by decide +kernel)

theorem p1352729498317 : Nat.Prime 1352729498317 :=
  certified 1352729498317 5 41 [2, 2, 3, 7, 16103922599]
    ⟨p2, p2, p3, p7, p16103922599⟩ (by decide +kernel)

theorem p1352957469667 : Nat.Prime 1352957469667 :=
  certified 1352957469667 2 41 [2, 3, 11, 823, 24908087]
    ⟨p2, p3, p11, p823, p24908087⟩ (by decide +kernel)

theorem p1353111012287 : Nat.Prime 1353111012287 :=
  certified 1353111012287 5 41 [2, 11, 59, 431, 2418697]
    ⟨p2, p11, p59, p431, p2418697⟩ (by decide +kernel)

theorem p1353292479697 : Nat.Prime 1353292479697 :=
  certified 1353292479697 10 41 [2, 2, 2, 2, 3, 19, 2551, 581683]
    ⟨p2, p2, p2, p2, p3, p19, p2551, p581683⟩ (by decide +kernel)

theorem p1353334362229 : Nat.Prime 1353334362229 :=
  certified 1353334362229 2 41 [2, 2, 3, 3, 313, 1187, 101183]
    ⟨p2, p2, p3, p3, p313, p1187, p101183⟩ (by decide +kernel)

theorem p1353357628867 : Nat.Prime 1353357628867 :=
  certified 1353357628867 2 41 [2, 3, 3, 2851, 26371987]
    ⟨p2, p3, p3, p2851, p26371987⟩ (by decide +kernel)

theorem p1353571691699 : Nat.Prime 1353571691699 :=
  certified 1353571691699 2 41 [2, 31, 113, 193201783]
    ⟨p2, p31, p113, p193201783⟩ (by decide +kernel)

theorem p1353655460077 : Nat.Prime 1353655460077 :=
  certified 1353655460077 2 41 [2, 2, 3, 61, 257, 7195549]
    ⟨p2, p2, p3, p61, p257, p7195549⟩ (by decide +kernel)

theorem p1353748539029 : Nat.Prime 1353748539029 :=
  certified 1353748539029 2 41 [2, 2, 59, 5736222623]
    ⟨p2, p2, p59, p5736222623⟩ (by decide +kernel)

theorem p1353864892229 : Nat.Prime 1353864892229 :=
  certified 1353864892229 2 41 [2, 2, 10709, 31605773]
    ⟨p2, p2, p10709, p31605773⟩ (by decide +kernel)

theorem p1353920743559 : Nat.Prime 1353920743559 :=
  certified 1353920743559 13 41 [2, 676960371779]
    ⟨p2, p676960371779⟩ (by decide +kernel)

theorem p1354409491229 : Nat.Prime 1354409491229 :=
  certified 1354409491229 2 41 [2, 2, 8581, 39459547]
    ⟨p2, p2, p8581, p39459547⟩ (by decide +kernel)

theorem p1354842455713 : Nat.Prime 1354842455713 :=
  certified 1354842455713 5 41 [2, 2, 2, 2, 2, 3, 14112942247]
    ⟨p2, p2, p2, p2, p2, p3, p14112942247⟩ (by decide +kernel)

theorem p1355048130083 : Nat.Prime 1355048130083 :=
  certified 1355048130083 2 41 [2, 6719, 100837039]
    ⟨p2, p6719, p100837039⟩ (by decide +kernel)

theorem p1355075261927 : Nat.Prime 1355075261927 :=
  certified 1355075261927 5 41 [2, 677537630963]
    ⟨p2, p677537630963⟩ (by decide +kernel)

theorem p1355131138157 : Nat.Prime 1355131138157 :=
  certified 1355131138157 2 41 [2, 2, 349, 970724311]
    ⟨p2, p2, p349, p970724311⟩ (by decide +kernel)

theorem p1355904211427 : Nat.Prime 1355904211427 :=
  certified 1355904211427 2 41 [2, 239167, 2834639]
    ⟨p2, p239167, p2834639⟩ (by decide +kernel)

theorem p1355918184701 : Nat.Prime 1355918184701 :=
  certified 1355918184701 2 41 [2, 2, 5, 5, 13559181847]
    ⟨p2, p2, p5, p5, p13559181847⟩ (by decide +kernel)

theorem p1356011341387 : Nat.Prime 1356011341387 :=
  certified 1356011341387 3 41 [2, 3, 13, 17384760787]
    ⟨p2, p3, p13, p17384760787⟩ (by decide +kernel)

theorem p1356225613861 : Nat.Prime 1356225613861 :=
  certified 1356225613861 6 41 [2, 2, 3, 5, 13, 1738750787]
    ⟨p2, p2, p3, p5, p13, p1738750787⟩ (by decide +kernel)

theorem p1356276855623 : Nat.Prime 1356276855623 :=
  certified 1356276855623 5 41 [2, 13, 13, 4861, 825479]
    ⟨p2, p13, p13, p4861, p825479⟩ (by decide +kernel)

theorem p1356290830799 : Nat.Prime 1356290830799 :=
  certified 1356290830799 7 41 [2, 678145415399]
    ⟨p2, p678145415399⟩ (by decide +kernel)

theorem p1356360707621 : Nat.Prime 1356360707621 :=
  certified 1356360707621 3 41 [2, 2, 5, 47, 1442936923]
    ⟨p2, p2, p5, p47, p1442936923⟩ (by decide +kernel)

theorem p1356388658837 : Nat.Prime 1356388658837 :=
  certified 1356388658837 2 41 [2, 2, 100151, 3385859]
    ⟨p2, p2, p100151, p3385859⟩ (by decide +kernel)

theorem p1356500466719 : Nat.Prime 1356500466719 :=
  certified 1356500466719 13 41 [2, 97, 1453, 4812299]
    ⟨p2, p97, p1453, p4812299⟩ (by decide +kernel)

theorem p1356766028789 : Nat.Prime 1356766028789 :=
  certified 1356766028789 2 41 [2, 2, 28603, 11858599]
    ⟨p2, p2, p28603, p11858599⟩ (by decide +kernel)

theorem p1356826599221 : Nat.Prime 1356826599221 :=
  certified 1356826599221 2 41 [2, 2, 5, 1471, 46119191]
    ⟨p2, p2, p5, p1471, p46119191⟩ (by decide +kernel)

theorem p1356896489827 : Nat.Prime 1356896489827 :=
  certified 1356896489827 3 41 [2, 3, 17, 13302906763]
    ⟨p2, p3, p17, p13302906763⟩ (by decide +kernel)

theorem p1357087533457 : Nat.Prime 1357087533457 :=
  certified 1357087533457 10 41 [2, 2, 2, 2, 3, 199, 2927, 48539]
    ⟨p2, p2, p2, p2, p3, p199, p2927, p48539⟩ (by decide +kernel)

theorem p1357413736381 : Nat.Prime 1357413736381 :=
  certified 1357413736381 2 41 [2, 2, 3, 5, 13, 29, 37, 1621877]
    ⟨p2, p2, p3, p5, p13, p29, p37, p1621877⟩ (by decide +kernel)

theorem p1358066252399 : Nat.Prime 1358066252399 :=
  certified 1358066252399 19 41 [2, 241, 2817564839]
    ⟨p2, p241, p2817564839⟩ (by decide +kernel)

theorem p1358266709783 : Nat.Prime 1358266709783 :=
  certified 1358266709783 5 41 [2, 83, 8182329577]
    ⟨p2, p83, p8182329577⟩ (by decide +kernel)

theorem p1358322651401 : Nat.Prime 1358322651401 :=
  certified 1358322651401 3 41 [2, 2, 2, 5, 5, 11, 13, 163, 291373]
    ⟨p2, p2, p2, p5, p5, p11, p13, p163, p291373⟩ (by decide +kernel)

theorem p1358378861579 : Nat.Prime 1358378861579 :=
  certified 1358378861579 2 41 [2, 679189430789]
    ⟨p2, p679189430789⟩ (by decide +kernel)

theorem p1358415891059 : Nat.Prime 1358415891059 :=
  certified 1358415891059 2 41 [2, 193, 54647, 64399]
    ⟨p2, p193, p54647, p64399⟩ (by decide +kernel)

theorem p1358462511953 : Nat.Prime 1358462511953 :=
  certified 1358462511953 3 41 [2, 2, 2, 2, 7, 13, 1601, 582767]
    ⟨p2, p2, p2, p2, p7, p13, p1601, p582767⟩ (by decide +kernel)

theorem p1359133940741 : Nat.Prime 1359133940741 :=
  certified 1359133940741 2 41 [2, 2, 5, 47, 4561, 317011]
    ⟨p2, p2, p5, p47, p4561, p317011⟩ (by decide +kernel)

theorem p1359143267089 : Nat.Prime 1359143267089 :=
  certified 1359143267089 17 41 [2, 2, 2, 2, 3, 46349, 610919]
    ⟨p2, p2, p2, p2, p3, p46349, p610919⟩ (by decide +kernel)

theorem p1359161920559 : Nat.Prime 1359161920559 :=
  certified 1359161920559 7 41 [2, 13, 23, 73, 83, 375119]
    ⟨p2, p13, p23, p73, p83, p375119⟩ (by decide +kernel)

theorem p1360519286543 : Nat.Prime 1360519286543 :=
  certified 1360519286543 5 41 [2, 13, 52327664867]
    ⟨p2, p13, p52327664867⟩ (by decide +kernel)

theorem p1360878565427 : Nat.Prime 1360878565427 :=
  certified 1360878565427 2 41 [2, 19, 35812593827]
    ⟨p2, p19, p35812593827⟩ (by decide +kernel)

theorem p1361046552133 : Nat.Prime 1361046552133 :=
  certified 1361046552133 2 41 [2, 2, 3, 113420546011]
    ⟨p2, p2, p3, p113420546011⟩ (by decide +kernel)

theorem p1361102555543 : Nat.Prime 1361102555543 :=
  certified 1361102555543 5 41 [2, 680551277771]
    ⟨p2, p680551277771⟩ (by decide +kernel)

theorem p1361485247741 : Nat.Prime 1361485247741 :=
  certified 1361485247741 2 41 [2, 2, 5, 613, 111050999]
    ⟨p2, p2, p5, p613, p111050999⟩ (by decide +kernel)

theorem p1361499249667 : Nat.Prime 1361499249667 :=
  certified 1361499249667 2 41 [2, 3, 37, 6132879503]
    ⟨p2, p3, p37, p6132879503⟩ (by decide +kernel)

theorem p1361816646917 : Nat.Prime 1361816646917 :=
  certified 1361816646917 2 41 [2, 2, 11, 19, 79, 20619839]
    ⟨p2, p2, p11, p19, p79, p20619839⟩ (by decide +kernel)

theorem p1362012704797 : Nat.Prime 1362012704797 :=
  certified 1362012704797 5 41 [2, 2, 3, 179, 634084127]
    ⟨p2, p2, p3, p179, p634084127⟩ (by decide +kernel)

theorem p1362169205093 : Nat.Prime 1362169205093 :=
  certified 1362169205093 2 41 [2, 2, 340542301273]
    ⟨p2, p2, p340542301273⟩ (by decide +kernel)

theorem p1362474896833 : Nat.Prime 1362474896833 :=
  certified 1362474896833 5 41 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 193, 583619]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p7, p193, p583619⟩ (by decide +kernel)

theorem p1362628978463 : Nat.Prime 1362628978463 :=
  certified 1362628978463 5 41 [2, 23, 107, 733, 377687]
    ⟨p2, p23, p107, p733, p377687⟩ (by decide +kernel)

theorem p1362843773227 : Nat.Prime 1362843773227 :=
  certified 1362843773227 2 41 [2, 3, 3, 13, 17, 342595217]
    ⟨p2, p3, p3, p13, p17, p342595217⟩ (by decide +kernel)

theorem p1363245391483 : Nat.Prime 1363245391483 :=
  certified 1363245391483 2 41 [2, 3, 13, 13, 6047, 222329]
    ⟨p2, p3, p13, p13, p6047, p222329⟩ (by decide +kernel)

theorem p1363525625179 : Nat.Prime 1363525625179 :=
  certified 1363525625179 7 41 [2, 3, 3, 67, 197, 5739179]
    ⟨p2, p3, p3, p67, p197, p5739179⟩ (by decide +kernel)

theorem p1363693779527 : Nat.Prime 1363693779527 :=
  certified 1363693779527 5 41 [2, 13, 97, 540719183]
    ⟨p2, p13, p97, p540719183⟩ (by decide +kernel)

theorem p1363754504389 : Nat.Prime 1363754504389 :=
  certified 1363754504389 2 41 [2, 2, 3, 127, 894852037]
    ⟨p2, p2, p3, p127, p894852037⟩ (by decide +kernel)

theorem p1363805887861 : Nat.Prime 1363805887861 :=
  certified 1363805887861 11 41 [2, 2, 3, 3, 3, 5, 13, 194274343]
    ⟨p2, p2, p3, p3, p3, p5, p13, p194274343⟩ (by decide +kernel)

theorem p1363847929919 : Nat.Prime 1363847929919 :=
  certified 1363847929919 13 41 [2, 43261, 15763019]
    ⟨p2, p43261, p15763019⟩ (by decide +kernel)

theorem p1364034790541 : Nat.Prime 1364034790541 :=
  certified 1364034790541 3 41 [2, 2, 5, 17, 47, 85358873]
    ⟨p2, p2, p5, p17, p47, p85358873⟩ (by decide +kernel)

theorem p1364324449847 : Nat.Prime 1364324449847 :=
  certified 1364324449847 5 41 [2, 682162224923]
    ⟨p2, p682162224923⟩ (by decide +kernel)

theorem p1364441252639 : Nat.Prime 1364441252639 :=
  certified 1364441252639 11 41 [2, 2333, 292422043]
    ⟨p2, p2333, p292422043⟩ (by decide +kernel)

theorem p1364651521309 : Nat.Prime 1364651521309 :=
  certified 1364651521309 2 41 [2, 2, 3, 3, 37906986703]
    ⟨p2, p2, p3, p3, p37906986703⟩ (by decide +kernel)

theorem p1364791706953 : Nat.Prime 1364791706953 :=
  certified 1364791706953 5 41 [2, 2, 2, 3, 661, 2393, 35951]
    ⟨p2, p2, p2, p3, p661, p2393, p35951⟩ (by decide +kernel)

theorem p1364801052829 : Nat.Prime 1364801052829 :=
  certified 1364801052829 6 41 [2, 2, 3, 241, 471922909]
    ⟨p2, p2, p3, p241, p471922909⟩ (by decide +kernel)

theorem p1364969285591 : Nat.Prime 1364969285591 :=
  certified 1364969285591 7 41 [2, 5, 136496928559]
    ⟨p2, p5, p136496928559⟩ (by decide +kernel)

theorem p1365277739381 : Nat.Prime 1365277739381 :=
  certified 1365277739381 10 41 [2, 2, 5, 47, 101, 14380427]
    ⟨p2, p2, p5, p47, p101, p14380427⟩ (by decide +kernel)

theorem p1365478720129 : Nat.Prime 1365478720129 :=
  certified 1365478720129 7 41 [2, 2, 2, 2, 2, 2, 2, 3, 3, 1185311389]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p1185311389⟩ (by decide +kernel)

theorem p1365675041639 : Nat.Prime 1365675041639 :=
  certified 1365675041639 19 41 [2, 294997, 2314727]
    ⟨p2, p294997, p2314727⟩ (by decide +kernel)

theorem p1365776405963 : Nat.Prime 1365776405963 :=
  certified 1365776405963 2 41 [2, 17, 379, 105989167]
    ⟨p2, p17, p379, p105989167⟩ (by decide +kernel)

theorem p1365978898381 : Nat.Prime 1365978898381 :=
  certified 1365978898381 2 41 [2, 2, 3, 5, 22766314973]
    ⟨p2, p2, p3, p5, p22766314973⟩ (by decide +kernel)

theorem p1366161231229 : Nat.Prime 1366161231229 :=
  certified 1366161231229 10 41 [2, 2, 3, 113846769269]
    ⟨p2, p2, p3, p113846769269⟩ (by decide +kernel)

theorem p1366165906549 : Nat.Prime 1366165906549 :=
  certified 1366165906549 6 41 [2, 2, 3, 23, 6529, 758137]
    ⟨p2, p2, p3, p23, p6529, p758137⟩ (by decide +kernel)

theorem p1366189283269 : Nat.Prime 1366189283269 :=
  certified 1366189283269 2 41 [2, 2, 3, 3, 3, 12649900771]
    ⟨p2, p2, p3, p3, p3, p12649900771⟩ (by decide +kernel)

theorem p1366371626957 : Nat.Prime 1366371626957 :=
  certified 1366371626957 2 41 [2, 2, 7, 7, 7297, 955363]
    ⟨p2, p2, p7, p7, p7297, p955363⟩ (by decide +kernel)

theorem p1366586717669 : Nat.Prime 1366586717669 :=
  certified 1366586717669 2 41 [2, 2, 341646679417]
    ⟨p2, p2, p341646679417⟩ (by decide +kernel)

theorem p1366614774517 : Nat.Prime 1366614774517 :=
  certified 1366614774517 2 41 [2, 2, 3, 113884564543]
    ⟨p2, p2, p3, p113884564543⟩ (by decide +kernel)

theorem p1366628802839 : Nat.Prime 1366628802839 :=
  certified 1366628802839 11 41 [2, 13, 52562646263]
    ⟨p2, p13, p52562646263⟩ (by decide +kernel)

theorem p1366698945473 : Nat.Prime 1366698945473 :=
  certified 1366698945473 5 41 [2, 2, 2, 2, 2, 2, 7, 17, 307, 584531]
    ⟨p2, p2, p2, p2, p2, p2, p7, p17, p307, p584531⟩ (by decide +kernel)

theorem p1366974857159 : Nat.Prime 1366974857159 :=
  certified 1366974857159 7 41 [2, 881, 775808659]
    ⟨p2, p881, p775808659⟩ (by decide +kernel)

theorem p1367143223981 : Nat.Prime 1367143223981 :=
  certified 1367143223981 2 41 [2, 2, 5, 89, 768057991]
    ⟨p2, p2, p5, p89, p768057991⟩ (by decide +kernel)

theorem p1367171286109 : Nat.Prime 1367171286109 :=
  certified 1367171286109 2 41 [2, 2, 3, 29, 521, 7540601]
    ⟨p2, p2, p3, p29, p521, p7540601⟩ (by decide +kernel)

theorem p1367246119669 : Nat.Prime 1367246119669 :=
  certified 1367246119669 18 41 [2, 2, 3, 11, 11, 13, 72433043]
    ⟨p2, p2, p3, p11, p11, p13, p72433043⟩ (by decide +kernel)

theorem p1367316278327 : Nat.Prime 1367316278327 :=
  certified 1367316278327 5 41 [2, 2137, 319914899]
    ⟨p2, p2137, p319914899⟩ (by decide +kernel)

theorem p1367358374227 : Nat.Prime 1367358374227 :=
  certified 1367358374227 2 41 [2, 3, 13, 13, 1348479659]
    ⟨p2, p3, p13, p13, p1348479659⟩ (by decide +kernel)

theorem p1367943107269 : Nat.Prime 1367943107269 :=
  certified 1367943107269 6 41 [2, 2, 3, 17, 6705603467]
    ⟨p2, p2, p3, p17, p6705603467⟩ (by decide +kernel)

theorem p1367971177597 : Nat.Prime 1367971177597 :=
  certified 1367971177597 2 41 [2, 2, 3, 113997598133]
    ⟨p2, p2, p3, p113997598133⟩ (by decide +kernel)

theorem p1368294007061 : Nat.Prime 1368294007061 :=
  certified 1368294007061 2 41 [2, 2, 5, 631, 108422663]
    ⟨p2, p2, p5, p631, p108422663⟩ (by decide +kernel)

theorem p1368308043989 : Nat.Prime 1368308043989 :=
  certified 1368308043989 2 41 [2, 2, 342077010997]
    ⟨p2, p2, p342077010997⟩ (by decide +kernel)

theorem p1368406304519 : Nat.Prime 1368406304519 :=
  certified 1368406304519 7 41 [2, 11, 61, 83, 12285263]
    ⟨p2, p11, p61, p83, p12285263⟩ (by decide +kernel)

theorem p1368602835959 : Nat.Prime 1368602835959 :=
  certified 1368602835959 7 41 [2, 17, 40253024587]
    ⟨p2, p17, p40253024587⟩ (by decide +kernel)

theorem p1368743224319 : Nat.Prime 1368743224319 :=
  certified 1368743224319 7 41 [2, 227, 593, 5084069]
    ⟨p2, p227, p593, p5084069⟩ (by decide +kernel)

theorem p1368757263337 : Nat.Prime 1368757263337 :=
  certified 1368757263337 5 41 [2, 2, 2, 3, 41, 1391013479]
    ⟨p2, p2, p2, p3, p41, p1391013479⟩ (by decide +kernel)

theorem p1368953820527 : Nat.Prime 1368953820527 :=
  certified 1368953820527 5 41 [2, 73, 9376396031]
    ⟨p2, p73, p9376396031⟩ (by decide +kernel)

theorem p1369220598547 : Nat.Prime 1369220598547 :=
  certified 1369220598547 2 41 [2, 3, 1801, 126709291]
    ⟨p2, p3, p1801, p126709291⟩ (by decide +kernel)

theorem p1369445274277 : Nat.Prime 1369445274277 :=
  certified 1369445274277 5 41 [2, 2, 3, 263, 433918021]
    ⟨p2, p2, p3, p263, p433918021⟩ (by decide +kernel)

theorem p1369922770747 : Nat.Prime 1369922770747 :=
  certified 1369922770747 2 41 [2, 3, 3, 3, 41, 20717, 29867]
    ⟨p2, p3, p3, p3, p41, p20717, p29867⟩ (by decide +kernel)

theorem p1370124093451 : Nat.Prime 1370124093451 :=
  certified 1370124093451 2 41 [2, 3, 5, 5, 7, 1304880089]
    ⟨p2, p3, p5, p5, p7, p1304880089⟩ (by decide +kernel)

theorem p1370633164079 : Nat.Prime 1370633164079 :=
  certified 1370633164079 7 41 [2, 42043, 16300373]
    ⟨p2, p42043, p16300373⟩ (by decide +kernel)

theorem p1370779664747 : Nat.Prime 1370779664747 :=
  certified 1370779664747 2 41 [2, 41131, 16663583]
    ⟨p2, p41131, p16663583⟩ (by decide +kernel)

theorem p1371102825479 : Nat.Prime 1371102825479 :=
  certified 1371102825479 7 41 [2, 73, 9391115243]
    ⟨p2, p73, p9391115243⟩ (by decide +kernel)

theorem p1371116876783 : Nat.Prime 1371116876783 :=
  certified 1371116876783 5 41 [2, 37, 47, 59, 6681791]
    ⟨p2, p37, p47, p59, p6681791⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
