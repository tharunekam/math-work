import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S010
import SquareAdjacentStripPrimesD01S011
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S006
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S010
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S013
import SquareAdjacentStripPrimesD02S014
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S033
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S039
import SquareAdjacentStripPrimesD02S047
import SquareAdjacentStripPrimesD02S050
import SquareAdjacentStripPrimesD02S054
import SquareAdjacentStripPrimesD02S058
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S002
import SquareAdjacentStripPrimesD03S004
import SquareAdjacentStripPrimesD03S005
import SquareAdjacentStripPrimesD03S007
import SquareAdjacentStripPrimesD03S010
import SquareAdjacentStripPrimesD03S011
import SquareAdjacentStripPrimesD03S017
import SquareAdjacentStripPrimesD03S024
import SquareAdjacentStripPrimesD03S034
import SquareAdjacentStripPrimesD03S035
import SquareAdjacentStripPrimesD03S036
import SquareAdjacentStripPrimesD03S042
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
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S055
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S059
import SquareAdjacentStripPrimesD04S063
import SquareAdjacentStripPrimesD04S068
import SquareAdjacentStripPrimesD04S069
import SquareAdjacentStripPrimesD04S081
import SquareAdjacentStripPrimesD04S082
import SquareAdjacentStripPrimesD04S083

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p1371374497027 : Nat.Prime 1371374497027 :=
  certified 1371374497027 2 41 [2, 3, 3, 3, 3, 8465274673]
    ⟨p2, p3, p3, p3, p3, p8465274673⟩ (by decide +kernel)

theorem p1371383865701 : Nat.Prime 1371383865701 :=
  certified 1371383865701 2 41 [2, 2, 5, 5, 13713838657]
    ⟨p2, p2, p5, p5, p13713838657⟩ (by decide +kernel)

theorem p1371529081051 : Nat.Prime 1371529081051 :=
  certified 1371529081051 2 41 [2, 3, 5, 5, 9143527207]
    ⟨p2, p3, p5, p5, p9143527207⟩ (by decide +kernel)

theorem p1372846040999 : Nat.Prime 1372846040999 :=
  certified 1372846040999 11 41 [2, 37, 47, 394722841]
    ⟨p2, p37, p47, p394722841⟩ (by decide +kernel)

theorem p1373047276429 : Nat.Prime 1373047276429 :=
  certified 1373047276429 6 41 [2, 2, 3, 3, 38140202123]
    ⟨p2, p2, p3, p3, p38140202123⟩ (by decide +kernel)

theorem p1373089460341 : Nat.Prime 1373089460341 :=
  certified 1373089460341 2 41 [2, 2, 3, 5, 13, 613, 2871731]
    ⟨p2, p2, p3, p5, p13, p613, p2871731⟩ (by decide +kernel)

theorem p1373201954491 : Nat.Prime 1373201954491 :=
  certified 1373201954491 2 41 [2, 3, 5, 45773398483]
    ⟨p2, p3, p5, p45773398483⟩ (by decide +kernel)

theorem p1373562904019 : Nat.Prime 1373562904019 :=
  certified 1373562904019 6 41 [2, 19, 15991, 2260421]
    ⟨p2, p19, p15991, p2260421⟩ (by decide +kernel)

theorem p1373637912527 : Nat.Prime 1373637912527 :=
  certified 1373637912527 5 41 [2, 11, 62438086933]
    ⟨p2, p11, p62438086933⟩ (by decide +kernel)

theorem p1374589759853 : Nat.Prime 1374589759853 :=
  certified 1374589759853 2 41 [2, 2, 109, 421, 7488667]
    ⟨p2, p2, p109, p421, p7488667⟩ (by decide +kernel)

theorem p1374631967789 : Nat.Prime 1374631967789 :=
  certified 1374631967789 2 41 [2, 2, 343657991947]
    ⟨p2, p2, p343657991947⟩ (by decide +kernel)

theorem p1374664796299 : Nat.Prime 1374664796299 :=
  certified 1374664796299 3 41 [2, 3, 3, 3, 136403, 186629]
    ⟨p2, p3, p3, p3, p136403, p186629⟩ (by decide +kernel)

theorem p1374749214989 : Nat.Prime 1374749214989 :=
  certified 1374749214989 2 41 [2, 2, 1097, 313297451]
    ⟨p2, p2, p1097, p313297451⟩ (by decide +kernel)

theorem p1374941510857 : Nat.Prime 1374941510857 :=
  certified 1374941510857 10 41 [2, 2, 2, 3, 3, 12907, 1479539]
    ⟨p2, p2, p2, p3, p3, p12907, p1479539⟩ (by decide +kernel)

theorem p1375185418393 : Nat.Prime 1375185418393 :=
  certified 1375185418393 10 41 [2, 2, 2, 3, 3001, 19093433]
    ⟨p2, p2, p2, p3, p3001, p19093433⟩ (by decide +kernel)

theorem p1375537245811 : Nat.Prime 1375537245811 :=
  certified 1375537245811 12 41 [2, 3, 5, 7, 7, 7, 7, 13, 73, 20123]
    ⟨p2, p3, p5, p7, p7, p7, p7, p13, p73, p20123⟩ (by decide +kernel)

theorem p1375818740183 : Nat.Prime 1375818740183 :=
  certified 1375818740183 5 41 [2, 59, 20879, 558431]
    ⟨p2, p59, p20879, p558431⟩ (by decide +kernel)

theorem p1375959498143 : Nat.Prime 1375959498143 :=
  certified 1375959498143 5 41 [2, 613, 1122316067]
    ⟨p2, p613, p1122316067⟩ (by decide +kernel)

theorem p1376165956199 : Nat.Prime 1376165956199 :=
  certified 1376165956199 11 41 [2, 11, 62552998009]
    ⟨p2, p11, p62552998009⟩ (by decide +kernel)

theorem p1376212880633 : Nat.Prime 1376212880633 :=
  certified 1376212880633 3 41 [2, 2, 2, 97, 313, 937, 6047]
    ⟨p2, p2, p2, p97, p313, p937, p6047⟩ (by decide +kernel)

theorem p1376377122037 : Nat.Prime 1376377122037 :=
  certified 1376377122037 13 41 [2, 2, 3, 7, 83, 197414963]
    ⟨p2, p2, p3, p7, p83, p197414963⟩ (by decide +kernel)

theorem p1376592997079 : Nat.Prime 1376592997079 :=
  certified 1376592997079 11 41 [2, 13, 50951, 1039153]
    ⟨p2, p13, p50951, p1039153⟩ (by decide +kernel)

theorem p1377198478673 : Nat.Prime 1377198478673 :=
  certified 1377198478673 3 41 [2, 2, 2, 2, 17, 8629, 586769]
    ⟨p2, p2, p2, p2, p17, p8629, p586769⟩ (by decide +kernel)

theorem p1377813482797 : Nat.Prime 1377813482797 :=
  certified 1377813482797 2 41 [2, 2, 3, 191, 337, 1783799]
    ⟨p2, p2, p3, p191, p337, p1783799⟩ (by decide +kernel)

theorem p1377869825903 : Nat.Prime 1377869825903 :=
  certified 1377869825903 5 41 [2, 97, 7102421783]
    ⟨p2, p97, p7102421783⟩ (by decide +kernel)

theorem p1377874521229 : Nat.Prime 1377874521229 :=
  certified 1377874521229 7 41 [2, 2, 3, 53, 2166469373]
    ⟨p2, p2, p3, p53, p2166469373⟩ (by decide +kernel)

theorem p1378391054399 : Nat.Prime 1378391054399 :=
  certified 1378391054399 7 41 [2, 14627, 47118037]
    ⟨p2, p14627, p47118037⟩ (by decide +kernel)

theorem p1378489676101 : Nat.Prime 1378489676101 :=
  certified 1378489676101 2 41 [2, 2, 3, 5, 5, 4594965587]
    ⟨p2, p2, p3, p5, p5, p4594965587⟩ (by decide +kernel)

theorem p1378982838599 : Nat.Prime 1378982838599 :=
  certified 1378982838599 7 41 [2, 689491419299]
    ⟨p2, p689491419299⟩ (by decide +kernel)

theorem p1379269382917 : Nat.Prime 1379269382917 :=
  certified 1379269382917 5 41 [2, 2, 3, 29, 1291, 3070037]
    ⟨p2, p2, p3, p29, p1291, p3070037⟩ (by decide +kernel)

theorem p1379365824593 : Nat.Prime 1379365824593 :=
  certified 1379365824593 3 41 [2, 2, 2, 2, 7, 12315766291]
    ⟨p2, p2, p2, p2, p7, p12315766291⟩ (by decide +kernel)

theorem p1379419713167 : Nat.Prime 1379419713167 :=
  certified 1379419713167 5 41 [2, 11, 62700896053]
    ⟨p2, p11, p62700896053⟩ (by decide +kernel)

theorem p1379875451377 : Nat.Prime 1379875451377 :=
  certified 1379875451377 5 41 [2, 2, 2, 2, 3, 9311, 3087467]
    ⟨p2, p2, p2, p2, p3, p9311, p3087467⟩ (by decide +kernel)

theorem p1379889547781 : Nat.Prime 1379889547781 :=
  certified 1379889547781 2 41 [2, 2, 5, 12097, 5703437]
    ⟨p2, p2, p5, p12097, p5703437⟩ (by decide +kernel)

theorem p1379983524527 : Nat.Prime 1379983524527 :=
  certified 1379983524527 5 41 [2, 26821, 25725803]
    ⟨p2, p26821, p25725803⟩ (by decide +kernel)

theorem p1380068106149 : Nat.Prime 1380068106149 :=
  certified 1380068106149 2 41 [2, 2, 37, 9324784501]
    ⟨p2, p2, p37, p9324784501⟩ (by decide +kernel)

theorem p1380082203359 : Nat.Prime 1380082203359 :=
  certified 1380082203359 13 41 [2, 83, 8313748213]
    ⟨p2, p83, p8313748213⟩ (by decide +kernel)

theorem p1380350063509 : Nat.Prime 1380350063509 :=
  certified 1380350063509 2 41 [2, 2, 3, 13, 29, 305117167]
    ⟨p2, p2, p3, p13, p29, p305117167⟩ (by decide +kernel)

theorem p1380368861701 : Nat.Prime 1380368861701 :=
  certified 1380368861701 2 41 [2, 2, 3, 5, 5, 4601229539]
    ⟨p2, p2, p3, p5, p5, p4601229539⟩ (by decide +kernel)

theorem p1380561550633 : Nat.Prime 1380561550633 :=
  certified 1380561550633 5 41 [2, 2, 2, 3, 3, 11, 11, 53, 2989937]
    ⟨p2, p2, p2, p3, p3, p11, p11, p53, p2989937⟩ (by decide +kernel)

theorem p1380716651459 : Nat.Prime 1380716651459 :=
  certified 1380716651459 2 41 [2, 690358325729]
    ⟨p2, p690358325729⟩ (by decide +kernel)

theorem p1380791855039 : Nat.Prime 1380791855039 :=
  certified 1380791855039 7 41 [2, 690395927519]
    ⟨p2, p690395927519⟩ (by decide +kernel)

theorem p1380884344223 : Nat.Prime 1380884344223 :=
  certified 1380884344223 5 41 [2, 690442172111]
    ⟨p2, p690442172111⟩ (by decide +kernel)

theorem p1381196109023 : Nat.Prime 1381196109023 :=
  certified 1381196109023 5 41 [2, 157, 4398713723]
    ⟨p2, p157, p4398713723⟩ (by decide +kernel)

theorem p1381698774191 : Nat.Prime 1381698774191 :=
  certified 1381698774191 7 41 [2, 5, 7, 19738553917]
    ⟨p2, p5, p7, p19738553917⟩ (by decide +kernel)

theorem p1381722667921 : Nat.Prime 1381722667921 :=
  certified 1381722667921 11 41 [2, 2, 2, 2, 3, 3, 5, 7, 19, 491, 29387]
    ⟨p2, p2, p2, p2, p3, p3, p5, p7, p19, p491, p29387⟩ (by decide +kernel)

theorem p1381760283287 : Nat.Prime 1381760283287 :=
  certified 1381760283287 5 41 [2, 690880141643]
    ⟨p2, p690880141643⟩ (by decide +kernel)

theorem p1382075326679 : Nat.Prime 1382075326679 :=
  certified 1382075326679 11 41 [2, 691037663339]
    ⟨p2, p691037663339⟩ (by decide +kernel)

theorem p1382216408267 : Nat.Prime 1382216408267 :=
  certified 1382216408267 2 41 [2, 19, 52733, 689779]
    ⟨p2, p19, p52733, p689779⟩ (by decide +kernel)

theorem p1382522101171 : Nat.Prime 1382522101171 :=
  certified 1382522101171 3 41 [2, 3, 5, 7, 71, 92724487]
    ⟨p2, p3, p5, p7, p71, p92724487⟩ (by decide +kernel)

theorem p1382738458139 : Nat.Prime 1382738458139 :=
  certified 1382738458139 2 41 [2, 4397, 157236577]
    ⟨p2, p4397, p157236577⟩ (by decide +kernel)

theorem p1382832531667 : Nat.Prime 1382832531667 :=
  certified 1382832531667 13 41 [2, 3, 3, 17, 4519060561]
    ⟨p2, p3, p3, p17, p4519060561⟩ (by decide +kernel)

theorem p1383048912517 : Nat.Prime 1383048912517 :=
  certified 1383048912517 2 41 [2, 2, 3, 115254076043]
    ⟨p2, p2, p3, p115254076043⟩ (by decide +kernel)

theorem p1383415858949 : Nat.Prime 1383415858949 :=
  certified 1383415858949 2 41 [2, 2, 43, 42961, 187219]
    ⟨p2, p2, p43, p42961, p187219⟩ (by decide +kernel)

theorem p1384385206723 : Nat.Prime 1384385206723 :=
  certified 1384385206723 2 41 [2, 3, 7, 73, 451528117]
    ⟨p2, p3, p7, p73, p451528117⟩ (by decide +kernel)

theorem p1384460510159 : Nat.Prime 1384460510159 :=
  certified 1384460510159 11 41 [2, 11, 11, 5720911199]
    ⟨p2, p11, p11, p5720911199⟩ (by decide +kernel)

theorem p1384554642073 : Nat.Prime 1384554642073 :=
  certified 1384554642073 5 41 [2, 2, 2, 3, 7, 84047, 98057]
    ⟨p2, p2, p2, p3, p7, p84047, p98057⟩ (by decide +kernel)

theorem p1385048888107 : Nat.Prime 1385048888107 :=
  certified 1385048888107 3 41 [2, 3, 13, 673, 26384899]
    ⟨p2, p3, p13, p673, p26384899⟩ (by decide +kernel)

theorem p1385119501901 : Nat.Prime 1385119501901 :=
  certified 1385119501901 2 41 [2, 2, 5, 5, 47, 294706277]
    ⟨p2, p2, p5, p5, p47, p294706277⟩ (by decide +kernel)

theorem p1385373725867 : Nat.Prime 1385373725867 :=
  certified 1385373725867 2 41 [2, 13, 53283604841]
    ⟨p2, p13, p53283604841⟩ (by decide +kernel)

theorem p1385375003123 : Nat.Prime 1385375003123 :=
  certified 1385375003123 2 41 [2, 11, 8501, 7407551]
    ⟨p2, p11, p8501, p7407551⟩ (by decide +kernel)

theorem p1385392558727 : Nat.Prime 1385392558727 :=
  certified 1385392558727 5 41 [2, 11, 62972389033]
    ⟨p2, p11, p62972389033⟩ (by decide +kernel)

theorem p1385491524479 : Nat.Prime 1385491524479 :=
  certified 1385491524479 29 41 [2, 47, 167, 88259111]
    ⟨p2, p47, p167, p88259111⟩ (by decide +kernel)

theorem p1385844573917 : Nat.Prime 1385844573917 :=
  certified 1385844573917 2 41 [2, 2, 11, 31496467589]
    ⟨p2, p2, p11, p31496467589⟩ (by decide +kernel)

theorem p1385886954157 : Nat.Prime 1385886954157 :=
  certified 1385886954157 2 41 [2, 2, 3, 727, 158859119]
    ⟨p2, p2, p3, p727, p158859119⟩ (by decide +kernel)

theorem p1385981133913 : Nat.Prime 1385981133913 :=
  certified 1385981133913 5 41 [2, 2, 2, 3, 3, 47, 19079, 21467]
    ⟨p2, p2, p2, p3, p3, p47, p19079, p21467⟩ (by decide +kernel)

theorem p1386014098657 : Nat.Prime 1386014098657 :=
  certified 1386014098657 7 41 [2, 2, 2, 2, 2, 3, 11, 59, 907, 24527]
    ⟨p2, p2, p2, p2, p2, p3, p11, p59, p907, p24527⟩ (by decide +kernel)

theorem p1386536864981 : Nat.Prime 1386536864981 :=
  certified 1386536864981 2 41 [2, 2, 5, 69326843249]
    ⟨p2, p2, p5, p69326843249⟩ (by decide +kernel)

theorem p1386574545779 : Nat.Prime 1386574545779 :=
  certified 1386574545779 2 41 [2, 149069, 4650781]
    ⟨p2, p149069, p4650781⟩ (by decide +kernel)

theorem p1386899562709 : Nat.Prime 1386899562709 :=
  certified 1386899562709 6 41 [2, 2, 3, 3, 11, 29, 120767987]
    ⟨p2, p2, p3, p3, p11, p29, p120767987⟩ (by decide +kernel)

theorem p1387017332087 : Nat.Prime 1387017332087 :=
  certified 1387017332087 5 41 [2, 693508666043]
    ⟨p2, p693508666043⟩ (by decide +kernel)

theorem p1387125683947 : Nat.Prime 1387125683947 :=
  certified 1387125683947 2 41 [2, 3, 3, 3517, 21911441]
    ⟨p2, p3, p3, p3517, p21911441⟩ (by decide +kernel)

theorem p1388218863517 : Nat.Prime 1388218863517 :=
  certified 1388218863517 6 41 [2, 2, 3, 17, 23, 823, 359501]
    ⟨p2, p2, p3, p17, p23, p823, p359501⟩ (by decide +kernel)

theorem p1388228289299 : Nat.Prime 1388228289299 :=
  certified 1388228289299 2 41 [2, 277, 1429, 1753553]
    ⟨p2, p277, p1429, p1753553⟩ (by decide +kernel)

theorem p1388572354067 : Nat.Prime 1388572354067 :=
  certified 1388572354067 2 41 [2, 1009, 688093337]
    ⟨p2, p1009, p688093337⟩ (by decide +kernel)

theorem p1388737331797 : Nat.Prime 1388737331797 :=
  certified 1388737331797 2 41 [2, 2, 3, 115728110983]
    ⟨p2, p2, p3, p115728110983⟩ (by decide +kernel)

theorem p1388822180279 : Nat.Prime 1388822180279 :=
  certified 1388822180279 7 41 [2, 13, 193, 276768071]
    ⟨p2, p13, p193, p276768071⟩ (by decide +kernel)

theorem p1388949459917 : Nat.Prime 1388949459917 :=
  certified 1388949459917 2 41 [2, 2, 16001, 21700979]
    ⟨p2, p2, p16001, p21700979⟩ (by decide +kernel)

theorem p1388977745381 : Nat.Prime 1388977745381 :=
  certified 1388977745381 2 41 [2, 2, 5, 69448887269]
    ⟨p2, p2, p5, p69448887269⟩ (by decide +kernel)

theorem p1388992779719 : Nat.Prime 1388992779719 :=
  certified 1388992779719 23 41 [2, 61, 1861, 6117779]
    ⟨p2, p61, p1861, p6117779⟩ (by decide +kernel)

theorem p1389194606857 : Nat.Prime 1389194606857 :=
  certified 1389194606857 11 41 [2, 2, 2, 3, 7, 7, 19, 211, 294659]
    ⟨p2, p2, p2, p3, p7, p7, p19, p211, p294659⟩ (by decide +kernel)

theorem p1389260611559 : Nat.Prime 1389260611559 :=
  certified 1389260611559 7 41 [2, 694630305779]
    ⟨p2, p694630305779⟩ (by decide +kernel)

theorem p1389307758499 : Nat.Prime 1389307758499 :=
  certified 1389307758499 2 41 [2, 3, 3, 11, 17, 17, 67, 362377]
    ⟨p2, p3, p3, p11, p17, p17, p67, p362377⟩ (by decide +kernel)

theorem p1389972618817 : Nat.Prime 1389972618817 :=
  certified 1389972618817 5 41 [2, 2, 2, 2, 2, 2, 3, 29, 12281, 20327]
    ⟨p2, p2, p2, p2, p2, p2, p3, p29, p12281, p20327⟩ (by decide +kernel)

theorem p1390703676959 : Nat.Prime 1390703676959 :=
  certified 1390703676959 7 41 [2, 59, 11785624381]
    ⟨p2, p59, p11785624381⟩ (by decide +kernel)

theorem p1390813444019 : Nat.Prime 1390813444019 :=
  certified 1390813444019 2 41 [2, 695406722009]
    ⟨p2, p695406722009⟩ (by decide +kernel)

theorem p1390835759567 : Nat.Prime 1390835759567 :=
  certified 1390835759567 5 41 [2, 11, 311, 203279123]
    ⟨p2, p11, p311, p203279123⟩ (by decide +kernel)

theorem p1390944252757 : Nat.Prime 1390944252757 :=
  certified 1390944252757 2 41 [2, 2, 3, 241, 480962743]
    ⟨p2, p2, p3, p241, p480962743⟩ (by decide +kernel)

theorem p1391340561379 : Nat.Prime 1391340561379 :=
  certified 1391340561379 2 41 [2, 3, 17, 17, 23, 34886429]
    ⟨p2, p3, p17, p17, p23, p34886429⟩ (by decide +kernel)

theorem p1391387743657 : Nat.Prime 1391387743657 :=
  certified 1391387743657 10 41 [2, 2, 2, 3, 3, 19324829773]
    ⟨p2, p2, p2, p3, p3, p19324829773⟩ (by decide +kernel)

theorem p1391552888861 : Nat.Prime 1391552888861 :=
  certified 1391552888861 3 41 [2, 2, 5, 69577644443]
    ⟨p2, p2, p5, p69577644443⟩ (by decide +kernel)

theorem p1391637824149 : Nat.Prime 1391637824149 :=
  certified 1391637824149 2 41 [2, 2, 3, 11, 13, 810977753]
    ⟨p2, p2, p3, p11, p13, p810977753⟩ (by decide +kernel)

theorem p1391769951119 : Nat.Prime 1391769951119 :=
  certified 1391769951119 7 41 [2, 17, 61, 671055907]
    ⟨p2, p17, p61, p671055907⟩ (by decide +kernel)

theorem p1392038943397 : Nat.Prime 1392038943397 :=
  certified 1392038943397 2 41 [2, 2, 3, 101, 277, 4146379]
    ⟨p2, p2, p3, p101, p277, p4146379⟩ (by decide +kernel)

theorem p1392345720527 : Nat.Prime 1392345720527 :=
  certified 1392345720527 5 41 [2, 71, 5279, 1857407]
    ⟨p2, p71, p5279, p1857407⟩ (by decide +kernel)

theorem p1392378759697 : Nat.Prime 1392378759697 :=
  certified 1392378759697 5 41 [2, 2, 2, 2, 3, 29007890827]
    ⟨p2, p2, p2, p2, p3, p29007890827⟩ (by decide +kernel)

theorem p1392633646757 : Nat.Prime 1392633646757 :=
  certified 1392633646757 5 41 [2, 2, 11, 19, 1665829721]
    ⟨p2, p2, p11, p19, p1665829721⟩ (by decide +kernel)

theorem p1392676133467 : Nat.Prime 1392676133467 :=
  certified 1392676133467 2 41 [2, 3, 17, 13653687583]
    ⟨p2, p3, p17, p13653687583⟩ (by decide +kernel)

theorem p1393270976107 : Nat.Prime 1393270976107 :=
  certified 1393270976107 5 41 [2, 3, 3, 19, 4073891743]
    ⟨p2, p3, p3, p19, p4073891743⟩ (by decide +kernel)

theorem p1393667607841 : Nat.Prime 1393667607841 :=
  certified 1393667607841 7 41 [2, 2, 2, 2, 2, 3, 5, 17, 4919, 34721]
    ⟨p2, p2, p2, p2, p2, p3, p5, p17, p4919, p34721⟩ (by decide +kernel)

theorem p1393762052759 : Nat.Prime 1393762052759 :=
  certified 1393762052759 13 41 [2, 31, 22480033109]
    ⟨p2, p31, p22480033109⟩ (by decide +kernel)

theorem p1394035960061 : Nat.Prime 1394035960061 :=
  certified 1394035960061 3 41 [2, 2, 5, 6007, 11603429]
    ⟨p2, p2, p5, p6007, p11603429⟩ (by decide +kernel)

theorem p1394187093023 : Nat.Prime 1394187093023 :=
  certified 1394187093023 5 41 [2, 3169, 219972719]
    ⟨p2, p3169, p219972719⟩ (by decide +kernel)

theorem p1394470489067 : Nat.Prime 1394470489067 :=
  certified 1394470489067 2 41 [2, 452087, 1542259]
    ⟨p2, p452087, p1542259⟩ (by decide +kernel)

theorem p1394711398363 : Nat.Prime 1394711398363 :=
  certified 1394711398363 2 41 [2, 3, 73, 107, 29759557]
    ⟨p2, p3, p73, p107, p29759557⟩ (by decide +kernel)

theorem p1394853119459 : Nat.Prime 1394853119459 :=
  certified 1394853119459 2 41 [2, 31, 53, 424483603]
    ⟨p2, p31, p53, p424483603⟩ (by decide +kernel)

theorem p1395122409397 : Nat.Prime 1395122409397 :=
  certified 1395122409397 6 41 [2, 2, 3, 3, 3, 337, 38331751]
    ⟨p2, p2, p3, p3, p3, p337, p38331751⟩ (by decide +kernel)

theorem p1395164931221 : Nat.Prime 1395164931221 :=
  certified 1395164931221 2 41 [2, 2, 5, 69758246561]
    ⟨p2, p2, p5, p69758246561⟩ (by decide +kernel)

theorem p1395490953403 : Nat.Prime 1395490953403 :=
  certified 1395490953403 12 41 [2, 3, 3, 3, 7, 13, 283982693]
    ⟨p2, p3, p3, p3, p7, p13, p283982693⟩ (by decide +kernel)

theorem p1396488156307 : Nat.Prime 1396488156307 :=
  certified 1396488156307 3 41 [2, 3, 232748026051]
    ⟨p2, p3, p232748026051⟩ (by decide +kernel)

theorem p1396840793849 : Nat.Prime 1396840793849 :=
  certified 1396840793849 3 41 [2, 2, 2, 174605099231]
    ⟨p2, p2, p2, p174605099231⟩ (by decide +kernel)

theorem p1396951432319 : Nat.Prime 1396951432319 :=
  certified 1396951432319 7 41 [2, 13, 163, 329625161]
    ⟨p2, p13, p163, p329625161⟩ (by decide +kernel)

theorem p1397079084139 : Nat.Prime 1397079084139 :=
  certified 1397079084139 2 41 [2, 3, 163, 1428506221]
    ⟨p2, p3, p163, p1428506221⟩ (by decide +kernel)

theorem p1397225653771 : Nat.Prime 1397225653771 :=
  certified 1397225653771 10 41 [2, 3, 5, 5021, 9275879]
    ⟨p2, p3, p5, p5021, p9275879⟩ (by decide +kernel)

theorem p1397778903743 : Nat.Prime 1397778903743 :=
  certified 1397778903743 5 41 [2, 13, 53760727067]
    ⟨p2, p13, p53760727067⟩ (by decide +kernel)

theorem p1397934969469 : Nat.Prime 1397934969469 :=
  certified 1397934969469 6 41 [2, 2, 3, 5261, 22143049]
    ⟨p2, p2, p3, p5261, p22143049⟩ (by decide +kernel)

theorem p1397958616441 : Nat.Prime 1397958616441 :=
  certified 1397958616441 22 41 [2, 2, 2, 3, 3, 5, 31, 1907, 65687]
    ⟨p2, p2, p2, p3, p3, p5, p31, p1907, p65687⟩ (by decide +kernel)

theorem p1398062665387 : Nat.Prime 1398062665387 :=
  certified 1398062665387 2 41 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 89, 133013]
    ⟨p2, p3, p3, p3, p3, p3, p3, p3, p3, p3, p3, p89, p133013⟩ (by decide +kernel)

theorem p1398161988719 : Nat.Prime 1398161988719 :=
  certified 1398161988719 11 41 [2, 11, 11, 107, 157, 239, 1439]
    ⟨p2, p11, p11, p107, p157, p239, p1439⟩ (by decide +kernel)

theorem p1398284965079 : Nat.Prime 1398284965079 :=
  certified 1398284965079 7 41 [2, 699142482539]
    ⟨p2, p699142482539⟩ (by decide +kernel)

theorem p1398355915433 : Nat.Prime 1398355915433 :=
  certified 1398355915433 3 41 [2, 2, 2, 7, 157, 269, 591259]
    ⟨p2, p2, p2, p7, p157, p269, p591259⟩ (by decide +kernel)

theorem p1398417407207 : Nat.Prime 1398417407207 :=
  certified 1398417407207 5 41 [2, 174481, 4007363]
    ⟨p2, p174481, p4007363⟩ (by decide +kernel)

theorem p1398772193789 : Nat.Prime 1398772193789 :=
  certified 1398772193789 2 41 [2, 2, 8081, 43273487]
    ⟨p2, p2, p8081, p43273487⟩ (by decide +kernel)

theorem p1399226385937 : Nat.Prime 1399226385937 :=
  certified 1399226385937 5 41 [2, 2, 2, 2, 3, 97, 179, 1678889]
    ⟨p2, p2, p2, p2, p3, p97, p179, p1678889⟩ (by decide +kernel)

theorem p1399292628793 : Nat.Prime 1399292628793 :=
  certified 1399292628793 5 41 [2, 2, 2, 3, 691, 84376063]
    ⟨p2, p2, p2, p3, p691, p84376063⟩ (by decide +kernel)

theorem p1399297360499 : Nat.Prime 1399297360499 :=
  certified 1399297360499 2 41 [2, 699648680249]
    ⟨p2, p699648680249⟩ (by decide +kernel)

theorem p1399410922919 : Nat.Prime 1399410922919 :=
  certified 1399410922919 7 41 [2, 59, 15217, 779353]
    ⟨p2, p59, p15217, p779353⟩ (by decide +kernel)

theorem p1399732708547 : Nat.Prime 1399732708547 :=
  certified 1399732708547 2 41 [2, 699866354273]
    ⟨p2, p699866354273⟩ (by decide +kernel)

theorem p1399993003307 : Nat.Prime 1399993003307 :=
  certified 1399993003307 2 41 [2, 37, 83, 227937643]
    ⟨p2, p37, p83, p227937643⟩ (by decide +kernel)

theorem p1400106594119 : Nat.Prime 1400106594119 :=
  certified 1400106594119 7 41 [2, 83, 8434377073]
    ⟨p2, p83, p8434377073⟩ (by decide +kernel)

theorem p1400149191797 : Nat.Prime 1400149191797 :=
  certified 1400149191797 2 41 [2, 2, 179, 499, 3918869]
    ⟨p2, p2, p179, p499, p3918869⟩ (by decide +kernel)

theorem p1400418992429 : Nat.Prime 1400418992429 :=
  certified 1400418992429 2 41 [2, 2, 350104748107]
    ⟨p2, p2, p350104748107⟩ (by decide +kernel)

theorem p1400428459439 : Nat.Prime 1400428459439 :=
  certified 1400428459439 7 41 [2, 1951, 358900169]
    ⟨p2, p1951, p358900169⟩ (by decide +kernel)

theorem p1400798198573 : Nat.Prime 1400798198573 :=
  certified 1400798198573 2 41 [2, 2, 350199549643]
    ⟨p2, p2, p350199549643⟩ (by decide +kernel)

theorem p1401238020059 : Nat.Prime 1401238020059 :=
  certified 1401238020059 2 41 [2, 55823, 12550723]
    ⟨p2, p55823, p12550723⟩ (by decide +kernel)

theorem p1401313780421 : Nat.Prime 1401313780421 :=
  certified 1401313780421 3 41 [2, 2, 5, 227, 308659423]
    ⟨p2, p2, p5, p227, p308659423⟩ (by decide +kernel)

theorem p1401564751109 : Nat.Prime 1401564751109 :=
  certified 1401564751109 2 41 [2, 2, 109, 503, 6390851]
    ⟨p2, p2, p109, p503, p6390851⟩ (by decide +kernel)

theorem p1401995711293 : Nat.Prime 1401995711293 :=
  certified 1401995711293 5 41 [2, 2, 3, 11, 10621179631]
    ⟨p2, p2, p3, p11, p10621179631⟩ (by decide +kernel)

theorem p1402076232629 : Nat.Prime 1402076232629 :=
  certified 1402076232629 2 41 [2, 2, 350519058157]
    ⟨p2, p2, p350519058157⟩ (by decide +kernel)

theorem p1402137806159 : Nat.Prime 1402137806159 :=
  certified 1402137806159 23 41 [2, 59, 479, 24806939]
    ⟨p2, p59, p479, p24806939⟩ (by decide +kernel)

theorem p1402265693833 : Nat.Prime 1402265693833 :=
  certified 1402265693833 10 41 [2, 2, 2, 3, 58427737243]
    ⟨p2, p2, p2, p3, p58427737243⟩ (by decide +kernel)

theorem p1402715715547 : Nat.Prime 1402715715547 :=
  certified 1402715715547 5 41 [2, 3, 739, 316354469]
    ⟨p2, p3, p739, p316354469⟩ (by decide +kernel)

theorem p1402829416909 : Nat.Prime 1402829416909 :=
  certified 1402829416909 11 41 [2, 2, 3, 3, 57139, 681977]
    ⟨p2, p2, p3, p3, p57139, p681977⟩ (by decide +kernel)

theorem p1402872056039 : Nat.Prime 1402872056039 :=
  certified 1402872056039 11 41 [2, 37, 61, 310782467]
    ⟨p2, p37, p61, p310782467⟩ (by decide +kernel)

theorem p1403161071581 : Nat.Prime 1403161071581 :=
  certified 1403161071581 2 41 [2, 2, 5, 70158053579]
    ⟨p2, p2, p5, p70158053579⟩ (by decide +kernel)

theorem p1403298482869 : Nat.Prime 1403298482869 :=
  certified 1403298482869 2 41 [2, 2, 3, 3, 3, 3, 3, 23, 62770553]
    ⟨p2, p2, p3, p3, p3, p3, p3, p23, p62770553⟩ (by decide +kernel)

theorem p1403445378229 : Nat.Prime 1403445378229 :=
  certified 1403445378229 2 41 [2, 2, 3, 17, 53, 129804419]
    ⟨p2, p2, p3, p17, p53, p129804419⟩ (by decide +kernel)

theorem p1403942983973 : Nat.Prime 1403942983973 :=
  certified 1403942983973 2 41 [2, 2, 173, 2028819341]
    ⟨p2, p2, p173, p2028819341⟩ (by decide +kernel)

theorem p1404127831679 : Nat.Prime 1404127831679 :=
  certified 1404127831679 11 41 [2, 11, 13, 4909537873]
    ⟨p2, p11, p13, p4909537873⟩ (by decide +kernel)

theorem p1404372358379 : Nat.Prime 1404372358379 :=
  certified 1404372358379 2 41 [2, 11, 4441, 14374039]
    ⟨p2, p11, p4441, p14374039⟩ (by decide +kernel)

theorem p1404393275029 : Nat.Prime 1404393275029 :=
  certified 1404393275029 6 41 [2, 2, 3, 127, 921517897]
    ⟨p2, p2, p3, p127, p921517897⟩ (by decide +kernel)

theorem p1404407495759 : Nat.Prime 1404407495759 :=
  certified 1404407495759 7 41 [2, 73, 9619229423]
    ⟨p2, p73, p9619229423⟩ (by decide +kernel)

theorem p1404492822767 : Nat.Prime 1404492822767 :=
  certified 1404492822767 5 41 [2, 11, 63840582853]
    ⟨p2, p11, p63840582853⟩ (by decide +kernel)

theorem p1404649261987 : Nat.Prime 1404649261987 :=
  certified 1404649261987 3 41 [2, 3, 67, 139, 25137787]
    ⟨p2, p3, p67, p139, p25137787⟩ (by decide +kernel)

theorem p1404796226927 : Nat.Prime 1404796226927 :=
  certified 1404796226927 5 41 [2, 337, 601, 3467999]
    ⟨p2, p337, p601, p3467999⟩ (by decide +kernel)

theorem p1404952684229 : Nat.Prime 1404952684229 :=
  certified 1404952684229 2 41 [2, 2, 12659, 27746123]
    ⟨p2, p2, p12659, p27746123⟩ (by decide +kernel)

theorem p1405004838239 : Nat.Prime 1405004838239 :=
  certified 1405004838239 7 41 [2, 1117, 628918907]
    ⟨p2, p1117, p628918907⟩ (by decide +kernel)

theorem p1405094924669 : Nat.Prime 1405094924669 :=
  certified 1405094924669 2 41 [2, 2, 6073, 57841879]
    ⟨p2, p2, p6073, p57841879⟩ (by decide +kernel)

theorem p1405118632103 : Nat.Prime 1405118632103 :=
  certified 1405118632103 5 41 [2, 37, 409, 46425647]
    ⟨p2, p37, p409, p46425647⟩ (by decide +kernel)

theorem p1405550142097 : Nat.Prime 1405550142097 :=
  certified 1405550142097 5 41 [2, 2, 2, 2, 3, 349, 83903423]
    ⟨p2, p2, p2, p2, p3, p349, p83903423⟩ (by decide +kernel)

theorem p1405758808589 : Nat.Prime 1405758808589 :=
  certified 1405758808589 2 41 [2, 2, 43, 8173016329]
    ⟨p2, p2, p43, p8173016329⟩ (by decide +kernel)

theorem p1405787264261 : Nat.Prime 1405787264261 :=
  certified 1405787264261 2 41 [2, 2, 5, 70289363213]
    ⟨p2, p2, p5, p70289363213⟩ (by decide +kernel)

theorem p1405891603757 : Nat.Prime 1405891603757 :=
  certified 1405891603757 2 41 [2, 2, 41, 127, 67500077]
    ⟨p2, p2, p41, p127, p67500077⟩ (by decide +kernel)

theorem p1406226549671 : Nat.Prime 1406226549671 :=
  certified 1406226549671 11 41 [2, 5, 140622654967]
    ⟨p2, p5, p140622654967⟩ (by decide +kernel)

theorem p1406242594181 : Nat.Prime 1406242594181 :=
  certified 1406242594181 2 41 [2, 2, 5, 70312129709]
    ⟨p2, p2, p5, p70312129709⟩ (by decide +kernel)

theorem p1406243320073 : Nat.Prime 1406243320073 :=
  certified 1406243320073 3 41 [2, 2, 2, 29, 7187, 843383]
    ⟨p2, p2, p2, p29, p7187, p843383⟩ (by decide +kernel)

theorem p1406432336377 : Nat.Prime 1406432336377 :=
  certified 1406432336377 5 41 [2, 2, 2, 3, 58601347349]
    ⟨p2, p2, p2, p3, p58601347349⟩ (by decide +kernel)

theorem p1406930993393 : Nat.Prime 1406930993393 :=
  certified 1406930993393 3 41 [2, 2, 2, 2, 83, 1059435989]
    ⟨p2, p2, p2, p2, p83, p1059435989⟩ (by decide +kernel)

theorem p1406996896517 : Nat.Prime 1406996896517 :=
  certified 1406996896517 2 41 [2, 2, 41, 8579249369]
    ⟨p2, p2, p41, p8579249369⟩ (by decide +kernel)

theorem p1407877238219 : Nat.Prime 1407877238219 :=
  certified 1407877238219 2 41 [2, 11, 63994419919]
    ⟨p2, p11, p63994419919⟩ (by decide +kernel)

theorem p1408591559041 : Nat.Prime 1408591559041 :=
  certified 1408591559041 17 41 [2, 2, 2, 2, 2, 2, 2, 3, 5, 733641437]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p733641437⟩ (by decide +kernel)

theorem p1408805198699 : Nat.Prime 1408805198699 :=
  certified 1408805198699 2 41 [2, 131, 5377119079]
    ⟨p2, p131, p5377119079⟩ (by decide +kernel)

theorem p1408881163199 : Nat.Prime 1408881163199 :=
  certified 1408881163199 11 41 [2, 31, 22723889729]
    ⟨p2, p31, p22723889729⟩ (by decide +kernel)

theorem p1408990366079 : Nat.Prime 1408990366079 :=
  certified 1408990366079 7 41 [2, 704495183039]
    ⟨p2, p704495183039⟩ (by decide +kernel)

theorem p1409246771237 : Nat.Prime 1409246771237 :=
  certified 1409246771237 2 41 [2, 2, 29663, 11877143]
    ⟨p2, p2, p29663, p11877143⟩ (by decide +kernel)

theorem p1409721658487 : Nat.Prime 1409721658487 :=
  certified 1409721658487 5 41 [2, 704860829243]
    ⟨p2, p704860829243⟩ (by decide +kernel)

theorem p1409778650261 : Nat.Prime 1409778650261 :=
  certified 1409778650261 2 41 [2, 2, 5, 5569, 12657377]
    ⟨p2, p2, p5, p5569, p12657377⟩ (by decide +kernel)

theorem p1410605160719 : Nat.Prime 1410605160719 :=
  certified 1410605160719 23 41 [2, 13, 73, 181, 4106111]
    ⟨p2, p13, p73, p181, p4106111⟩ (by decide +kernel)

theorem p1410747686977 : Nat.Prime 1410747686977 :=
  certified 1410747686977 7 41 [2, 2, 2, 2, 2, 2, 3, 37117, 197959]
    ⟨p2, p2, p2, p2, p2, p2, p3, p37117, p197959⟩ (by decide +kernel)

theorem p1410913976741 : Nat.Prime 1410913976741 :=
  certified 1410913976741 2 41 [2, 2, 5, 419, 168366823]
    ⟨p2, p2, p5, p419, p168366823⟩ (by decide +kernel)

theorem p1410961489919 : Nat.Prime 1410961489919 :=
  certified 1410961489919 7 41 [2, 37019, 19057261]
    ⟨p2, p37019, p19057261⟩ (by decide +kernel)

theorem p1411298856307 : Nat.Prime 1411298856307 :=
  certified 1411298856307 2 41 [2, 3, 3, 19, 4126604843]
    ⟨p2, p3, p3, p19, p4126604843⟩ (by decide +kernel)

theorem p1411360632047 : Nat.Prime 1411360632047 :=
  certified 1411360632047 5 41 [2, 47, 1583, 9484823]
    ⟨p2, p47, p1583, p9484823⟩ (by decide +kernel)

theorem p1411460426399 : Nat.Prime 1411460426399 :=
  certified 1411460426399 7 41 [2, 11, 23, 83, 33607801]
    ⟨p2, p11, p23, p83, p33607801⟩ (by decide +kernel)

theorem p1411512701029 : Nat.Prime 1411512701029 :=
  certified 1411512701029 6 41 [2, 2, 3, 17, 23, 300833909]
    ⟨p2, p2, p3, p17, p23, p300833909⟩ (by decide +kernel)

theorem p1411883403527 : Nat.Prime 1411883403527 :=
  certified 1411883403527 5 41 [2, 61, 11572814783]
    ⟨p2, p61, p11572814783⟩ (by decide +kernel)

theorem p1412002228277 : Nat.Prime 1412002228277 :=
  certified 1412002228277 2 41 [2, 2, 54403, 6488623]
    ⟨p2, p2, p54403, p6488623⟩ (by decide +kernel)

theorem p1412073526079 : Nat.Prime 1412073526079 :=
  certified 1412073526079 13 41 [2, 198937, 3549047]
    ⟨p2, p198937, p3549047⟩ (by decide +kernel)

theorem p1412268415277 : Nat.Prime 1412268415277 :=
  certified 1412268415277 2 41 [2, 2, 353067103819]
    ⟨p2, p2, p353067103819⟩ (by decide +kernel)

theorem p1412325458389 : Nat.Prime 1412325458389 :=
  certified 1412325458389 2 41 [2, 2, 3, 3, 13, 461, 6546181]
    ⟨p2, p2, p3, p3, p13, p461, p6546181⟩ (by decide +kernel)

theorem p1412430040841 : Nat.Prime 1412430040841 :=
  certified 1412430040841 3 41 [2, 2, 2, 5, 7, 13, 653, 594227]
    ⟨p2, p2, p2, p5, p7, p13, p653, p594227⟩ (by decide +kernel)

theorem p1412558397113 : Nat.Prime 1412558397113 :=
  certified 1412558397113 3 41 [2, 2, 2, 37, 41, 7247, 16061]
    ⟨p2, p2, p2, p37, p41, p7247, p16061⟩ (by decide +kernel)

theorem p1412596429703 : Nat.Prime 1412596429703 :=
  certified 1412596429703 5 41 [2, 23, 71, 7703, 56149]
    ⟨p2, p23, p71, p7703, p56149⟩ (by decide +kernel)

theorem p1412772337033 : Nat.Prime 1412772337033 :=
  certified 1412772337033 10 41 [2, 2, 2, 3, 7, 37, 59, 1439, 2677]
    ⟨p2, p2, p2, p3, p7, p37, p59, p1439, p2677⟩ (by decide +kernel)

theorem p1412895954389 : Nat.Prime 1412895954389 :=
  certified 1412895954389 2 41 [2, 2, 353223988597]
    ⟨p2, p2, p353223988597⟩ (by decide +kernel)

theorem p1413523632877 : Nat.Prime 1413523632877 :=
  certified 1413523632877 2 41 [2, 2, 3, 25867, 4553819]
    ⟨p2, p2, p3, p25867, p4553819⟩ (by decide +kernel)

theorem p1413556922759 : Nat.Prime 1413556922759 :=
  certified 1413556922759 7 41 [2, 706778461379]
    ⟨p2, p706778461379⟩ (by decide +kernel)

theorem p1413666306527 : Nat.Prime 1413666306527 :=
  certified 1413666306527 5 41 [2, 706833153263]
    ⟨p2, p706833153263⟩ (by decide +kernel)

theorem p1413699598061 : Nat.Prime 1413699598061 :=
  certified 1413699598061 10 41 [2, 2, 5, 70684979903]
    ⟨p2, p2, p5, p70684979903⟩ (by decide +kernel)

theorem p1413799474921 : Nat.Prime 1413799474921 :=
  certified 1413799474921 23 41 [2, 2, 2, 3, 5, 7, 19, 149, 594523]
    ⟨p2, p2, p2, p3, p5, p7, p19, p149, p594523⟩ (by decide +kernel)

theorem p1413942162629 : Nat.Prime 1413942162629 :=
  certified 1413942162629 2 41 [2, 2, 37, 331, 28863031]
    ⟨p2, p2, p37, p331, p28863031⟩ (by decide +kernel)

theorem p1414498712903 : Nat.Prime 1414498712903 :=
  certified 1414498712903 5 41 [2, 11, 64295396041]
    ⟨p2, p11, p64295396041⟩ (by decide +kernel)

theorem p1414679496389 : Nat.Prime 1414679496389 :=
  certified 1414679496389 2 41 [2, 2, 17, 63709, 326549]
    ⟨p2, p2, p17, p63709, p326549⟩ (by decide +kernel)

theorem p1414841259829 : Nat.Prime 1414841259829 :=
  certified 1414841259829 2 41 [2, 2, 3, 7393, 15947983]
    ⟨p2, p2, p3, p7393, p15947983⟩ (by decide +kernel)

theorem p1414869807227 : Nat.Prime 1414869807227 :=
  certified 1414869807227 2 41 [2, 125941, 5617193]
    ⟨p2, p125941, p5617193⟩ (by decide +kernel)

theorem p1415069638583 : Nat.Prime 1415069638583 :=
  certified 1415069638583 5 41 [2, 707534819291]
    ⟨p2, p707534819291⟩ (by decide +kernel)

theorem p1416169020821 : Nat.Prime 1416169020821 :=
  certified 1416169020821 2 41 [2, 2, 5, 13499, 5245459]
    ⟨p2, p2, p5, p13499, p5245459⟩ (by decide +kernel)

theorem p1416211862183 : Nat.Prime 1416211862183 :=
  certified 1416211862183 10 41 [2, 13, 419, 129999253]
    ⟨p2, p13, p419, p129999253⟩ (by decide +kernel)

theorem p1416292786553 : Nat.Prime 1416292786553 :=
  certified 1416292786553 5 41 [2, 2, 2, 7, 19, 2237, 595039]
    ⟨p2, p2, p2, p7, p19, p2237, p595039⟩ (by decide +kernel)

theorem p1416454642013 : Nat.Prime 1416454642013 :=
  certified 1416454642013 2 41 [2, 2, 587, 12953, 46573]
    ⟨p2, p2, p587, p12953, p46573⟩ (by decide +kernel)

theorem p1416922830203 : Nat.Prime 1416922830203 :=
  certified 1416922830203 2 41 [2, 11, 29, 151, 14707829]
    ⟨p2, p11, p29, p151, p14707829⟩ (by decide +kernel)

theorem p1416954548693 : Nat.Prime 1416954548693 :=
  certified 1416954548693 2 41 [2, 2, 230143, 1539211]
    ⟨p2, p2, p230143, p1539211⟩ (by decide +kernel)

theorem p1417368821053 : Nat.Prime 1417368821053 :=
  certified 1417368821053 5 41 [2, 2, 3, 118114068421]
    ⟨p2, p2, p3, p118114068421⟩ (by decide +kernel)

theorem p1417497404381 : Nat.Prime 1417497404381 :=
  certified 1417497404381 2 41 [2, 2, 5, 70874870219]
    ⟨p2, p2, p5, p70874870219⟩ (by decide +kernel)

theorem p1417619844731 : Nat.Prime 1417619844731 :=
  certified 1417619844731 2 41 [2, 5, 5227, 27121099]
    ⟨p2, p5, p5227, p27121099⟩ (by decide +kernel)

theorem p1417764108599 : Nat.Prime 1417764108599 :=
  certified 1417764108599 11 41 [2, 433, 1637141003]
    ⟨p2, p433, p1637141003⟩ (by decide +kernel)

theorem p1417811736959 : Nat.Prime 1417811736959 :=
  certified 1417811736959 7 41 [2, 37, 2927, 6545821]
    ⟨p2, p37, p2927, p6545821⟩ (by decide +kernel)

theorem p1417842117299 : Nat.Prime 1417842117299 :=
  certified 1417842117299 2 41 [2, 1061, 668163109]
    ⟨p2, p1061, p668163109⟩ (by decide +kernel)

theorem p1418026074461 : Nat.Prime 1418026074461 :=
  certified 1418026074461 2 41 [2, 2, 5, 98663, 718621]
    ⟨p2, p2, p5, p98663, p718621⟩ (by decide +kernel)

theorem p1418092760507 : Nat.Prime 1418092760507 :=
  certified 1418092760507 2 41 [2, 709046380253]
    ⟨p2, p709046380253⟩ (by decide +kernel)

theorem p1418178502121 : Nat.Prime 1418178502121 :=
  certified 1418178502121 3 41 [2, 2, 2, 5, 119087, 297719]
    ⟨p2, p2, p2, p5, p119087, p297719⟩ (by decide +kernel)

theorem p1418235664607 : Nat.Prime 1418235664607 :=
  certified 1418235664607 5 41 [2, 37, 83, 230907793]
    ⟨p2, p37, p83, p230907793⟩ (by decide +kernel)

theorem p1418297591927 : Nat.Prime 1418297591927 :=
  certified 1418297591927 5 41 [2, 709148795963]
    ⟨p2, p709148795963⟩ (by decide +kernel)

theorem p1418440506277 : Nat.Prime 1418440506277 :=
  certified 1418440506277 2 41 [2, 2, 3, 113, 1046047571]
    ⟨p2, p2, p3, p113, p1046047571⟩ (by decide +kernel)

theorem p1418751595559 : Nat.Prime 1418751595559 :=
  certified 1418751595559 7 41 [2, 11, 11, 61, 8521, 11279]
    ⟨p2, p11, p11, p61, p8521, p11279⟩ (by decide +kernel)

theorem p1419069414821 : Nat.Prime 1419069414821 :=
  certified 1419069414821 2 41 [2, 2, 5, 17, 59, 70741247]
    ⟨p2, p2, p5, p17, p59, p70741247⟩ (by decide +kernel)

theorem p1419155185919 : Nat.Prime 1419155185919 :=
  certified 1419155185919 7 41 [2, 709577592959]
    ⟨p2, p709577592959⟩ (by decide +kernel)

theorem p1419631035029 : Nat.Prime 1419631035029 :=
  certified 1419631035029 2 41 [2, 2, 70139, 5060063]
    ⟨p2, p2, p70139, p5060063⟩ (by decide +kernel)

theorem p1419793785589 : Nat.Prime 1419793785589 :=
  certified 1419793785589 2 41 [2, 2, 3, 1511, 78303209]
    ⟨p2, p2, p3, p1511, p78303209⟩ (by decide +kernel)

theorem p1419998739767 : Nat.Prime 1419998739767 :=
  certified 1419998739767 5 41 [2, 23, 37, 109, 7654237]
    ⟨p2, p23, p37, p109, p7654237⟩ (by decide +kernel)

theorem p1420294279517 : Nat.Prime 1420294279517 :=
  certified 1420294279517 2 41 [2, 2, 7, 853, 59466349]
    ⟨p2, p2, p7, p853, p59466349⟩ (by decide +kernel)

theorem p1420313349317 : Nat.Prime 1420313349317 :=
  certified 1420313349317 2 41 [2, 2, 131, 2710521659]
    ⟨p2, p2, p131, p2710521659⟩ (by decide +kernel)

theorem p1420370554627 : Nat.Prime 1420370554627 :=
  certified 1420370554627 2 41 [2, 3, 3, 3, 3, 8767719473]
    ⟨p2, p3, p3, p3, p3, p8767719473⟩ (by decide +kernel)

theorem p1421123867861 : Nat.Prime 1421123867861 :=
  certified 1421123867861 2 41 [2, 2, 5, 4603, 15436931]
    ⟨p2, p2, p5, p4603, p15436931⟩ (by decide +kernel)

theorem p1421200163861 : Nat.Prime 1421200163861 :=
  certified 1421200163861 2 41 [2, 2, 5, 71060008193]
    ⟨p2, p2, p5, p71060008193⟩ (by decide +kernel)

theorem p1421357530829 : Nat.Prime 1421357530829 :=
  certified 1421357530829 2 41 [2, 2, 3209, 110732123]
    ⟨p2, p2, p3209, p110732123⟩ (by decide +kernel)

theorem p1421438601893 : Nat.Prime 1421438601893 :=
  certified 1421438601893 2 41 [2, 2, 1091, 325719203]
    ⟨p2, p2, p1091, p325719203⟩ (by decide +kernel)

theorem p1421510137387 : Nat.Prime 1421510137387 :=
  certified 1421510137387 3 41 [2, 3, 23, 10300798097]
    ⟨p2, p3, p23, p10300798097⟩ (by decide +kernel)

theorem p1421715214463 : Nat.Prime 1421715214463 :=
  certified 1421715214463 5 41 [2, 37, 101, 353, 538871]
    ⟨p2, p37, p101, p353, p538871⟩ (by decide +kernel)

theorem p1421982315739 : Nat.Prime 1421982315739 :=
  certified 1421982315739 14 41 [2, 3, 3, 3, 59, 446322133]
    ⟨p2, p3, p3, p3, p59, p446322133⟩ (by decide +kernel)

theorem p1422225590021 : Nat.Prime 1422225590021 :=
  certified 1422225590021 2 41 [2, 2, 5, 37, 1921926473]
    ⟨p2, p2, p5, p37, p1921926473⟩ (by decide +kernel)

theorem p1422268522877 : Nat.Prime 1422268522877 :=
  certified 1422268522877 2 41 [2, 2, 491, 724169309]
    ⟨p2, p2, p491, p724169309⟩ (by decide +kernel)

theorem p1422416407799 : Nat.Prime 1422416407799 :=
  certified 1422416407799 7 41 [2, 711208203899]
    ⟨p2, p711208203899⟩ (by decide +kernel)

theorem p1422468884909 : Nat.Prime 1422468884909 :=
  certified 1422468884909 2 41 [2, 2, 79, 4501483813]
    ⟨p2, p2, p79, p4501483813⟩ (by decide +kernel)

theorem p1422483196963 : Nat.Prime 1422483196963 :=
  certified 1422483196963 3 41 [2, 3, 237080532827]
    ⟨p2, p3, p237080532827⟩ (by decide +kernel)

theorem p1422659718839 : Nat.Prime 1422659718839 :=
  certified 1422659718839 7 41 [2, 17, 41842932907]
    ⟨p2, p17, p41842932907⟩ (by decide +kernel)

theorem p1422798081709 : Nat.Prime 1422798081709 :=
  certified 1422798081709 2 41 [2, 2, 3, 14771, 8026979]
    ⟨p2, p2, p3, p14771, p8026979⟩ (by decide +kernel)

theorem p1423087408859 : Nat.Prime 1423087408859 :=
  certified 1423087408859 2 41 [2, 711543704429]
    ⟨p2, p711543704429⟩ (by decide +kernel)

theorem p1423175034907 : Nat.Prime 1423175034907 :=
  certified 1423175034907 2 41 [2, 3, 3, 3, 26355093239]
    ⟨p2, p3, p3, p3, p26355093239⟩ (by decide +kernel)

theorem p1423275245933 : Nat.Prime 1423275245933 :=
  certified 1423275245933 2 41 [2, 2, 43, 28771, 287611]
    ⟨p2, p2, p43, p28771, p287611⟩ (by decide +kernel)

theorem p1423504313423 : Nat.Prime 1423504313423 :=
  certified 1423504313423 5 41 [2, 711752156711]
    ⟨p2, p711752156711⟩ (by decide +kernel)

theorem p1423647568223 : Nat.Prime 1423647568223 :=
  certified 1423647568223 5 41 [2, 11, 11, 3709, 1586099]
    ⟨p2, p11, p11, p3709, p1586099⟩ (by decide +kernel)

theorem p1423814538143 : Nat.Prime 1423814538143 :=
  certified 1423814538143 5 41 [2, 3889, 183056639]
    ⟨p2, p3889, p183056639⟩ (by decide +kernel)

theorem p1423962503357 : Nat.Prime 1423962503357 :=
  certified 1423962503357 3 41 [2, 2, 59, 61, 98913761]
    ⟨p2, p2, p59, p61, p98913761⟩ (by decide +kernel)

theorem p1424277551699 : Nat.Prime 1424277551699 :=
  certified 1424277551699 2 41 [2, 167, 4264304047]
    ⟨p2, p167, p4264304047⟩ (by decide +kernel)

theorem p1424435088821 : Nat.Prime 1424435088821 :=
  certified 1424435088821 2 41 [2, 2, 5, 83, 858093427]
    ⟨p2, p2, p5, p83, p858093427⟩ (by decide +kernel)

theorem p1424945951477 : Nat.Prime 1424945951477 :=
  certified 1424945951477 2 41 [2, 2, 356236487869]
    ⟨p2, p2, p356236487869⟩ (by decide +kernel)

theorem p1425089200057 : Nat.Prime 1425089200057 :=
  certified 1425089200057 5 41 [2, 2, 2, 3, 59378716669]
    ⟨p2, p2, p2, p3, p59378716669⟩ (by decide +kernel)

theorem p1425208579987 : Nat.Prime 1425208579987 :=
  certified 1425208579987 11 41 [2, 3, 19, 12501829649]
    ⟨p2, p3, p19, p12501829649⟩ (by decide +kernel)

theorem p1425776895461 : Nat.Prime 1425776895461 :=
  certified 1425776895461 2 41 [2, 2, 5, 43, 1657880111]
    ⟨p2, p2, p5, p43, p1657880111⟩ (by decide +kernel)

theorem p1425977122733 : Nat.Prime 1425977122733 :=
  certified 1425977122733 2 41 [2, 2, 37, 9634980559]
    ⟨p2, p2, p37, p9634980559⟩ (by decide +kernel)

theorem p1426235450999 : Nat.Prime 1426235450999 :=
  certified 1426235450999 7 41 [2, 713117725499]
    ⟨p2, p713117725499⟩ (by decide +kernel)

theorem p1426378764719 : Nat.Prime 1426378764719 :=
  certified 1426378764719 23 41 [2, 61, 1259, 9286441]
    ⟨p2, p61, p1259, p9286441⟩ (by decide +kernel)

theorem p1426550750687 : Nat.Prime 1426550750687 :=
  certified 1426550750687 5 41 [2, 23, 83, 9649, 38723]
    ⟨p2, p23, p83, p9649, p38723⟩ (by decide +kernel)

theorem p1426684524337 : Nat.Prime 1426684524337 :=
  certified 1426684524337 13 41 [2, 2, 2, 2, 3, 3, 3, 991, 3332503]
    ⟨p2, p2, p2, p2, p3, p3, p3, p991, p3332503⟩ (by decide +kernel)

theorem p1426693252403 : Nat.Prime 1426693252403 :=
  certified 1426693252403 2 41 [2, 11, 6761, 9591731]
    ⟨p2, p11, p6761, p9591731⟩ (by decide +kernel)

theorem p1426708413523 : Nat.Prime 1426708413523 :=
  certified 1426708413523 2 41 [2, 3, 3, 7, 11323082647]
    ⟨p2, p3, p3, p7, p11323082647⟩ (by decide +kernel)

theorem p1427210126269 : Nat.Prime 1427210126269 :=
  certified 1427210126269 2 41 [2, 2, 3, 173, 687480793]
    ⟨p2, p2, p3, p173, p687480793⟩ (by decide +kernel)

theorem p1428075190057 : Nat.Prime 1428075190057 :=
  certified 1428075190057 5 41 [2, 2, 2, 3, 59503132919]
    ⟨p2, p2, p2, p3, p59503132919⟩ (by decide +kernel)

theorem p1428328546109 : Nat.Prime 1428328546109 :=
  certified 1428328546109 2 41 [2, 2, 26161, 13649407]
    ⟨p2, p2, p26161, p13649407⟩ (by decide +kernel)

theorem p1428476745677 : Nat.Prime 1428476745677 :=
  certified 1428476745677 2 41 [2, 2, 41, 8710224059]
    ⟨p2, p2, p41, p8710224059⟩ (by decide +kernel)

theorem p1428591486143 : Nat.Prime 1428591486143 :=
  certified 1428591486143 5 41 [2, 65687, 10874233]
    ⟨p2, p65687, p10874233⟩ (by decide +kernel)

theorem p1429366104553 : Nat.Prime 1429366104553 :=
  certified 1429366104553 11 41 [2, 2, 2, 3, 53, 67, 1487, 11279]
    ⟨p2, p2, p2, p3, p53, p67, p1487, p11279⟩ (by decide +kernel)

theorem p1429624357537 : Nat.Prime 1429624357537 :=
  certified 1429624357537 5 41 [2, 2, 2, 2, 2, 3, 349, 571, 74729]
    ⟨p2, p2, p2, p2, p2, p3, p349, p571, p74729⟩ (by decide +kernel)

theorem p1429753492709 : Nat.Prime 1429753492709 :=
  certified 1429753492709 2 41 [2, 2, 357438373177]
    ⟨p2, p2, p357438373177⟩ (by decide +kernel)

theorem p1429820453923 : Nat.Prime 1429820453923 :=
  certified 1429820453923 2 41 [2, 3, 7, 1163, 29272007]
    ⟨p2, p3, p7, p1163, p29272007⟩ (by decide +kernel)

theorem p1429954381171 : Nat.Prime 1429954381171 :=
  certified 1429954381171 2 41 [2, 3, 3, 5, 7, 101, 22472959]
    ⟨p2, p3, p3, p5, p7, p101, p22472959⟩ (by decide +kernel)

theorem p1430026126559 : Nat.Prime 1430026126559 :=
  certified 1430026126559 7 41 [2, 176849, 4043071]
    ⟨p2, p176849, p4043071⟩ (by decide +kernel)

theorem p1430054830739 : Nat.Prime 1430054830739 :=
  certified 1430054830739 2 41 [2, 715027415369]
    ⟨p2, p715027415369⟩ (by decide +kernel)

theorem p1430265307907 : Nat.Prime 1430265307907 :=
  certified 1430265307907 2 41 [2, 613, 1166611181]
    ⟨p2, p613, p1166611181⟩ (by decide +kernel)

theorem p1430423175829 : Nat.Prime 1430423175829 :=
  certified 1430423175829 2 41 [2, 2, 3, 2729, 43679711]
    ⟨p2, p2, p3, p2729, p43679711⟩ (by decide +kernel)

theorem p1430753291701 : Nat.Prime 1430753291701 :=
  certified 1430753291701 17 41 [2, 2, 3, 5, 5, 4769177639]
    ⟨p2, p2, p3, p5, p5, p4769177639⟩ (by decide +kernel)

theorem p1430968605359 : Nat.Prime 1430968605359 :=
  certified 1430968605359 13 41 [2, 715484302679]
    ⟨p2, p715484302679⟩ (by decide +kernel)

theorem p1431088230941 : Nat.Prime 1431088230941 :=
  certified 1431088230941 2 41 [2, 2, 5, 71554411547]
    ⟨p2, p2, p5, p71554411547⟩ (by decide +kernel)

theorem p1431246144347 : Nat.Prime 1431246144347 :=
  certified 1431246144347 2 41 [2, 5413, 132204521]
    ⟨p2, p5413, p132204521⟩ (by decide +kernel)

theorem p1431657716977 : Nat.Prime 1431657716977 :=
  certified 1431657716977 5 41 [2, 2, 2, 2, 3, 3, 3, 193, 17171101]
    ⟨p2, p2, p2, p2, p3, p3, p3, p193, p17171101⟩ (by decide +kernel)

theorem p1431663813383 : Nat.Prime 1431663813383 :=
  certified 1431663813383 5 41 [2, 11, 11, 109, 54274919]
    ⟨p2, p11, p11, p109, p54274919⟩ (by decide +kernel)

theorem p1431834804623 : Nat.Prime 1431834804623 :=
  certified 1431834804623 5 41 [2, 59069, 12120019]
    ⟨p2, p59069, p12120019⟩ (by decide +kernel)

theorem p1431978402347 : Nat.Prime 1431978402347 :=
  certified 1431978402347 2 41 [2, 19, 113, 333483559]
    ⟨p2, p19, p113, p333483559⟩ (by decide +kernel)

theorem p1432002260753 : Nat.Prime 1432002260753 :=
  certified 1432002260753 3 41 [2, 2, 2, 2, 7, 6047, 2114393]
    ⟨p2, p2, p2, p2, p7, p6047, p2114393⟩ (by decide +kernel)

theorem p1432107643669 : Nat.Prime 1432107643669 :=
  certified 1432107643669 6 41 [2, 2, 3, 13, 9180177203]
    ⟨p2, p2, p3, p13, p9180177203⟩ (by decide +kernel)

theorem p1432165085977 : Nat.Prime 1432165085977 :=
  certified 1432165085977 7 41 [2, 2, 2, 3, 59673545249]
    ⟨p2, p2, p2, p3, p59673545249⟩ (by decide +kernel)

theorem p1432433166553 : Nat.Prime 1432433166553 :=
  certified 1432433166553 5 41 [2, 2, 2, 3, 3, 47, 113, 593, 6317]
    ⟨p2, p2, p2, p3, p3, p47, p113, p593, p6317⟩ (by decide +kernel)

theorem p1432806605557 : Nat.Prime 1432806605557 :=
  certified 1432806605557 5 41 [2, 2, 3, 23, 5191328281]
    ⟨p2, p2, p3, p23, p5191328281⟩ (by decide +kernel)

theorem p1432840122143 : Nat.Prime 1432840122143 :=
  certified 1432840122143 5 41 [2, 11, 11, 13, 13, 35034479]
    ⟨p2, p11, p11, p13, p13, p35034479⟩ (by decide +kernel)

theorem p1432878426797 : Nat.Prime 1432878426797 :=
  certified 1432878426797 2 41 [2, 2, 29, 11719, 1054049]
    ⟨p2, p2, p29, p11719, p1054049⟩ (by decide +kernel)

theorem p1432950249293 : Nat.Prime 1432950249293 :=
  certified 1432950249293 2 41 [2, 2, 37, 9682096279]
    ⟨p2, p2, p37, p9682096279⟩ (by decide +kernel)

theorem p1433256712949 : Nat.Prime 1433256712949 :=
  certified 1433256712949 2 41 [2, 2, 358314178237]
    ⟨p2, p2, p358314178237⟩ (by decide +kernel)

theorem p1433314178459 : Nat.Prime 1433314178459 :=
  certified 1433314178459 2 41 [2, 109, 6574835681]
    ⟨p2, p109, p6574835681⟩ (by decide +kernel)

theorem p1433381222737 : Nat.Prime 1433381222737 :=
  certified 1433381222737 5 41 [2, 2, 2, 2, 3, 3, 9954036269]
    ⟨p2, p2, p2, p2, p3, p3, p9954036269⟩ (by decide +kernel)

theorem p1433438691143 : Nat.Prime 1433438691143 :=
  certified 1433438691143 5 41 [2, 23, 73, 426872749]
    ⟨p2, p23, p73, p426872749⟩ (by decide +kernel)

theorem p1433788313261 : Nat.Prime 1433788313261 :=
  certified 1433788313261 2 41 [2, 2, 5, 71689415663]
    ⟨p2, p2, p5, p71689415663⟩ (by decide +kernel)

theorem p1434176298421 : Nat.Prime 1434176298421 :=
  certified 1434176298421 2 41 [2, 2, 3, 5, 23902938307]
    ⟨p2, p2, p3, p5, p23902938307⟩ (by decide +kernel)

theorem p1434794313233 : Nat.Prime 1434794313233 :=
  certified 1434794313233 3 41 [2, 2, 2, 2, 7, 67, 1277, 149729]
    ⟨p2, p2, p2, p2, p7, p67, p1277, p149729⟩ (by decide +kernel)

theorem p1435062639403 : Nat.Prime 1435062639403 :=
  certified 1435062639403 7 41 [2, 3, 3, 3, 7, 3433, 1105873]
    ⟨p2, p3, p3, p3, p7, p3433, p1105873⟩ (by decide +kernel)

theorem p1435235148073 : Nat.Prime 1435235148073 :=
  certified 1435235148073 7 41 [2, 2, 2, 3, 3, 3, 11, 604055197]
    ⟨p2, p2, p2, p3, p3, p3, p11, p604055197⟩ (by decide +kernel)

theorem p1435283068909 : Nat.Prime 1435283068909 :=
  certified 1435283068909 2 41 [2, 2, 3, 13, 9200532493]
    ⟨p2, p2, p3, p13, p9200532493⟩ (by decide +kernel)

theorem p1435450798583 : Nat.Prime 1435450798583 :=
  certified 1435450798583 5 41 [2, 733, 979161527]
    ⟨p2, p733, p979161527⟩ (by decide +kernel)

theorem p1435565818781 : Nat.Prime 1435565818781 :=
  certified 1435565818781 3 41 [2, 2, 5, 89, 806497651]
    ⟨p2, p2, p5, p89, p806497651⟩ (by decide +kernel)

theorem p1435901320493 : Nat.Prime 1435901320493 :=
  certified 1435901320493 2 41 [2, 2, 358975330123]
    ⟨p2, p2, p358975330123⟩ (by decide +kernel)

theorem p1436788192859 : Nat.Prime 1436788192859 :=
  certified 1436788192859 2 41 [2, 53, 14423, 939791]
    ⟨p2, p53, p14423, p939791⟩ (by decide +kernel)

theorem p1436831344853 : Nat.Prime 1436831344853 :=
  certified 1436831344853 2 41 [2, 2, 359207836213]
    ⟨p2, p2, p359207836213⟩ (by decide +kernel)

theorem p1437104656787 : Nat.Prime 1437104656787 :=
  certified 1437104656787 2 41 [2, 718552328393]
    ⟨p2, p718552328393⟩ (by decide +kernel)

theorem p1437238924799 : Nat.Prime 1437238924799 :=
  certified 1437238924799 13 41 [2, 780371, 920869]
    ⟨p2, p780371, p920869⟩ (by decide +kernel)

theorem p1437282082069 : Nat.Prime 1437282082069 :=
  certified 1437282082069 13 41 [2, 2, 3, 7, 19, 900552683]
    ⟨p2, p2, p3, p7, p19, p900552683⟩ (by decide +kernel)

theorem p1437478704589 : Nat.Prime 1437478704589 :=
  certified 1437478704589 10 41 [2, 2, 3, 43, 2785811443]
    ⟨p2, p2, p3, p43, p2785811443⟩ (by decide +kernel)

theorem p1437598601939 : Nat.Prime 1437598601939 :=
  certified 1437598601939 2 41 [2, 160243, 4485683]
    ⟨p2, p160243, p4485683⟩ (by decide +kernel)

theorem p1437694523477 : Nat.Prime 1437694523477 :=
  certified 1437694523477 2 41 [2, 2, 379, 948347311]
    ⟨p2, p2, p379, p948347311⟩ (by decide +kernel)

theorem p1437766466749 : Nat.Prime 1437766466749 :=
  certified 1437766466749 6 41 [2, 2, 3, 17, 7047874837]
    ⟨p2, p2, p3, p17, p7047874837⟩ (by decide +kernel)

theorem p1437895969117 : Nat.Prime 1437895969117 :=
  certified 1437895969117 2 41 [2, 2, 3, 119824664093]
    ⟨p2, p2, p3, p119824664093⟩ (by decide +kernel)

theorem p1438141856759 : Nat.Prime 1438141856759 :=
  certified 1438141856759 11 41 [2, 5011, 143498489]
    ⟨p2, p5011, p143498489⟩ (by decide +kernel)

theorem p1438342077427 : Nat.Prime 1438342077427 :=
  certified 1438342077427 2 41 [2, 3, 23, 10422768677]
    ⟨p2, p3, p23, p10422768677⟩ (by decide +kernel)

theorem p1438490795629 : Nat.Prime 1438490795629 :=
  certified 1438490795629 2 41 [2, 2, 3, 119874232969]
    ⟨p2, p2, p3, p119874232969⟩ (by decide +kernel)

theorem p1438658712427 : Nat.Prime 1438658712427 :=
  certified 1438658712427 3 41 [2, 3, 13, 89, 207239803]
    ⟨p2, p3, p13, p89, p207239803⟩ (by decide +kernel)

theorem p1438706690513 : Nat.Prime 1438706690513 :=
  certified 1438706690513 3 41 [2, 2, 2, 2, 7, 13, 21419, 46133]
    ⟨p2, p2, p2, p2, p7, p13, p21419, p46133⟩ (by decide +kernel)

theorem p1438778658841 : Nat.Prime 1438778658841 :=
  certified 1438778658841 7 41 [2, 2, 2, 3, 5, 12211, 981887]
    ⟨p2, p2, p2, p3, p5, p12211, p981887⟩ (by decide +kernel)

theorem p1438817042827 : Nat.Prime 1438817042827 :=
  certified 1438817042827 2 41 [2, 3, 3, 401, 199337357]
    ⟨p2, p3, p3, p401, p199337357⟩ (by decide +kernel)

theorem p1438922601577 : Nat.Prime 1438922601577 :=
  certified 1438922601577 5 41 [2, 2, 2, 3, 3, 3, 19, 29, 383, 31567]
    ⟨p2, p2, p2, p3, p3, p3, p19, p29, p383, p31567⟩ (by decide +kernel)

theorem p1439008970491 : Nat.Prime 1439008970491 :=
  certified 1439008970491 2 41 [2, 3, 3, 5, 7, 7, 7, 13, 3585779]
    ⟨p2, p3, p3, p5, p7, p7, p7, p13, p3585779⟩ (by decide +kernel)

theorem p1439239300487 : Nat.Prime 1439239300487 :=
  certified 1439239300487 5 41 [2, 13, 55355357711]
    ⟨p2, p13, p55355357711⟩ (by decide +kernel)

theorem p1439613625897 : Nat.Prime 1439613625897 :=
  certified 1439613625897 5 41 [2, 2, 2, 3, 3, 113, 5309, 33329]
    ⟨p2, p2, p2, p3, p3, p113, p5309, p33329⟩ (by decide +kernel)

theorem p1439642422189 : Nat.Prime 1439642422189 :=
  certified 1439642422189 2 41 [2, 2, 3, 3, 17, 2352356899]
    ⟨p2, p2, p3, p3, p17, p2352356899⟩ (by decide +kernel)

theorem p1440261611693 : Nat.Prime 1440261611693 :=
  certified 1440261611693 2 41 [2, 2, 17, 21180317819]
    ⟨p2, p2, p17, p21180317819⟩ (by decide +kernel)

theorem p1440736894237 : Nat.Prime 1440736894237 :=
  certified 1440736894237 5 41 [2, 2, 3, 23, 5220061211]
    ⟨p2, p2, p3, p23, p5220061211⟩ (by decide +kernel)

theorem p1440751297789 : Nat.Prime 1440751297789 :=
  certified 1440751297789 2 41 [2, 2, 3, 3, 11, 3491, 1042183]
    ⟨p2, p2, p3, p3, p11, p3491, p1042183⟩ (by decide +kernel)

theorem p1440895339109 : Nat.Prime 1440895339109 :=
  certified 1440895339109 2 41 [2, 2, 360223834777]
    ⟨p2, p2, p360223834777⟩ (by decide +kernel)

theorem p1440904913473 : Nat.Prime 1440904913473 :=
  certified 1440904913473 10 41 [2, 2, 2, 2, 2, 2, 3, 89, 607, 138917]
    ⟨p2, p2, p2, p2, p2, p2, p3, p89, p607, p138917⟩ (by decide +kernel)

theorem p1440933750649 : Nat.Prime 1440933750649 :=
  certified 1440933750649 11 41 [2, 2, 2, 3, 3, 7, 29, 983, 100291]
    ⟨p2, p2, p2, p3, p3, p7, p29, p983, p100291⟩ (by decide +kernel)

theorem p1440967362407 : Nat.Prime 1440967362407 :=
  certified 1440967362407 5 41 [2, 11, 13, 59, 85395719]
    ⟨p2, p11, p13, p59, p85395719⟩ (by decide +kernel)

theorem p1441106612501 : Nat.Prime 1441106612501 :=
  certified 1441106612501 2 41 [2, 2, 5, 5, 5, 5, 5, 115288529]
    ⟨p2, p2, p5, p5, p5, p5, p5, p115288529⟩ (by decide +kernel)

theorem p1441197848977 : Nat.Prime 1441197848977 :=
  certified 1441197848977 7 41 [2, 2, 2, 2, 3, 50021, 600247]
    ⟨p2, p2, p2, p2, p3, p50021, p600247⟩ (by decide +kernel)

theorem p1441265077709 : Nat.Prime 1441265077709 :=
  certified 1441265077709 2 41 [2, 2, 360316269427]
    ⟨p2, p2, p360316269427⟩ (by decide +kernel)

theorem p1441399539869 : Nat.Prime 1441399539869 :=
  certified 1441399539869 2 41 [2, 2, 3571, 100910077]
    ⟨p2, p2, p3571, p100910077⟩ (by decide +kernel)

theorem p1441870206389 : Nat.Prime 1441870206389 :=
  certified 1441870206389 2 41 [2, 2, 360467551597]
    ⟨p2, p2, p360467551597⟩ (by decide +kernel)

theorem p1442201640877 : Nat.Prime 1442201640877 :=
  certified 1442201640877 5 41 [2, 2, 3, 3, 3, 47381, 281837]
    ⟨p2, p2, p3, p3, p3, p47381, p281837⟩ (by decide +kernel)

theorem p1442264089237 : Nat.Prime 1442264089237 :=
  certified 1442264089237 2 41 [2, 2, 3, 120188674103]
    ⟨p2, p2, p3, p120188674103⟩ (by decide +kernel)

theorem p1442403401981 : Nat.Prime 1442403401981 :=
  certified 1442403401981 2 41 [2, 2, 5, 17, 41, 103472267]
    ⟨p2, p2, p5, p17, p41, p103472267⟩ (by decide +kernel)

theorem p1442408205947 : Nat.Prime 1442408205947 :=
  certified 1442408205947 2 41 [2, 31, 4481, 5191843]
    ⟨p2, p31, p4481, p5191843⟩ (by decide +kernel)

theorem p1442682047663 : Nat.Prime 1442682047663 :=
  certified 1442682047663 5 41 [2, 1163, 620241637]
    ⟨p2, p1163, p620241637⟩ (by decide +kernel)

theorem p1442994354829 : Nat.Prime 1442994354829 :=
  certified 1442994354829 17 41 [2, 2, 3, 3, 3, 13, 1027773757]
    ⟨p2, p2, p3, p3, p3, p13, p1027773757⟩ (by decide +kernel)

theorem p1443424529633 : Nat.Prime 1443424529633 :=
  certified 1443424529633 3 41 [2, 2, 2, 2, 2, 67, 7247, 92899]
    ⟨p2, p2, p2, p2, p2, p67, p7247, p92899⟩ (by decide +kernel)

theorem p1443585429029 : Nat.Prime 1443585429029 :=
  certified 1443585429029 2 41 [2, 2, 41, 919, 9578183]
    ⟨p2, p2, p41, p919, p9578183⟩ (by decide +kernel)

theorem p1443744030479 : Nat.Prime 1443744030479 :=
  certified 1443744030479 7 41 [2, 23, 73, 239, 1798919]
    ⟨p2, p23, p73, p239, p1798919⟩ (by decide +kernel)

theorem p1443801705881 : Nat.Prime 1443801705881 :=
  certified 1443801705881 3 41 [2, 2, 2, 5, 29, 73, 823, 20717]
    ⟨p2, p2, p2, p5, p29, p73, p823, p20717⟩ (by decide +kernel)

theorem p1444090100021 : Nat.Prime 1444090100021 :=
  certified 1444090100021 2 41 [2, 2, 5, 72204505001]
    ⟨p2, p2, p5, p72204505001⟩ (by decide +kernel)

theorem p1444152589261 : Nat.Prime 1444152589261 :=
  certified 1444152589261 6 41 [2, 2, 3, 5, 691, 34832431]
    ⟨p2, p2, p3, p5, p691, p34832431⟩ (by decide +kernel)

theorem p1444306414847 : Nat.Prime 1444306414847 :=
  certified 1444306414847 5 41 [2, 722153207423]
    ⟨p2, p722153207423⟩ (by decide +kernel)

theorem p1444421789093 : Nat.Prime 1444421789093 :=
  certified 1444421789093 2 41 [2, 2, 361105447273]
    ⟨p2, p2, p361105447273⟩ (by decide +kernel)

theorem p1444585244203 : Nat.Prime 1444585244203 :=
  certified 1444585244203 3 41 [2, 3, 3, 80254735789]
    ⟨p2, p3, p3, p80254735789⟩ (by decide +kernel)

theorem p1444825636061 : Nat.Prime 1444825636061 :=
  certified 1444825636061 2 41 [2, 2, 5, 41, 47, 37488989]
    ⟨p2, p2, p5, p41, p47, p37488989⟩ (by decide +kernel)

theorem p1444868908277 : Nat.Prime 1444868908277 :=
  certified 1444868908277 2 41 [2, 2, 361217227069]
    ⟨p2, p2, p361217227069⟩ (by decide +kernel)

theorem p1444902565679 : Nat.Prime 1444902565679 :=
  certified 1444902565679 11 41 [2, 11, 11, 13, 37, 12413039]
    ⟨p2, p11, p11, p13, p37, p12413039⟩ (by decide +kernel)

theorem p1444989113903 : Nat.Prime 1444989113903 :=
  certified 1444989113903 5 41 [2, 117577, 6144863]
    ⟨p2, p117577, p6144863⟩ (by decide +kernel)

theorem p1445042005357 : Nat.Prime 1445042005357 :=
  certified 1445042005357 2 41 [2, 2, 3, 120420167113]
    ⟨p2, p2, p3, p120420167113⟩ (by decide +kernel)

theorem p1445157409607 : Nat.Prime 1445157409607 :=
  certified 1445157409607 5 41 [2, 122869, 5880887]
    ⟨p2, p122869, p5880887⟩ (by decide +kernel)

theorem p1445532503587 : Nat.Prime 1445532503587 :=
  certified 1445532503587 2 41 [2, 3, 811, 297067921]
    ⟨p2, p3, p811, p297067921⟩ (by decide +kernel)

theorem p1445854738957 : Nat.Prime 1445854738957 :=
  certified 1445854738957 5 41 [2, 2, 3, 29, 131, 31715687]
    ⟨p2, p2, p3, p29, p131, p31715687⟩ (by decide +kernel)

theorem p1445941315667 : Nat.Prime 1445941315667 :=
  certified 1445941315667 2 41 [2, 37, 19539747509]
    ⟨p2, p37, p19539747509⟩ (by decide +kernel)

theorem p1445965365269 : Nat.Prime 1445965365269 :=
  certified 1445965365269 2 41 [2, 2, 2473, 146175229]
    ⟨p2, p2, p2473, p146175229⟩ (by decide +kernel)

theorem p1445999034787 : Nat.Prime 1445999034787 :=
  certified 1445999034787 2 41 [2, 3, 240999839131]
    ⟨p2, p3, p240999839131⟩ (by decide +kernel)

theorem p1446392635133 : Nat.Prime 1446392635133 :=
  certified 1446392635133 2 41 [2, 2, 29, 12468902027]
    ⟨p2, p2, p29, p12468902027⟩ (by decide +kernel)

theorem p1446686945087 : Nat.Prime 1446686945087 :=
  certified 1446686945087 5 41 [2, 71, 10187936233]
    ⟨p2, p71, p10187936233⟩ (by decide +kernel)

theorem p1446879396707 : Nat.Prime 1446879396707 :=
  certified 1446879396707 2 41 [2, 31, 653, 1009, 35419]
    ⟨p2, p31, p653, p1009, p35419⟩ (by decide +kernel)

theorem p1447110355661 : Nat.Prime 1447110355661 :=
  certified 1447110355661 2 41 [2, 2, 5, 383, 6863, 27527]
    ⟨p2, p2, p5, p383, p6863, p27527⟩ (by decide +kernel)

theorem p1447572328793 : Nat.Prime 1447572328793 :=
  certified 1447572328793 3 41 [2, 2, 2, 199, 3023, 300787]
    ⟨p2, p2, p2, p199, p3023, p300787⟩ (by decide +kernel)

theorem p1447760026379 : Nat.Prime 1447760026379 :=
  certified 1447760026379 2 41 [2, 723880013189]
    ⟨p2, p723880013189⟩ (by decide +kernel)

theorem p1447841847157 : Nat.Prime 1447841847157 :=
  certified 1447841847157 2 41 [2, 2, 3, 120653487263]
    ⟨p2, p2, p3, p120653487263⟩ (by decide +kernel)

theorem p1447899604199 : Nat.Prime 1447899604199 :=
  certified 1447899604199 11 41 [2, 22447, 32251517]
    ⟨p2, p22447, p32251517⟩ (by decide +kernel)

theorem p1448034375647 : Nat.Prime 1448034375647 :=
  certified 1448034375647 5 41 [2, 7727, 93699649]
    ⟨p2, p7727, p93699649⟩ (by decide +kernel)

theorem p1448669810209 : Nat.Prime 1448669810209 :=
  certified 1448669810209 7 41 [2, 2, 2, 2, 2, 3, 113, 2621, 50951]
    ⟨p2, p2, p2, p2, p2, p3, p113, p2621, p50951⟩ (by decide +kernel)

theorem p1449156108479 : Nat.Prime 1449156108479 :=
  certified 1449156108479 7 41 [2, 13, 337, 165391019]
    ⟨p2, p13, p337, p165391019⟩ (by decide +kernel)

theorem p1449343908601 : Nat.Prime 1449343908601 :=
  certified 1449343908601 11 41 [2, 2, 2, 3, 5, 5, 7, 4013, 85991]
    ⟨p2, p2, p2, p3, p5, p5, p7, p4013, p85991⟩ (by decide +kernel)

theorem p1449406509949 : Nat.Prime 1449406509949 :=
  certified 1449406509949 2 41 [2, 2, 3, 3, 31, 1298751353]
    ⟨p2, p2, p3, p3, p31, p1298751353⟩ (by decide +kernel)

theorem p1449445037021 : Nat.Prime 1449445037021 :=
  certified 1449445037021 2 41 [2, 2, 5, 72472251851]
    ⟨p2, p2, p5, p72472251851⟩ (by decide +kernel)

theorem p1449502771919 : Nat.Prime 1449502771919 :=
  certified 1449502771919 11 41 [2, 631, 1148575889]
    ⟨p2, p631, p1148575889⟩ (by decide +kernel)

theorem p1449623223989 : Nat.Prime 1449623223989 :=
  certified 1449623223989 2 41 [2, 2, 101, 3588176297]
    ⟨p2, p2, p101, p3588176297⟩ (by decide +kernel)

theorem p1450311995513 : Nat.Prime 1450311995513 :=
  certified 1450311995513 3 41 [2, 2, 2, 301073, 602143]
    ⟨p2, p2, p2, p301073, p602143⟩ (by decide +kernel)

theorem p1450764843509 : Nat.Prime 1450764843509 :=
  certified 1450764843509 2 41 [2, 2, 12853, 28218409]
    ⟨p2, p2, p12853, p28218409⟩ (by decide +kernel)

theorem p1451020203811 : Nat.Prime 1451020203811 :=
  certified 1451020203811 2 41 [2, 3, 3, 3, 5, 397, 13536899]
    ⟨p2, p3, p3, p3, p5, p397, p13536899⟩ (by decide +kernel)

theorem p1451328593509 : Nat.Prime 1451328593509 :=
  certified 1451328593509 6 41 [2, 2, 3, 3, 23, 43, 40763077]
    ⟨p2, p2, p3, p3, p23, p43, p40763077⟩ (by decide +kernel)

theorem p1451371963253 : Nat.Prime 1451371963253 :=
  certified 1451371963253 2 41 [2, 2, 131, 2769793823]
    ⟨p2, p2, p131, p2769793823⟩ (by decide +kernel)

theorem p1451574363959 : Nat.Prime 1451574363959 :=
  certified 1451574363959 11 41 [2, 151, 4806537629]
    ⟨p2, p151, p4806537629⟩ (by decide +kernel)

theorem p1451743042703 : Nat.Prime 1451743042703 :=
  certified 1451743042703 5 41 [2, 725871521351]
    ⟨p2, p725871521351⟩ (by decide +kernel)

theorem p1452138272183 : Nat.Prime 1452138272183 :=
  certified 1452138272183 7 41 [2, 13, 55851472007]
    ⟨p2, p13, p55851472007⟩ (by decide +kernel)

theorem p1452249138479 : Nat.Prime 1452249138479 :=
  certified 1452249138479 23 41 [2, 71, 10227106609]
    ⟨p2, p71, p10227106609⟩ (by decide +kernel)

theorem p1452716752273 : Nat.Prime 1452716752273 :=
  certified 1452716752273 5 41 [2, 2, 2, 2, 3, 30264932339]
    ⟨p2, p2, p2, p2, p3, p30264932339⟩ (by decide +kernel)

theorem p1453078360967 : Nat.Prime 1453078360967 :=
  certified 1453078360967 5 41 [2, 23, 31588660021]
    ⟨p2, p23, p31588660021⟩ (by decide +kernel)

theorem p1453203728881 : Nat.Prime 1453203728881 :=
  certified 1453203728881 23 41 [2, 2, 2, 2, 3, 5, 6055015537]
    ⟨p2, p2, p2, p2, p3, p5, p6055015537⟩ (by decide +kernel)

theorem p1453319841383 : Nat.Prime 1453319841383 :=
  certified 1453319841383 5 41 [2, 541, 1343179151]
    ⟨p2, p541, p1343179151⟩ (by decide +kernel)

theorem p1453599155399 : Nat.Prime 1453599155399 :=
  certified 1453599155399 31 41 [2, 13, 55907659823]
    ⟨p2, p13, p55907659823⟩ (by decide +kernel)

theorem p1453637737393 : Nat.Prime 1453637737393 :=
  certified 1453637737393 11 41 [2, 2, 2, 2, 3, 37, 5431, 150707]
    ⟨p2, p2, p2, p2, p3, p37, p5431, p150707⟩ (by decide +kernel)

theorem p1453753484087 : Nat.Prime 1453753484087 :=
  certified 1453753484087 5 41 [2, 160789, 4520687]
    ⟨p2, p160789, p4520687⟩ (by decide +kernel)

theorem p1453874058227 : Nat.Prime 1453874058227 :=
  certified 1453874058227 2 41 [2, 307, 2367873059]
    ⟨p2, p307, p2367873059⟩ (by decide +kernel)

theorem p1453978002233 : Nat.Prime 1453978002233 :=
  certified 1453978002233 3 41 [2, 2, 2, 7, 25963892897]
    ⟨p2, p2, p2, p7, p25963892897⟩ (by decide +kernel)

theorem p1453999460759 : Nat.Prime 1453999460759 :=
  certified 1453999460759 17 41 [2, 13, 8629, 6480827]
    ⟨p2, p13, p8629, p6480827⟩ (by decide +kernel)

theorem p1454057340409 : Nat.Prime 1454057340409 :=
  certified 1454057340409 13 41 [2, 2, 2, 3, 3, 35419, 570181]
    ⟨p2, p2, p2, p3, p3, p35419, p570181⟩ (by decide +kernel)

theorem p1454800234799 : Nat.Prime 1454800234799 :=
  certified 1454800234799 7 41 [2, 181, 373, 10774223]
    ⟨p2, p181, p373, p10774223⟩ (by decide +kernel)

theorem p1455060774841 : Nat.Prime 1455060774841 :=
  certified 1455060774841 26 41 [2, 2, 2, 3, 5, 191, 63484327]
    ⟨p2, p2, p2, p3, p5, p191, p63484327⟩ (by decide +kernel)

theorem p1455176578237 : Nat.Prime 1455176578237 :=
  certified 1455176578237 5 41 [2, 2, 3, 121264714853]
    ⟨p2, p2, p3, p121264714853⟩ (by decide +kernel)

theorem p1455273083423 : Nat.Prime 1455273083423 :=
  certified 1455273083423 5 41 [2, 197299, 3687989]
    ⟨p2, p197299, p3687989⟩ (by decide +kernel)

theorem p1455345466117 : Nat.Prime 1455345466117 :=
  certified 1455345466117 5 41 [2, 2, 3, 24989, 4853287]
    ⟨p2, p2, p3, p24989, p4853287⟩ (by decide +kernel)

theorem p1455562622027 : Nat.Prime 1455562622027 :=
  certified 1455562622027 2 41 [2, 19, 103, 371886209]
    ⟨p2, p19, p103, p371886209⟩ (by decide +kernel)

theorem p1455635010839 : Nat.Prime 1455635010839 :=
  certified 1455635010839 7 41 [2, 103, 11503, 614291]
    ⟨p2, p103, p11503, p614291⟩ (by decide +kernel)

theorem p1455717900839 : Nat.Prime 1455717900839 :=
  certified 1455717900839 11 41 [2, 259177, 2808347]
    ⟨p2, p259177, p2808347⟩ (by decide +kernel)

theorem p1455852188507 : Nat.Prime 1455852188507 :=
  certified 1455852188507 2 41 [2, 687403, 1058951]
    ⟨p2, p687403, p1058951⟩ (by decide +kernel)

theorem p1455972849707 : Nat.Prime 1455972849707 :=
  certified 1455972849707 2 41 [2, 727986424853]
    ⟨p2, p727986424853⟩ (by decide +kernel)

theorem p1456431407909 : Nat.Prime 1456431407909 :=
  certified 1456431407909 2 41 [2, 2, 364107851977]
    ⟨p2, p2, p364107851977⟩ (by decide +kernel)

theorem p1456706577461 : Nat.Prime 1456706577461 :=
  certified 1456706577461 2 41 [2, 2, 5, 72835328873]
    ⟨p2, p2, p5, p72835328873⟩ (by decide +kernel)

theorem p1456798306253 : Nat.Prime 1456798306253 :=
  certified 1456798306253 2 41 [2, 2, 37, 9843231799]
    ⟨p2, p2, p37, p9843231799⟩ (by decide +kernel)

theorem p1456840858199 : Nat.Prime 1456840858199 :=
  certified 1456840858199 11 41 [2, 11, 19, 29, 120181559]
    ⟨p2, p11, p19, p29, p120181559⟩ (by decide +kernel)

theorem p1456914178703 : Nat.Prime 1456914178703 :=
  certified 1456914178703 5 41 [2, 3851, 189160501]
    ⟨p2, p3851, p189160501⟩ (by decide +kernel)

theorem p1457073510461 : Nat.Prime 1457073510461 :=
  certified 1457073510461 2 41 [2, 2, 5, 72853675523]
    ⟨p2, p2, p5, p72853675523⟩ (by decide +kernel)

theorem p1457141108629 : Nat.Prime 1457141108629 :=
  certified 1457141108629 2 41 [2, 2, 3, 121428425719]
    ⟨p2, p2, p3, p121428425719⟩ (by decide +kernel)

theorem p1457884789861 : Nat.Prime 1457884789861 :=
  certified 1457884789861 2 41 [2, 2, 3, 5, 24298079831]
    ⟨p2, p2, p3, p5, p24298079831⟩ (by decide +kernel)

theorem p1457913768461 : Nat.Prime 1457913768461 :=
  certified 1457913768461 2 41 [2, 2, 5, 8443, 8633861]
    ⟨p2, p2, p5, p8443, p8633861⟩ (by decide +kernel)

theorem p1457928257587 : Nat.Prime 1457928257587 :=
  certified 1457928257587 3 41 [2, 3, 5519, 44027549]
    ⟨p2, p3, p5519, p44027549⟩ (by decide +kernel)

theorem p1458416107199 : Nat.Prime 1458416107199 :=
  certified 1458416107199 7 41 [2, 10391, 70176889]
    ⟨p2, p10391, p70176889⟩ (by decide +kernel)

theorem p1458604506467 : Nat.Prime 1458604506467 :=
  certified 1458604506467 2 41 [2, 37, 113, 174432493]
    ⟨p2, p37, p113, p174432493⟩ (by decide +kernel)

theorem p1458676971029 : Nat.Prime 1458676971029 :=
  certified 1458676971029 2 41 [2, 2, 59, 11807, 523489]
    ⟨p2, p2, p59, p11807, p523489⟩ (by decide +kernel)

theorem p1459068310541 : Nat.Prime 1459068310541 :=
  certified 1459068310541 3 41 [2, 2, 5, 72953415527]
    ⟨p2, p2, p5, p72953415527⟩ (by decide +kernel)

theorem p1459102132393 : Nat.Prime 1459102132393 :=
  certified 1459102132393 7 41 [2, 2, 2, 3, 2053, 29613211]
    ⟨p2, p2, p2, p3, p2053, p29613211⟩ (by decide +kernel)

theorem p1459169777477 : Nat.Prime 1459169777477 :=
  certified 1459169777477 2 41 [2, 2, 352739, 1034171]
    ⟨p2, p2, p352739, p1034171⟩ (by decide +kernel)

theorem p1459319568527 : Nat.Prime 1459319568527 :=
  certified 1459319568527 5 41 [2, 729659784263]
    ⟨p2, p729659784263⟩ (by decide +kernel)

theorem p1459401715241 : Nat.Prime 1459401715241 :=
  certified 1459401715241 3 41 [2, 2, 2, 5, 7, 17, 8629, 35531]
    ⟨p2, p2, p2, p5, p7, p17, p8629, p35531⟩ (by decide +kernel)

theorem p1459691663303 : Nat.Prime 1459691663303 :=
  certified 1459691663303 5 41 [2, 729845831651]
    ⟨p2, p729845831651⟩ (by decide +kernel)

theorem p1459913976349 : Nat.Prime 1459913976349 :=
  certified 1459913976349 2 41 [2, 2, 3, 2531, 48067759]
    ⟨p2, p2, p3, p2531, p48067759⟩ (by decide +kernel)

theorem p1459986473399 : Nat.Prime 1459986473399 :=
  certified 1459986473399 11 41 [2, 729993236699]
    ⟨p2, p729993236699⟩ (by decide +kernel)

theorem p1460087971787 : Nat.Prime 1460087971787 :=
  certified 1460087971787 2 41 [2, 730043985893]
    ⟨p2, p730043985893⟩ (by decide +kernel)

theorem p1460199141767 : Nat.Prime 1460199141767 :=
  certified 1460199141767 5 41 [2, 193, 3782899331]
    ⟨p2, p193, p3782899331⟩ (by decide +kernel)

theorem p1460692205237 : Nat.Prime 1460692205237 :=
  certified 1460692205237 2 41 [2, 2, 11, 59, 562670341]
    ⟨p2, p2, p11, p59, p562670341⟩ (by decide +kernel)

theorem p1461141835717 : Nat.Prime 1461141835717 :=
  certified 1461141835717 5 41 [2, 2, 3, 17, 727, 9852077]
    ⟨p2, p2, p3, p17, p727, p9852077⟩ (by decide +kernel)

theorem p1461190187189 : Nat.Prime 1461190187189 :=
  certified 1461190187189 2 41 [2, 2, 67, 7451, 731741]
    ⟨p2, p2, p67, p7451, p731741⟩ (by decide +kernel)

theorem p1461277221827 : Nat.Prime 1461277221827 :=
  certified 1461277221827 2 41 [2, 730638610913]
    ⟨p2, p730638610913⟩ (by decide +kernel)

theorem p1461315904793 : Nat.Prime 1461315904793 :=
  certified 1461315904793 3 41 [2, 2, 2, 71, 8513, 302213]
    ⟨p2, p2, p2, p71, p8513, p302213⟩ (by decide +kernel)

theorem p1461349752767 : Nat.Prime 1461349752767 :=
  certified 1461349752767 5 41 [2, 191, 3825522913]
    ⟨p2, p191, p3825522913⟩ (by decide +kernel)

theorem p1462162221589 : Nat.Prime 1462162221589 :=
  certified 1462162221589 2 41 [2, 2, 3, 373, 326667163]
    ⟨p2, p2, p3, p373, p326667163⟩ (by decide +kernel)

theorem p1462331514181 : Nat.Prime 1462331514181 :=
  certified 1462331514181 2 41 [2, 2, 3, 5, 1567, 15553409]
    ⟨p2, p2, p3, p5, p1567, p15553409⟩ (by decide +kernel)

theorem p1462375048349 : Nat.Prime 1462375048349 :=
  certified 1462375048349 2 41 [2, 2, 131, 2790792077]
    ⟨p2, p2, p131, p2790792077⟩ (by decide +kernel)

theorem p1462520166407 : Nat.Prime 1462520166407 :=
  certified 1462520166407 5 41 [2, 13, 23, 2445685897]
    ⟨p2, p13, p23, p2445685897⟩ (by decide +kernel)

theorem p1462534678547 : Nat.Prime 1462534678547 :=
  certified 1462534678547 2 41 [2, 47, 283, 54978373]
    ⟨p2, p47, p283, p54978373⟩ (by decide +kernel)

theorem p1462984592467 : Nat.Prime 1462984592467 :=
  certified 1462984592467 2 41 [2, 3, 25303, 9636437]
    ⟨p2, p3, p25303, p9636437⟩ (by decide +kernel)

theorem p1463076518759 : Nat.Prime 1463076518759 :=
  certified 1463076518759 7 41 [2, 5867, 124686937]
    ⟨p2, p5867, p124686937⟩ (by decide +kernel)

theorem p1463395864627 : Nat.Prime 1463395864627 :=
  certified 1463395864627 2 41 [2, 3, 3, 3, 85847, 315677]
    ⟨p2, p3, p3, p3, p85847, p315677⟩ (by decide +kernel)

theorem p1463744281429 : Nat.Prime 1463744281429 :=
  certified 1463744281429 2 41 [2, 2, 3, 3, 3, 11, 13, 523, 181219]
    ⟨p2, p2, p3, p3, p3, p11, p13, p523, p181219⟩ (by decide +kernel)

theorem p1463802355117 : Nat.Prime 1463802355117 :=
  certified 1463802355117 6 41 [2, 2, 3, 3, 191, 212885741]
    ⟨p2, p2, p3, p3, p191, p212885741⟩ (by decide +kernel)

theorem p1464034660651 : Nat.Prime 1464034660651 :=
  certified 1464034660651 3 41 [2, 3, 3, 3, 5, 5, 1084470119]
    ⟨p2, p3, p3, p3, p5, p5, p1084470119⟩ (by decide +kernel)

theorem p1464397675127 : Nat.Prime 1464397675127 :=
  certified 1464397675127 5 41 [2, 732198837563]
    ⟨p2, p732198837563⟩ (by decide +kernel)

theorem p1464509008517 : Nat.Prime 1464509008517 :=
  certified 1464509008517 2 41 [2, 2, 349, 1049075221]
    ⟨p2, p2, p349, p1049075221⟩ (by decide +kernel)

theorem p1464654232439 : Nat.Prime 1464654232439 :=
  certified 1464654232439 13 41 [2, 732327116219]
    ⟨p2, p732327116219⟩ (by decide +kernel)

theorem p1465051214353 : Nat.Prime 1465051214353 :=
  certified 1465051214353 7 41 [2, 2, 2, 2, 3, 11, 31, 89507039]
    ⟨p2, p2, p2, p2, p3, p11, p31, p89507039⟩ (by decide +kernel)

theorem p1465210990603 : Nat.Prime 1465210990603 :=
  certified 1465210990603 2 41 [2, 3, 3, 3, 27133536863]
    ⟨p2, p3, p3, p3, p27133536863⟩ (by decide +kernel)

theorem p1466286075347 : Nat.Prime 1466286075347 :=
  certified 1466286075347 2 41 [2, 19, 38586475667]
    ⟨p2, p19, p38586475667⟩ (by decide +kernel)

theorem p1466441075069 : Nat.Prime 1466441075069 :=
  certified 1466441075069 2 41 [2, 2, 89, 4119216503]
    ⟨p2, p2, p89, p4119216503⟩ (by decide +kernel)

theorem p1466615459513 : Nat.Prime 1466615459513 :=
  certified 1466615459513 11 41 [2, 2, 2, 7, 23, 3761, 302759]
    ⟨p2, p2, p2, p7, p23, p3761, p302759⟩ (by decide +kernel)

theorem p1466925501887 : Nat.Prime 1466925501887 :=
  certified 1466925501887 5 41 [2, 13, 56420211611]
    ⟨p2, p13, p56420211611⟩ (by decide +kernel)

theorem p1467151953149 : Nat.Prime 1467151953149 :=
  certified 1467151953149 10 41 [2, 2, 7, 83, 631304627]
    ⟨p2, p2, p7, p83, p631304627⟩ (by decide +kernel)

theorem p1467196815797 : Nat.Prime 1467196815797 :=
  certified 1467196815797 2 41 [2, 2, 20599, 17806651]
    ⟨p2, p2, p20599, p17806651⟩ (by decide +kernel)

theorem p1467201660907 : Nat.Prime 1467201660907 :=
  certified 1467201660907 3 41 [2, 3, 244533610151]
    ⟨p2, p3, p244533610151⟩ (by decide +kernel)

theorem p1467274337117 : Nat.Prime 1467274337117 :=
  certified 1467274337117 2 41 [2, 2, 7, 52402654897]
    ⟨p2, p2, p7, p52402654897⟩ (by decide +kernel)

theorem p1467676521503 : Nat.Prime 1467676521503 :=
  certified 1467676521503 5 41 [2, 23, 31906011337]
    ⟨p2, p23, p31906011337⟩ (by decide +kernel)

theorem p1467821902367 : Nat.Prime 1467821902367 :=
  certified 1467821902367 5 41 [2, 191, 3842465713]
    ⟨p2, p191, p3842465713⟩ (by decide +kernel)

theorem p1467850979017 : Nat.Prime 1467850979017 :=
  certified 1467850979017 5 41 [2, 2, 2, 3, 3, 467, 43654859]
    ⟨p2, p2, p2, p3, p3, p467, p43654859⟩ (by decide +kernel)

theorem p1467957597637 : Nat.Prime 1467957597637 :=
  certified 1467957597637 5 41 [2, 2, 3, 122329799803]
    ⟨p2, p2, p3, p122329799803⟩ (by decide +kernel)

theorem p1468141765507 : Nat.Prime 1468141765507 :=
  certified 1468141765507 2 41 [2, 3, 3, 13, 211, 277, 107347]
    ⟨p2, p3, p3, p13, p211, p277, p107347⟩ (by decide +kernel)

theorem p1468190232541 : Nat.Prime 1468190232541 :=
  certified 1468190232541 6 41 [2, 2, 3, 3, 3, 3, 5, 906290267]
    ⟨p2, p2, p3, p3, p3, p3, p5, p906290267⟩ (by decide +kernel)

theorem p1468306557073 : Nat.Prime 1468306557073 :=
  certified 1468306557073 5 41 [2, 2, 2, 2, 3, 3, 3, 269, 12635159]
    ⟨p2, p2, p2, p2, p3, p3, p3, p269, p12635159⟩ (by decide +kernel)

theorem p1468597388387 : Nat.Prime 1468597388387 :=
  certified 1468597388387 2 41 [2, 1789, 410452037]
    ⟨p2, p1789, p410452037⟩ (by decide +kernel)

theorem p1468694338439 : Nat.Prime 1468694338439 :=
  certified 1468694338439 11 41 [2, 17, 184957, 233551]
    ⟨p2, p17, p184957, p233551⟩ (by decide +kernel)

theorem p1468728271481 : Nat.Prime 1468728271481 :=
  certified 1468728271481 3 41 [2, 2, 2, 5, 121189, 302983]
    ⟨p2, p2, p2, p5, p121189, p302983⟩ (by decide +kernel)

theorem p1468941575993 : Nat.Prime 1468941575993 :=
  certified 1468941575993 3 41 [2, 2, 2, 11, 89, 619, 302999]
    ⟨p2, p2, p2, p11, p89, p619, p302999⟩ (by decide +kernel)

theorem p1468985208269 : Nat.Prime 1468985208269 :=
  certified 1468985208269 2 41 [2, 2, 17, 21602723651]
    ⟨p2, p2, p17, p21602723651⟩ (by decide +kernel)

theorem p1469193682513 : Nat.Prime 1469193682513 :=
  certified 1469193682513 10 41 [2, 2, 2, 2, 3, 30608201719]
    ⟨p2, p2, p2, p2, p3, p30608201719⟩ (by decide +kernel)

theorem p1469494299289 : Nat.Prime 1469494299289 :=
  certified 1469494299289 17 41 [2, 2, 2, 3, 19541, 3133357]
    ⟨p2, p2, p2, p3, p19541, p3133357⟩ (by decide +kernel)

theorem p1469552486999 : Nat.Prime 1469552486999 :=
  certified 1469552486999 7 41 [2, 6263, 117320173]
    ⟨p2, p6263, p117320173⟩ (by decide +kernel)

theorem p1469654317841 : Nat.Prime 1469654317841 :=
  certified 1469654317841 3 41 [2, 2, 2, 2, 5, 121229, 151537]
    ⟨p2, p2, p2, p2, p5, p121229, p151537⟩ (by decide +kernel)

theorem p1469746453559 : Nat.Prime 1469746453559 :=
  certified 1469746453559 13 41 [2, 734873226779]
    ⟨p2, p734873226779⟩ (by decide +kernel)

theorem p1469819194313 : Nat.Prime 1469819194313 :=
  certified 1469819194313 3 41 [2, 2, 2, 7, 7, 89, 139, 303091]
    ⟨p2, p2, p2, p7, p7, p89, p139, p303091⟩ (by decide +kernel)

theorem p1470124725143 : Nat.Prime 1470124725143 :=
  certified 1470124725143 5 41 [2, 51287, 14332333]
    ⟨p2, p51287, p14332333⟩ (by decide +kernel)

theorem p1470808647349 : Nat.Prime 1470808647349 :=
  certified 1470808647349 2 41 [2, 2, 3, 225299, 544021]
    ⟨p2, p2, p3, p225299, p544021⟩ (by decide +kernel)

theorem p1470818349527 : Nat.Prime 1470818349527 :=
  certified 1470818349527 5 41 [2, 656077, 1120919]
    ⟨p2, p656077, p1120919⟩ (by decide +kernel)

theorem p1471182203759 : Nat.Prime 1471182203759 :=
  certified 1471182203759 7 41 [2, 167, 4404737137]
    ⟨p2, p167, p4404737137⟩ (by decide +kernel)

theorem p1471385982037 : Nat.Prime 1471385982037 :=
  certified 1471385982037 7 41 [2, 2, 3, 43, 443, 6436847]
    ⟨p2, p2, p3, p43, p443, p6436847⟩ (by decide +kernel)

theorem p1471633445861 : Nat.Prime 1471633445861 :=
  certified 1471633445861 2 41 [2, 2, 5, 151, 487295843]
    ⟨p2, p2, p5, p151, p487295843⟩ (by decide +kernel)

theorem p1472191528877 : Nat.Prime 1472191528877 :=
  certified 1472191528877 2 41 [2, 2, 71, 5183772989]
    ⟨p2, p2, p71, p5183772989⟩ (by decide +kernel)

theorem p1472235209009 : Nat.Prime 1472235209009 :=
  certified 1472235209009 3 41 [2, 2, 2, 2, 19, 37, 863, 151667]
    ⟨p2, p2, p2, p2, p19, p37, p863, p151667⟩ (by decide +kernel)

theorem p1472259476509 : Nat.Prime 1472259476509 :=
  certified 1472259476509 6 41 [2, 2, 3, 98689, 1243181]
    ⟨p2, p2, p3, p98689, p1243181⟩ (by decide +kernel)

theorem p1472652633797 : Nat.Prime 1472652633797 :=
  certified 1472652633797 2 41 [2, 2, 1301, 282984749]
    ⟨p2, p2, p1301, p282984749⟩ (by decide +kernel)

theorem p1472696321189 : Nat.Prime 1472696321189 :=
  certified 1472696321189 2 41 [2, 2, 17, 41, 528226801]
    ⟨p2, p2, p17, p41, p528226801⟩ (by decide +kernel)

theorem p1472759426309 : Nat.Prime 1472759426309 :=
  certified 1472759426309 2 41 [2, 2, 368189856577]
    ⟨p2, p2, p368189856577⟩ (by decide +kernel)

theorem p1473167215027 : Nat.Prime 1473167215027 :=
  certified 1473167215027 7 41 [2, 3, 3, 13, 6263, 1005203]
    ⟨p2, p3, p3, p13, p6263, p1005203⟩ (by decide +kernel)

theorem p1473851844359 : Nat.Prime 1473851844359 :=
  certified 1473851844359 11 41 [2, 389, 33739, 56149]
    ⟨p2, p389, p33739, p56149⟩ (by decide +kernel)

theorem p1473910118183 : Nat.Prime 1473910118183 :=
  certified 1473910118183 5 41 [2, 736955059091]
    ⟨p2, p736955059091⟩ (by decide +kernel)

theorem p1474128654329 : Nat.Prime 1474128654329 :=
  certified 1474128654329 3 41 [2, 2, 2, 11, 229, 241, 303529]
    ⟨p2, p2, p2, p11, p229, p241, p303529⟩ (by decide +kernel)

theorem p1474138367827 : Nat.Prime 1474138367827 :=
  certified 1474138367827 3 41 [2, 3, 245689727971]
    ⟨p2, p3, p245689727971⟩ (by decide +kernel)

theorem p1474240357321 : Nat.Prime 1474240357321 :=
  certified 1474240357321 19 41 [2, 2, 2, 3, 5, 23, 5279, 101183]
    ⟨p2, p2, p2, p3, p5, p23, p5279, p101183⟩ (by decide +kernel)

theorem p1474254927667 : Nat.Prime 1474254927667 :=
  certified 1474254927667 7 41 [2, 3, 3, 3, 17, 19, 84523273]
    ⟨p2, p3, p3, p3, p17, p19, p84523273⟩ (by decide +kernel)

theorem p1474274354783 : Nat.Prime 1474274354783 :=
  certified 1474274354783 5 41 [2, 737137177391]
    ⟨p2, p737137177391⟩ (by decide +kernel)

theorem p1474429776119 : Nat.Prime 1474429776119 :=
  certified 1474429776119 11 41 [2, 13, 73, 776833391]
    ⟨p2, p13, p73, p776833391⟩ (by decide +kernel)

theorem p1474478346791 : Nat.Prime 1474478346791 :=
  certified 1474478346791 13 41 [2, 5, 137, 9803, 109789]
    ⟨p2, p5, p137, p9803, p109789⟩ (by decide +kernel)

theorem p1474750358441 : Nat.Prime 1474750358441 :=
  certified 1474750358441 3 41 [2, 2, 2, 5, 233, 1303, 121439]
    ⟨p2, p2, p2, p5, p233, p1303, p121439⟩ (by decide +kernel)

theorem p1474842653759 : Nat.Prime 1474842653759 :=
  certified 1474842653759 13 41 [2, 71339, 10336861]
    ⟨p2, p71339, p10336861⟩ (by decide +kernel)

theorem p1474863622763 : Nat.Prime 1474863622763 :=
  certified 1474863622763 2 41 [2, 19, 41, 946639039]
    ⟨p2, p19, p41, p946639039⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
