import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S009
import SquareAdjacentStripPrimesD02S011
import SquareAdjacentStripPrimesD02S012
import SquareAdjacentStripPrimesD02S013
import SquareAdjacentStripPrimesD02S017
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S024
import SquareAdjacentStripPrimesD02S030
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S034
import SquareAdjacentStripPrimesD02S042
import SquareAdjacentStripPrimesD02S050
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S002
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S009
import SquareAdjacentStripPrimesD03S012
import SquareAdjacentStripPrimesD03S013
import SquareAdjacentStripPrimesD03S019
import SquareAdjacentStripPrimesD03S028
import SquareAdjacentStripPrimesD03S050
import SquareAdjacentStripPrimesD03S053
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
import SquareAdjacentStripPrimesD04S044
import SquareAdjacentStripPrimesD04S045
import SquareAdjacentStripPrimesD04S046
import SquareAdjacentStripPrimesD04S047
import SquareAdjacentStripPrimesD04S048
import SquareAdjacentStripPrimesD04S051
import SquareAdjacentStripPrimesD04S052
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S059
import SquareAdjacentStripPrimesD04S060
import SquareAdjacentStripPrimesD04S064
import SquareAdjacentStripPrimesD04S065
import SquareAdjacentStripPrimesD04S066
import SquareAdjacentStripPrimesD04S076
import SquareAdjacentStripPrimesD04S077
import SquareAdjacentStripPrimesD04S078

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p1062216748133 : Nat.Prime 1062216748133 :=
  certified 1062216748133 2 40 [2, 2, 265554187033]
    ⟨p2, p2, p265554187033⟩ (by decide +kernel)

theorem p1062224993437 : Nat.Prime 1062224993437 :=
  certified 1062224993437 2 40 [2, 2, 3, 523, 169251911]
    ⟨p2, p2, p3, p523, p169251911⟩ (by decide +kernel)

theorem p1062571317659 : Nat.Prime 1062571317659 :=
  certified 1062571317659 2 40 [2, 31, 1061, 16152919]
    ⟨p2, p31, p1061, p16152919⟩ (by decide +kernel)

theorem p1062822850487 : Nat.Prime 1062822850487 :=
  certified 1062822850487 5 40 [2, 47, 251, 2857, 15767]
    ⟨p2, p47, p251, p2857, p15767⟩ (by decide +kernel)

theorem p1062946564429 : Nat.Prime 1062946564429 :=
  certified 1062946564429 10 40 [2, 2, 3, 7, 12654125767]
    ⟨p2, p2, p3, p7, p12654125767⟩ (by decide +kernel)

theorem p1063206392159 : Nat.Prime 1063206392159 :=
  certified 1063206392159 7 40 [2, 7043, 75479653]
    ⟨p2, p7043, p75479653⟩ (by decide +kernel)

theorem p1063293007897 : Nat.Prime 1063293007897 :=
  certified 1063293007897 5 40 [2, 2, 2, 3, 3, 7, 7, 5261, 57287]
    ⟨p2, p2, p2, p3, p3, p7, p7, p5261, p57287⟩ (by decide +kernel)

theorem p1063911794501 : Nat.Prime 1063911794501 :=
  certified 1063911794501 2 40 [2, 2, 5, 5, 5, 2127823589]
    ⟨p2, p2, p5, p5, p5, p2127823589⟩ (by decide +kernel)

theorem p1064060329909 : Nat.Prime 1064060329909 :=
  certified 1064060329909 7 40 [2, 2, 3, 3089, 28705631]
    ⟨p2, p2, p3, p3089, p28705631⟩ (by decide +kernel)

theorem p1064184114613 : Nat.Prime 1064184114613 :=
  certified 1064184114613 6 40 [2, 2, 3, 367, 3739, 64627]
    ⟨p2, p2, p3, p367, p3739, p64627⟩ (by decide +kernel)

theorem p1064514253001 : Nat.Prime 1064514253001 :=
  certified 1064514253001 3 40 [2, 2, 2, 5, 5, 5, 11, 131, 179, 4127]
    ⟨p2, p2, p2, p5, p5, p5, p11, p131, p179, p4127⟩ (by decide +kernel)

theorem p1065121010113 : Nat.Prime 1065121010113 :=
  certified 1065121010113 10 40 [2, 2, 2, 2, 2, 2, 3, 1259, 2039, 2161]
    ⟨p2, p2, p2, p2, p2, p2, p3, p1259, p2039, p2161⟩ (by decide +kernel)

theorem p1065504966101 : Nat.Prime 1065504966101 :=
  certified 1065504966101 2 40 [2, 2, 5, 5, 587, 18151703]
    ⟨p2, p2, p5, p5, p587, p18151703⟩ (by decide +kernel)

theorem p1065614588063 : Nat.Prime 1065614588063 :=
  certified 1065614588063 5 40 [2, 532807294031]
    ⟨p2, p532807294031⟩ (by decide +kernel)

theorem p1065616450291 : Nat.Prime 1065616450291 :=
  certified 1065616450291 3 40 [2, 3, 3, 5, 7, 6871, 246173]
    ⟨p2, p3, p3, p5, p7, p6871, p246173⟩ (by decide +kernel)

theorem p1065703164233 : Nat.Prime 1065703164233 :=
  certified 1065703164233 3 40 [2, 2, 2, 7, 7, 23, 229, 516163]
    ⟨p2, p2, p2, p7, p7, p23, p229, p516163⟩ (by decide +kernel)

theorem p1066351565429 : Nat.Prime 1066351565429 :=
  certified 1066351565429 2 40 [2, 2, 266587891357]
    ⟨p2, p2, p266587891357⟩ (by decide +kernel)

theorem p1066463093629 : Nat.Prime 1066463093629 :=
  certified 1066463093629 6 40 [2, 2, 3, 3, 29623974823]
    ⟨p2, p2, p3, p3, p29623974823⟩ (by decide +kernel)

theorem p1066744004903 : Nat.Prime 1066744004903 :=
  certified 1066744004903 5 40 [2, 43, 73, 169917809]
    ⟨p2, p43, p73, p169917809⟩ (by decide +kernel)

theorem p1066756399843 : Nat.Prime 1066756399843 :=
  certified 1066756399843 2 40 [2, 3, 7, 25398961901]
    ⟨p2, p3, p7, p25398961901⟩ (by decide +kernel)

theorem p1066781188181 : Nat.Prime 1066781188181 :=
  certified 1066781188181 2 40 [2, 2, 5, 53339059409]
    ⟨p2, p2, p5, p53339059409⟩ (by decide +kernel)

theorem p1066884475793 : Nat.Prime 1066884475793 :=
  certified 1066884475793 3 40 [2, 2, 2, 2, 129113, 516449]
    ⟨p2, p2, p2, p2, p129113, p516449⟩ (by decide +kernel)

theorem p1067648959219 : Nat.Prime 1067648959219 :=
  certified 1067648959219 3 40 [2, 3, 17, 23, 455093333]
    ⟨p2, p3, p17, p23, p455093333⟩ (by decide +kernel)

theorem p1067810155739 : Nat.Prime 1067810155739 :=
  certified 1067810155739 2 40 [2, 533905077869]
    ⟨p2, p533905077869⟩ (by decide +kernel)

theorem p1067851490149 : Nat.Prime 1067851490149 :=
  certified 1067851490149 6 40 [2, 2, 3, 3, 257, 115418449]
    ⟨p2, p2, p3, p3, p257, p115418449⟩ (by decide +kernel)

theorem p1067888691743 : Nat.Prime 1067888691743 :=
  certified 1067888691743 5 40 [2, 50363, 10601917]
    ⟨p2, p50363, p10601917⟩ (by decide +kernel)

theorem p1067963096867 : Nat.Prime 1067963096867 :=
  certified 1067963096867 2 40 [2, 10867, 49137899]
    ⟨p2, p10867, p49137899⟩ (by decide +kernel)

theorem p1068045772349 : Nat.Prime 1068045772349 :=
  certified 1068045772349 2 40 [2, 2, 267011443087]
    ⟨p2, p2, p267011443087⟩ (by decide +kernel)

theorem p1068226439459 : Nat.Prime 1068226439459 :=
  certified 1068226439459 2 40 [2, 19, 28111222091]
    ⟨p2, p19, p28111222091⟩ (by decide +kernel)

theorem p1068401845949 : Nat.Prime 1068401845949 :=
  certified 1068401845949 2 40 [2, 2, 167, 1599403961]
    ⟨p2, p2, p167, p1599403961⟩ (by decide +kernel)

theorem p1068455062859 : Nat.Prime 1068455062859 :=
  certified 1068455062859 2 40 [2, 131, 4078072759]
    ⟨p2, p131, p4078072759⟩ (by decide +kernel)

theorem p1068467462879 : Nat.Prime 1068467462879 :=
  certified 1068467462879 11 40 [2, 47, 601, 18912937]
    ⟨p2, p47, p601, p18912937⟩ (by decide +kernel)

theorem p1069129116149 : Nat.Prime 1069129116149 :=
  certified 1069129116149 2 40 [2, 2, 267282279037]
    ⟨p2, p2, p267282279037⟩ (by decide +kernel)

theorem p1069215972833 : Nat.Prime 1069215972833 :=
  certified 1069215972833 3 40 [2, 2, 2, 2, 2, 7, 64627, 73859]
    ⟨p2, p2, p2, p2, p2, p7, p64627, p73859⟩ (by decide +kernel)

theorem p1069460013599 : Nat.Prime 1069460013599 :=
  certified 1069460013599 17 40 [2, 534730006799]
    ⟨p2, p534730006799⟩ (by decide +kernel)

theorem p1069563434789 : Nat.Prime 1069563434789 :=
  certified 1069563434789 2 40 [2, 2, 17, 15728874041]
    ⟨p2, p2, p17, p15728874041⟩ (by decide +kernel)

theorem p1069584118787 : Nat.Prime 1069584118787 :=
  certified 1069584118787 2 40 [2, 534792059393]
    ⟨p2, p534792059393⟩ (by decide +kernel)

theorem p1069608936917 : Nat.Prime 1069608936917 :=
  certified 1069608936917 2 40 [2, 2, 13, 13, 1582261741]
    ⟨p2, p2, p13, p13, p1582261741⟩ (by decide +kernel)

theorem p1069857166751 : Nat.Prime 1069857166751 :=
  certified 1069857166751 7 40 [2, 5, 5, 5, 4279428667]
    ⟨p2, p5, p5, p5, p4279428667⟩ (by decide +kernel)

theorem p1069886128607 : Nat.Prime 1069886128607 :=
  certified 1069886128607 5 40 [2, 534943064303]
    ⟨p2, p534943064303⟩ (by decide +kernel)

theorem p1070022667559 : Nat.Prime 1070022667559 :=
  certified 1070022667559 17 40 [2, 13, 75037, 548459]
    ⟨p2, p13, p75037, p548459⟩ (by decide +kernel)

theorem p1070217147143 : Nat.Prime 1070217147143 :=
  certified 1070217147143 7 40 [2, 11, 13, 3742017997]
    ⟨p2, p11, p13, p3742017997⟩ (by decide +kernel)

theorem p1070291633377 : Nat.Prime 1070291633377 :=
  certified 1070291633377 5 40 [2, 2, 2, 2, 2, 3, 7, 3079, 517277]
    ⟨p2, p2, p2, p2, p2, p3, p7, p3079, p517277⟩ (by decide +kernel)

theorem p1070618575787 : Nat.Prime 1070618575787 :=
  certified 1070618575787 2 40 [2, 19, 19, 8089, 183317]
    ⟨p2, p19, p19, p8089, p183317⟩ (by decide +kernel)

theorem p1070879337887 : Nat.Prime 1070879337887 :=
  certified 1070879337887 5 40 [2, 373, 1307, 1098313]
    ⟨p2, p373, p1307, p1098313⟩ (by decide +kernel)

theorem p1071102873419 : Nat.Prime 1071102873419 :=
  certified 1071102873419 2 40 [2, 29, 111599, 165479]
    ⟨p2, p29, p111599, p165479⟩ (by decide +kernel)

theorem p1071314011847 : Nat.Prime 1071314011847 :=
  certified 1071314011847 5 40 [2, 13, 137507, 299653]
    ⟨p2, p13, p137507, p299653⟩ (by decide +kernel)

theorem p1071562436557 : Nat.Prime 1071562436557 :=
  certified 1071562436557 2 40 [2, 2, 3, 89296869713]
    ⟨p2, p2, p3, p89296869713⟩ (by decide +kernel)

theorem p1071661813367 : Nat.Prime 1071661813367 :=
  certified 1071661813367 5 40 [2, 17, 47, 670626917]
    ⟨p2, p17, p47, p670626917⟩ (by decide +kernel)

theorem p1071736350947 : Nat.Prime 1071736350947 :=
  certified 1071736350947 2 40 [2, 535868175473]
    ⟨p2, p535868175473⟩ (by decide +kernel)

theorem p1071757056047 : Nat.Prime 1071757056047 :=
  certified 1071757056047 5 40 [2, 47, 2063, 5526743]
    ⟨p2, p47, p2063, p5526743⟩ (by decide +kernel)

theorem p1071848160557 : Nat.Prime 1071848160557 :=
  certified 1071848160557 2 40 [2, 2, 911, 294140549]
    ⟨p2, p2, p911, p294140549⟩ (by decide +kernel)

theorem p1072080080347 : Nat.Prime 1072080080347 :=
  certified 1072080080347 2 40 [2, 3, 11, 17, 955508093]
    ⟨p2, p3, p11, p17, p955508093⟩ (by decide +kernel)

theorem p1072763562029 : Nat.Prime 1072763562029 :=
  certified 1072763562029 2 40 [2, 2, 887, 4603, 65687]
    ⟨p2, p2, p887, p4603, p65687⟩ (by decide +kernel)

theorem p1072804992167 : Nat.Prime 1072804992167 :=
  certified 1072804992167 5 40 [2, 37, 22741, 637499]
    ⟨p2, p37, p22741, p637499⟩ (by decide +kernel)

theorem p1073198618131 : Nat.Prime 1073198618131 :=
  certified 1073198618131 3 40 [2, 3, 5, 35773287271]
    ⟨p2, p3, p5, p35773287271⟩ (by decide +kernel)

theorem p1073434828393 : Nat.Prime 1073434828393 :=
  certified 1073434828393 5 40 [2, 2, 2, 3, 3, 3, 3, 1656535229]
    ⟨p2, p2, p2, p3, p3, p3, p3, p1656535229⟩ (by decide +kernel)

theorem p1073438972707 : Nat.Prime 1073438972707 :=
  certified 1073438972707 2 40 [2, 3, 178906495451]
    ⟨p2, p3, p178906495451⟩ (by decide +kernel)

theorem p1073488704637 : Nat.Prime 1073488704637 :=
  certified 1073488704637 5 40 [2, 2, 3, 29, 101, 30541957]
    ⟨p2, p2, p3, p29, p101, p30541957⟩ (by decide +kernel)

theorem p1073521859387 : Nat.Prime 1073521859387 :=
  certified 1073521859387 2 40 [2, 19, 28250575247]
    ⟨p2, p19, p28250575247⟩ (by decide +kernel)

theorem p1073546726563 : Nat.Prime 1073546726563 :=
  certified 1073546726563 2 40 [2, 3, 3, 31033, 1921873]
    ⟨p2, p3, p3, p31033, p1921873⟩ (by decide +kernel)

theorem p1073650222343 : Nat.Prime 1073650222343 :=
  certified 1073650222343 5 40 [2, 1999, 8699, 30871]
    ⟨p2, p1999, p8699, p30871⟩ (by decide +kernel)

theorem p1074317739029 : Nat.Prime 1074317739029 :=
  certified 1074317739029 2 40 [2, 2, 495449, 542093]
    ⟨p2, p2, p495449, p542093⟩ (by decide +kernel)

theorem p1074330176813 : Nat.Prime 1074330176813 :=
  certified 1074330176813 2 40 [2, 2, 268582544203]
    ⟨p2, p2, p268582544203⟩ (by decide +kernel)

theorem p1074496023221 : Nat.Prime 1074496023221 :=
  certified 1074496023221 2 40 [2, 2, 5, 37, 1452021653]
    ⟨p2, p2, p5, p37, p1452021653⟩ (by decide +kernel)

theorem p1074793512791 : Nat.Prime 1074793512791 :=
  certified 1074793512791 11 40 [2, 5, 23, 4673015273]
    ⟨p2, p5, p23, p4673015273⟩ (by decide +kernel)

theorem p1074927283349 : Nat.Prime 1074927283349 :=
  certified 1074927283349 2 40 [2, 2, 10169, 26426573]
    ⟨p2, p2, p10169, p26426573⟩ (by decide +kernel)

theorem p1075014375187 : Nat.Prime 1075014375187 :=
  certified 1075014375187 3 40 [2, 3, 491, 364906441]
    ⟨p2, p3, p491, p364906441⟩ (by decide +kernel)

theorem p1075279819847 : Nat.Prime 1075279819847 :=
  certified 1075279819847 5 40 [2, 251, 2141991673]
    ⟨p2, p251, p2141991673⟩ (by decide +kernel)

theorem p1075537000553 : Nat.Prime 1075537000553 :=
  certified 1075537000553 3 40 [2, 2, 2, 7, 74077, 259271]
    ⟨p2, p2, p2, p7, p74077, p259271⟩ (by decide +kernel)

theorem p1075553593909 : Nat.Prime 1075553593909 :=
  certified 1075553593909 2 40 [2, 2, 3, 53, 1427, 1185089]
    ⟨p2, p2, p3, p53, p1427, p1185089⟩ (by decide +kernel)

theorem p1075885487947 : Nat.Prime 1075885487947 :=
  certified 1075885487947 2 40 [2, 3, 3, 59771415997]
    ⟨p2, p3, p3, p59771415997⟩ (by decide +kernel)

theorem p1076275528943 : Nat.Prime 1076275528943 :=
  certified 1076275528943 5 40 [2, 3049, 176496479]
    ⟨p2, p3049, p176496479⟩ (by decide +kernel)

theorem p1076296277621 : Nat.Prime 1076296277621 :=
  certified 1076296277621 2 40 [2, 2, 5, 53814813881]
    ⟨p2, p2, p5, p53814813881⟩ (by decide +kernel)

theorem p1076545279463 : Nat.Prime 1076545279463 :=
  certified 1076545279463 5 40 [2, 138599, 3883669]
    ⟨p2, p138599, p3883669⟩ (by decide +kernel)

theorem p1076918834389 : Nat.Prime 1076918834389 :=
  certified 1076918834389 2 40 [2, 2, 3, 19, 4723328221]
    ⟨p2, p2, p3, p19, p4723328221⟩ (by decide +kernel)

theorem p1077271698649 : Nat.Prime 1077271698649 :=
  certified 1077271698649 7 40 [2, 2, 2, 3, 44886320777]
    ⟨p2, p2, p2, p3, p44886320777⟩ (by decide +kernel)

theorem p1077707668127 : Nat.Prime 1077707668127 :=
  certified 1077707668127 5 40 [2, 538853834063]
    ⟨p2, p538853834063⟩ (by decide +kernel)

theorem p1077740888269 : Nat.Prime 1077740888269 :=
  certified 1077740888269 2 40 [2, 2, 3, 11, 8164703699]
    ⟨p2, p2, p3, p11, p8164703699⟩ (by decide +kernel)

theorem p1077877927669 : Nat.Prime 1077877927669 :=
  certified 1077877927669 2 40 [2, 2, 3, 89823160639]
    ⟨p2, p2, p3, p89823160639⟩ (by decide +kernel)

theorem p1078081426187 : Nat.Prime 1078081426187 :=
  certified 1078081426187 2 40 [2, 19, 653, 821, 52919]
    ⟨p2, p19, p653, p821, p52919⟩ (by decide +kernel)

theorem p1078405402199 : Nat.Prime 1078405402199 :=
  certified 1078405402199 11 40 [2, 17, 17, 1865753291]
    ⟨p2, p17, p17, p1865753291⟩ (by decide +kernel)

theorem p1078613103983 : Nat.Prime 1078613103983 :=
  certified 1078613103983 5 40 [2, 17, 43, 737765461]
    ⟨p2, p17, p43, p737765461⟩ (by decide +kernel)

theorem p1078667110537 : Nat.Prime 1078667110537 :=
  certified 1078667110537 10 40 [2, 2, 2, 3, 44944462939]
    ⟨p2, p2, p2, p3, p44944462939⟩ (by decide +kernel)

theorem p1078687882739 : Nat.Prime 1078687882739 :=
  certified 1078687882739 2 40 [2, 539343941369]
    ⟨p2, p539343941369⟩ (by decide +kernel)

theorem p1078691981317 : Nat.Prime 1078691981317 :=
  certified 1078691981317 2 40 [2, 2, 3, 1607, 55937149]
    ⟨p2, p2, p3, p1607, p55937149⟩ (by decide +kernel)

theorem p1079153225321 : Nat.Prime 1079153225321 :=
  certified 1079153225321 3 40 [2, 2, 2, 5, 51941, 519413]
    ⟨p2, p2, p2, p5, p51941, p519413⟩ (by decide +kernel)

theorem p1079340221389 : Nat.Prime 1079340221389 :=
  certified 1079340221389 2 40 [2, 2, 3, 11, 13, 628986143]
    ⟨p2, p2, p3, p11, p13, p628986143⟩ (by decide +kernel)

theorem p1079602043467 : Nat.Prime 1079602043467 :=
  certified 1079602043467 2 40 [2, 3, 179933673911]
    ⟨p2, p3, p179933673911⟩ (by decide +kernel)

theorem p1079660230301 : Nat.Prime 1079660230301 :=
  certified 1079660230301 2 40 [2, 2, 5, 5, 37547, 287549]
    ⟨p2, p2, p5, p5, p37547, p287549⟩ (by decide +kernel)

theorem p1079747513701 : Nat.Prime 1079747513701 :=
  certified 1079747513701 6 40 [2, 2, 3, 5, 5, 3599158379]
    ⟨p2, p2, p3, p5, p5, p3599158379⟩ (by decide +kernel)

theorem p1080121625137 : Nat.Prime 1080121625137 :=
  certified 1080121625137 5 40 [2, 2, 2, 2, 3, 3, 373, 20109503]
    ⟨p2, p2, p2, p2, p3, p3, p373, p20109503⟩ (by decide +kernel)

theorem p1080122214851 : Nat.Prime 1080122214851 :=
  certified 1080122214851 2 40 [2, 5, 5, 7, 3086063471]
    ⟨p2, p5, p5, p7, p3086063471⟩ (by decide +kernel)

theorem p1080188140853 : Nat.Prime 1080188140853 :=
  certified 1080188140853 2 40 [2, 2, 215393, 1253741]
    ⟨p2, p2, p215393, p1253741⟩ (by decide +kernel)

theorem p1080250501189 : Nat.Prime 1080250501189 :=
  certified 1080250501189 2 40 [2, 2, 3, 439, 443, 462887]
    ⟨p2, p2, p3, p439, p443, p462887⟩ (by decide +kernel)

theorem p1080886677427 : Nat.Prime 1080886677427 :=
  certified 1080886677427 2 40 [2, 3, 3, 29, 2070664133]
    ⟨p2, p3, p3, p29, p2070664133⟩ (by decide +kernel)

theorem p1081219393487 : Nat.Prime 1081219393487 :=
  certified 1081219393487 5 40 [2, 251, 2153823493]
    ⟨p2, p251, p2153823493⟩ (by decide +kernel)

theorem p1081271886239 : Nat.Prime 1081271886239 :=
  certified 1081271886239 17 40 [2, 379, 1426480061]
    ⟨p2, p379, p1426480061⟩ (by decide +kernel)

theorem p1081373288857 : Nat.Prime 1081373288857 :=
  certified 1081373288857 5 40 [2, 2, 2, 3, 7, 19, 12379, 27367]
    ⟨p2, p2, p2, p3, p7, p19, p12379, p27367⟩ (by decide +kernel)

theorem p1081435686239 : Nat.Prime 1081435686239 :=
  certified 1081435686239 17 40 [2, 540717843119]
    ⟨p2, p540717843119⟩ (by decide +kernel)

theorem p1081893299827 : Nat.Prime 1081893299827 :=
  certified 1081893299827 2 40 [2, 3, 73, 1523, 1621849]
    ⟨p2, p3, p73, p1523, p1621849⟩ (by decide +kernel)

theorem p1082072211307 : Nat.Prime 1082072211307 :=
  certified 1082072211307 2 40 [2, 3, 180345368551]
    ⟨p2, p3, p180345368551⟩ (by decide +kernel)

theorem p1082842116347 : Nat.Prime 1082842116347 :=
  certified 1082842116347 2 40 [2, 19, 149, 191247283]
    ⟨p2, p19, p149, p191247283⟩ (by decide +kernel)

theorem p1083154317997 : Nat.Prime 1083154317997 :=
  certified 1083154317997 2 40 [2, 2, 3, 4993, 18077881]
    ⟨p2, p2, p3, p4993, p18077881⟩ (by decide +kernel)

theorem p1083204274387 : Nat.Prime 1083204274387 :=
  certified 1083204274387 2 40 [2, 3, 13, 22259, 623893]
    ⟨p2, p3, p13, p22259, p623893⟩ (by decide +kernel)

theorem p1083258395039 : Nat.Prime 1083258395039 :=
  certified 1083258395039 7 40 [2, 107, 5061955117]
    ⟨p2, p107, p5061955117⟩ (by decide +kernel)

theorem p1083454073693 : Nat.Prime 1083454073693 :=
  certified 1083454073693 2 40 [2, 2, 179051, 1512773]
    ⟨p2, p2, p179051, p1512773⟩ (by decide +kernel)

theorem p1083533182987 : Nat.Prime 1083533182987 :=
  certified 1083533182987 2 40 [2, 3, 17, 10622874343]
    ⟨p2, p3, p17, p10622874343⟩ (by decide +kernel)

theorem p1083766363679 : Nat.Prime 1083766363679 :=
  certified 1083766363679 17 40 [2, 541883181839]
    ⟨p2, p541883181839⟩ (by decide +kernel)

theorem p1083841319833 : Nat.Prime 1083841319833 :=
  certified 1083841319833 10 40 [2, 2, 2, 3, 45160054993]
    ⟨p2, p2, p2, p3, p45160054993⟩ (by decide +kernel)

theorem p1084032886549 : Nat.Prime 1084032886549 :=
  certified 1084032886549 2 40 [2, 2, 3, 389, 232226411]
    ⟨p2, p2, p3, p389, p232226411⟩ (by decide +kernel)

theorem p1084103687189 : Nat.Prime 1084103687189 :=
  certified 1084103687189 2 40 [2, 2, 279023, 971339]
    ⟨p2, p2, p279023, p971339⟩ (by decide +kernel)

theorem p1084266120907 : Nat.Prime 1084266120907 :=
  certified 1084266120907 3 40 [2, 3, 3, 3, 269, 74643131]
    ⟨p2, p3, p3, p3, p269, p74643131⟩ (by decide +kernel)

theorem p1084570196327 : Nat.Prime 1084570196327 :=
  certified 1084570196327 5 40 [2, 719, 754221277]
    ⟨p2, p719, p754221277⟩ (by decide +kernel)

theorem p1084620185381 : Nat.Prime 1084620185381 :=
  certified 1084620185381 7 40 [2, 2, 5, 54231009269]
    ⟨p2, p2, p5, p54231009269⟩ (by decide +kernel)

theorem p1084745163077 : Nat.Prime 1084745163077 :=
  certified 1084745163077 2 40 [2, 2, 179, 419, 3615769]
    ⟨p2, p2, p179, p419, p3615769⟩ (by decide +kernel)

theorem p1085332653253 : Nat.Prime 1085332653253 :=
  certified 1085332653253 2 40 [2, 2, 3, 3, 3, 157, 64008767]
    ⟨p2, p2, p3, p3, p3, p157, p64008767⟩ (by decide +kernel)

theorem p1085745244019 : Nat.Prime 1085745244019 :=
  certified 1085745244019 2 40 [2, 193, 2812811513]
    ⟨p2, p193, p2812811513⟩ (by decide +kernel)

theorem p1085932810549 : Nat.Prime 1085932810549 :=
  certified 1085932810549 6 40 [2, 2, 3, 3, 3, 3, 3351644477]
    ⟨p2, p2, p3, p3, p3, p3, p3351644477⟩ (by decide +kernel)

theorem p1085953652261 : Nat.Prime 1085953652261 :=
  certified 1085953652261 2 40 [2, 2, 5, 54297682613]
    ⟨p2, p2, p5, p54297682613⟩ (by decide +kernel)

theorem p1085991167879 : Nat.Prime 1085991167879 :=
  certified 1085991167879 7 40 [2, 542995583939]
    ⟨p2, p542995583939⟩ (by decide +kernel)

theorem p1086203768519 : Nat.Prime 1086203768519 :=
  certified 1086203768519 7 40 [2, 11, 2039, 3229, 7499]
    ⟨p2, p11, p2039, p3229, p7499⟩ (by decide +kernel)

theorem p1086270470827 : Nat.Prime 1086270470827 :=
  certified 1086270470827 5 40 [2, 3, 181045078471]
    ⟨p2, p3, p181045078471⟩ (by decide +kernel)

theorem p1086408051437 : Nat.Prime 1086408051437 :=
  certified 1086408051437 2 40 [2, 2, 829, 327626071]
    ⟨p2, p2, p829, p327626071⟩ (by decide +kernel)

theorem p1086704087233 : Nat.Prime 1086704087233 :=
  certified 1086704087233 11 40 [2, 2, 2, 2, 2, 2, 3, 37, 10859, 14087]
    ⟨p2, p2, p2, p2, p2, p2, p3, p37, p10859, p14087⟩ (by decide +kernel)

theorem p1086741615959 : Nat.Prime 1086741615959 :=
  certified 1086741615959 17 40 [2, 97, 4561, 1228187]
    ⟨p2, p97, p4561, p1228187⟩ (by decide +kernel)

theorem p1087033526827 : Nat.Prime 1087033526827 :=
  certified 1087033526827 2 40 [2, 3, 13, 12011, 1160297]
    ⟨p2, p3, p13, p12011, p1160297⟩ (by decide +kernel)

theorem p1087392213917 : Nat.Prime 1087392213917 :=
  certified 1087392213917 2 40 [2, 2, 79, 89, 38664209]
    ⟨p2, p2, p79, p89, p38664209⟩ (by decide +kernel)

theorem p1087642495799 : Nat.Prime 1087642495799 :=
  certified 1087642495799 13 40 [2, 543821247899]
    ⟨p2, p543821247899⟩ (by decide +kernel)

theorem p1087896978451 : Nat.Prime 1087896978451 :=
  certified 1087896978451 2 40 [2, 3, 3, 5, 5, 2417548841]
    ⟨p2, p3, p3, p5, p5, p2417548841⟩ (by decide +kernel)

theorem p1087947044189 : Nat.Prime 1087947044189 :=
  certified 1087947044189 2 40 [2, 2, 79, 89, 38683937]
    ⟨p2, p2, p79, p89, p38683937⟩ (by decide +kernel)

theorem p1088034661877 : Nat.Prime 1088034661877 :=
  certified 1088034661877 2 40 [2, 2, 19, 239, 719, 83311]
    ⟨p2, p2, p19, p239, p719, p83311⟩ (by decide +kernel)

theorem p1088635563959 : Nat.Prime 1088635563959 :=
  certified 1088635563959 11 40 [2, 2347, 231920657]
    ⟨p2, p2347, p231920657⟩ (by decide +kernel)

theorem p1088794163131 : Nat.Prime 1088794163131 :=
  certified 1088794163131 3 40 [2, 3, 5, 36293138771]
    ⟨p2, p3, p5, p36293138771⟩ (by decide +kernel)

theorem p1088823380069 : Nat.Prime 1088823380069 :=
  certified 1088823380069 2 40 [2, 2, 90787, 2998291]
    ⟨p2, p2, p90787, p2998291⟩ (by decide +kernel)

theorem p1088919381167 : Nat.Prime 1088919381167 :=
  certified 1088919381167 5 40 [2, 544459690583]
    ⟨p2, p544459690583⟩ (by decide +kernel)

theorem p1089082175219 : Nat.Prime 1089082175219 :=
  certified 1089082175219 2 40 [2, 1291, 421797899]
    ⟨p2, p1291, p421797899⟩ (by decide +kernel)

theorem p1089357700727 : Nat.Prime 1089357700727 :=
  certified 1089357700727 5 40 [2, 1429, 3229, 118043]
    ⟨p2, p1429, p3229, p118043⟩ (by decide +kernel)

theorem p1089449550281 : Nat.Prime 1089449550281 :=
  certified 1089449550281 6 40 [2, 2, 2, 5, 7, 13, 31, 37, 260941]
    ⟨p2, p2, p2, p5, p7, p13, p31, p37, p260941⟩ (by decide +kernel)

theorem p1089662489159 : Nat.Prime 1089662489159 :=
  certified 1089662489159 37 40 [2, 599, 909568021]
    ⟨p2, p599, p909568021⟩ (by decide +kernel)

theorem p1089670840109 : Nat.Prime 1089670840109 :=
  certified 1089670840109 2 40 [2, 2, 272417710027]
    ⟨p2, p2, p272417710027⟩ (by decide +kernel)

theorem p1090021608671 : Nat.Prime 1090021608671 :=
  certified 1090021608671 7 40 [2, 5, 13109, 8315063]
    ⟨p2, p5, p13109, p8315063⟩ (by decide +kernel)

theorem p1090226251319 : Nat.Prime 1090226251319 :=
  certified 1090226251319 7 40 [2, 545113125659]
    ⟨p2, p545113125659⟩ (by decide +kernel)

theorem p1090272193877 : Nat.Prime 1090272193877 :=
  certified 1090272193877 2 40 [2, 2, 27449, 9929981]
    ⟨p2, p2, p27449, p9929981⟩ (by decide +kernel)

theorem p1090309783601 : Nat.Prime 1090309783601 :=
  certified 1090309783601 3 40 [2, 2, 2, 2, 5, 5, 23, 227, 522079]
    ⟨p2, p2, p2, p2, p5, p5, p23, p227, p522079⟩ (by decide +kernel)

theorem p1090313960707 : Nat.Prime 1090313960707 :=
  certified 1090313960707 2 40 [2, 3, 3, 85313, 710009]
    ⟨p2, p3, p3, p85313, p710009⟩ (by decide +kernel)

theorem p1091015763269 : Nat.Prime 1091015763269 :=
  certified 1091015763269 2 40 [2, 2, 563, 484465259]
    ⟨p2, p2, p563, p484465259⟩ (by decide +kernel)

theorem p1091040831619 : Nat.Prime 1091040831619 :=
  certified 1091040831619 7 40 [2, 3, 29, 6270349607]
    ⟨p2, p3, p29, p6270349607⟩ (by decide +kernel)

theorem p1091162000473 : Nat.Prime 1091162000473 :=
  certified 1091162000473 5 40 [2, 2, 2, 3, 47, 73, 13251263]
    ⟨p2, p2, p2, p3, p47, p73, p13251263⟩ (by decide +kernel)

theorem p1091216319707 : Nat.Prime 1091216319707 :=
  certified 1091216319707 2 40 [2, 199, 271, 10117157]
    ⟨p2, p199, p271, p10117157⟩ (by decide +kernel)

theorem p1091375106719 : Nat.Prime 1091375106719 :=
  certified 1091375106719 7 40 [2, 13, 41975965643]
    ⟨p2, p13, p41975965643⟩ (by decide +kernel)

theorem p1091454504527 : Nat.Prime 1091454504527 :=
  certified 1091454504527 5 40 [2, 545727252263]
    ⟨p2, p545727252263⟩ (by decide +kernel)

theorem p1091467041277 : Nat.Prime 1091467041277 :=
  certified 1091467041277 2 40 [2, 2, 3, 61, 257, 5801849]
    ⟨p2, p2, p3, p61, p257, p5801849⟩ (by decide +kernel)

theorem p1091504651981 : Nat.Prime 1091504651981 :=
  certified 1091504651981 10 40 [2, 2, 5, 131, 416604829]
    ⟨p2, p2, p5, p131, p416604829⟩ (by decide +kernel)

theorem p1091563158661 : Nat.Prime 1091563158661 :=
  certified 1091563158661 2 40 [2, 2, 3, 5, 13, 2251, 621697]
    ⟨p2, p2, p3, p5, p13, p2251, p621697⟩ (by decide +kernel)

theorem p1091625846403 : Nat.Prime 1091625846403 :=
  certified 1091625846403 2 40 [2, 3, 7, 7, 13, 285616391]
    ⟨p2, p3, p7, p7, p13, p285616391⟩ (by decide +kernel)

theorem p1091793022259 : Nat.Prime 1091793022259 :=
  certified 1091793022259 2 40 [2, 545896511129]
    ⟨p2, p545896511129⟩ (by decide +kernel)

theorem p1092344793347 : Nat.Prime 1092344793347 :=
  certified 1092344793347 2 40 [2, 546172396673]
    ⟨p2, p546172396673⟩ (by decide +kernel)

theorem p1092503662363 : Nat.Prime 1092503662363 :=
  certified 1092503662363 3 40 [2, 3, 3, 3, 7, 73, 39592073]
    ⟨p2, p3, p3, p3, p7, p73, p39592073⟩ (by decide +kernel)

theorem p1092521359859 : Nat.Prime 1092521359859 :=
  certified 1092521359859 2 40 [2, 79, 6914692151]
    ⟨p2, p79, p6914692151⟩ (by decide +kernel)

theorem p1092604006561 : Nat.Prime 1092604006561 :=
  certified 1092604006561 19 40 [2, 2, 2, 2, 2, 3, 5, 11, 5939, 34843]
    ⟨p2, p2, p2, p2, p2, p3, p5, p11, p5939, p34843⟩ (by decide +kernel)

theorem p1092666724229 : Nat.Prime 1092666724229 :=
  certified 1092666724229 2 40 [2, 2, 41, 6662601977]
    ⟨p2, p2, p41, p6662601977⟩ (by decide +kernel)

theorem p1092670904987 : Nat.Prime 1092670904987 :=
  certified 1092670904987 2 40 [2, 546335452493]
    ⟨p2, p546335452493⟩ (by decide +kernel)

theorem p1092846524437 : Nat.Prime 1092846524437 :=
  certified 1092846524437 2 40 [2, 2, 3, 3, 43, 705973207]
    ⟨p2, p2, p3, p3, p43, p705973207⟩ (by decide +kernel)

theorem p1092909248741 : Nat.Prime 1092909248741 :=
  certified 1092909248741 2 40 [2, 2, 5, 41, 1332816157]
    ⟨p2, p2, p5, p41, p1332816157⟩ (by decide +kernel)

theorem p1093130888687 : Nat.Prime 1093130888687 :=
  certified 1093130888687 5 40 [2, 24821, 22020283]
    ⟨p2, p24821, p22020283⟩ (by decide +kernel)

theorem p1093193622419 : Nat.Prime 1093193622419 :=
  certified 1093193622419 2 40 [2, 546596811209]
    ⟨p2, p546596811209⟩ (by decide +kernel)

theorem p1093469666987 : Nat.Prime 1093469666987 :=
  certified 1093469666987 2 40 [2, 546734833493]
    ⟨p2, p546734833493⟩ (by decide +kernel)

theorem p1093549141387 : Nat.Prime 1093549141387 :=
  certified 1093549141387 2 40 [2, 3, 3, 13, 4157, 1124197]
    ⟨p2, p3, p3, p13, p4157, p1124197⟩ (by decide +kernel)

theorem p1093553379371 : Nat.Prime 1093553379371 :=
  certified 1093553379371 2 40 [2, 5, 509, 214843493]
    ⟨p2, p5, p509, p214843493⟩ (by decide +kernel)

theorem p1093642114403 : Nat.Prime 1093642114403 :=
  certified 1093642114403 2 40 [2, 71, 7701705031]
    ⟨p2, p71, p7701705031⟩ (by decide +kernel)

theorem p1093695548377 : Nat.Prime 1093695548377 :=
  certified 1093695548377 5 40 [2, 2, 2, 3, 174299, 261451]
    ⟨p2, p2, p2, p3, p174299, p261451⟩ (by decide +kernel)

theorem p1093701273053 : Nat.Prime 1093701273053 :=
  certified 1093701273053 2 40 [2, 2, 273425318263]
    ⟨p2, p2, p273425318263⟩ (by decide +kernel)

theorem p1093758297019 : Nat.Prime 1093758297019 :=
  certified 1093758297019 2 40 [2, 3, 17, 23, 4091, 113963]
    ⟨p2, p3, p17, p23, p4091, p113963⟩ (by decide +kernel)

theorem p1094176668833 : Nat.Prime 1094176668833 :=
  certified 1094176668833 3 40 [2, 2, 2, 2, 2, 13, 19, 47, 107, 27527]
    ⟨p2, p2, p2, p2, p2, p13, p19, p47, p107, p27527⟩ (by decide +kernel)

theorem p1094387630669 : Nat.Prime 1094387630669 :=
  certified 1094387630669 2 40 [2, 2, 227, 1205272721]
    ⟨p2, p2, p227, p1205272721⟩ (by decide +kernel)

theorem p1094616045109 : Nat.Prime 1094616045109 :=
  certified 1094616045109 2 40 [2, 2, 3, 3, 3, 17, 17, 35070359]
    ⟨p2, p2, p3, p3, p3, p17, p17, p35070359⟩ (by decide +kernel)

theorem p1094888084107 : Nat.Prime 1094888084107 :=
  certified 1094888084107 2 40 [2, 3, 17, 1523, 7048061]
    ⟨p2, p3, p17, p1523, p7048061⟩ (by decide +kernel)

theorem p1094938310441 : Nat.Prime 1094938310441 :=
  certified 1094938310441 3 40 [2, 2, 2, 5, 13, 20123, 104639]
    ⟨p2, p2, p2, p5, p13, p20123, p104639⟩ (by decide +kernel)

theorem p1095428074051 : Nat.Prime 1095428074051 :=
  certified 1095428074051 10 40 [2, 3, 3, 3, 5, 5, 811428203]
    ⟨p2, p3, p3, p3, p5, p5, p811428203⟩ (by decide +kernel)

theorem p1095553675967 : Nat.Prime 1095553675967 :=
  certified 1095553675967 5 40 [2, 239, 2291953297]
    ⟨p2, p239, p2291953297⟩ (by decide +kernel)

theorem p1095603917509 : Nat.Prime 1095603917509 :=
  certified 1095603917509 2 40 [2, 2, 3, 3, 139, 211, 1037657]
    ⟨p2, p2, p3, p3, p139, p211, p1037657⟩ (by decide +kernel)

theorem p1096123147627 : Nat.Prime 1096123147627 :=
  certified 1096123147627 2 40 [2, 3, 13, 2843, 4942969]
    ⟨p2, p3, p13, p2843, p4942969⟩ (by decide +kernel)

theorem p1096433069387 : Nat.Prime 1096433069387 :=
  certified 1096433069387 2 40 [2, 548216534693]
    ⟨p2, p548216534693⟩ (by decide +kernel)

theorem p1096483331117 : Nat.Prime 1096483331117 :=
  certified 1096483331117 2 40 [2, 2, 31, 619, 14285311]
    ⟨p2, p2, p31, p619, p14285311⟩ (by decide +kernel)

theorem p1096487519663 : Nat.Prime 1096487519663 :=
  certified 1096487519663 5 40 [2, 13967, 39252793]
    ⟨p2, p13967, p39252793⟩ (by decide +kernel)

theorem p1096571291909 : Nat.Prime 1096571291909 :=
  certified 1096571291909 2 40 [2, 2, 274142822977]
    ⟨p2, p2, p274142822977⟩ (by decide +kernel)

theorem p1096688578439 : Nat.Prime 1096688578439 :=
  certified 1096688578439 11 40 [2, 23, 191, 124822283]
    ⟨p2, p23, p191, p124822283⟩ (by decide +kernel)

theorem p1096776547421 : Nat.Prime 1096776547421 :=
  certified 1096776547421 2 40 [2, 2, 5, 3863, 14195917]
    ⟨p2, p2, p5, p3863, p14195917⟩ (by decide +kernel)

theorem p1097212255261 : Nat.Prime 1097212255261 :=
  certified 1097212255261 2 40 [2, 2, 3, 5, 11, 1662442811]
    ⟨p2, p2, p3, p5, p11, p1662442811⟩ (by decide +kernel)

theorem p1097254154989 : Nat.Prime 1097254154989 :=
  certified 1097254154989 2 40 [2, 2, 3, 3, 29, 1051009727]
    ⟨p2, p2, p3, p3, p29, p1051009727⟩ (by decide +kernel)

theorem p1097325385417 : Nat.Prime 1097325385417 :=
  certified 1097325385417 11 40 [2, 2, 2, 3, 3, 13, 1172356181]
    ⟨p2, p2, p2, p3, p3, p13, p1172356181⟩ (by decide +kernel)

theorem p1097782157779 : Nat.Prime 1097782157779 :=
  certified 1097782157779 3 40 [2, 3, 182963692963]
    ⟨p2, p3, p182963692963⟩ (by decide +kernel)

theorem p1097825611763 : Nat.Prime 1097825611763 :=
  certified 1097825611763 2 40 [2, 11, 29, 1720729799]
    ⟨p2, p11, p29, p1720729799⟩ (by decide +kernel)

theorem p1098142613927 : Nat.Prime 1098142613927 :=
  certified 1098142613927 5 40 [2, 549071306963]
    ⟨p2, p549071306963⟩ (by decide +kernel)

theorem p1098155189039 : Nat.Prime 1098155189039 :=
  certified 1098155189039 19 40 [2, 37, 14839934987]
    ⟨p2, p37, p14839934987⟩ (by decide +kernel)

theorem p1098172374023 : Nat.Prime 1098172374023 :=
  certified 1098172374023 5 40 [2, 549086187011]
    ⟨p2, p549086187011⟩ (by decide +kernel)

theorem p1098243216797 : Nat.Prime 1098243216797 :=
  certified 1098243216797 2 40 [2, 2, 11, 24960073109]
    ⟨p2, p2, p11, p24960073109⟩ (by decide +kernel)

theorem p1098280944119 : Nat.Prime 1098280944119 :=
  certified 1098280944119 7 40 [2, 549140472059]
    ⟨p2, p549140472059⟩ (by decide +kernel)

theorem p1098297711769 : Nat.Prime 1098297711769 :=
  certified 1098297711769 7 40 [2, 2, 2, 3, 4339, 10546763]
    ⟨p2, p2, p2, p3, p4339, p10546763⟩ (by decide +kernel)

theorem p1098318672047 : Nat.Prime 1098318672047 :=
  certified 1098318672047 5 40 [2, 313, 1754502671]
    ⟨p2, p313, p1754502671⟩ (by decide +kernel)

theorem p1098360589693 : Nat.Prime 1098360589693 :=
  certified 1098360589693 5 40 [2, 2, 3, 3361, 27232981]
    ⟨p2, p2, p3, p3361, p27232981⟩ (by decide +kernel)

theorem p1098750493307 : Nat.Prime 1098750493307 :=
  certified 1098750493307 2 40 [2, 549375246653]
    ⟨p2, p549375246653⟩ (by decide +kernel)

theorem p1098876282503 : Nat.Prime 1098876282503 :=
  certified 1098876282503 5 40 [2, 23, 23888614837]
    ⟨p2, p23, p23888614837⟩ (by decide +kernel)

theorem p1098951759097 : Nat.Prime 1098951759097 :=
  certified 1098951759097 7 40 [2, 2, 2, 3, 49057, 933397]
    ⟨p2, p2, p2, p3, p49057, p933397⟩ (by decide +kernel)

theorem p1099023045647 : Nat.Prime 1099023045647 :=
  certified 1099023045647 5 40 [2, 37, 71, 209178349]
    ⟨p2, p37, p71, p209178349⟩ (by decide +kernel)

theorem p1099052399387 : Nat.Prime 1099052399387 :=
  certified 1099052399387 2 40 [2, 31, 17726651603]
    ⟨p2, p31, p17726651603⟩ (by decide +kernel)

theorem p1099123688827 : Nat.Prime 1099123688827 :=
  certified 1099123688827 3 40 [2, 3, 3, 61062427157]
    ⟨p2, p3, p3, p61062427157⟩ (by decide +kernel)

theorem p1099366929047 : Nat.Prime 1099366929047 :=
  certified 1099366929047 5 40 [2, 549683464523]
    ⟨p2, p549683464523⟩ (by decide +kernel)

theorem p1099387899193 : Nat.Prime 1099387899193 :=
  certified 1099387899193 10 40 [2, 2, 2, 3, 11, 4164348103]
    ⟨p2, p2, p2, p3, p11, p4164348103⟩ (by decide +kernel)

theorem p1099501142029 : Nat.Prime 1099501142029 :=
  certified 1099501142029 7 40 [2, 2, 3, 599, 152963431]
    ⟨p2, p2, p3, p599, p152963431⟩ (by decide +kernel)

theorem p1099505336089 : Nat.Prime 1099505336089 :=
  certified 1099505336089 7 40 [2, 2, 2, 3, 541, 84681557]
    ⟨p2, p2, p2, p3, p541, p84681557⟩ (by decide +kernel)

theorem p1099689892919 : Nat.Prime 1099689892919 :=
  certified 1099689892919 7 41 [2, 599, 917938141]
    ⟨p2, p599, p917938141⟩ (by decide +kernel)

theorem p1099731839749 : Nat.Prime 1099731839749 :=
  certified 1099731839749 2 41 [2, 2, 3, 199, 2083, 221087]
    ⟨p2, p2, p3, p199, p2083, p221087⟩ (by decide +kernel)

theorem p1099734964859 : Nat.Prime 1099734964859 :=
  certified 1099734964859 2 41 [2, 15551, 35358979]
    ⟨p2, p15551, p35358979⟩ (by decide +kernel)

theorem p1099807346063 : Nat.Prime 1099807346063 :=
  certified 1099807346063 5 41 [2, 9011, 61025821]
    ⟨p2, p9011, p61025821⟩ (by decide +kernel)

theorem p1100142961103 : Nat.Prime 1100142961103 :=
  certified 1100142961103 5 41 [2, 10067, 54641053]
    ⟨p2, p10067, p54641053⟩ (by decide +kernel)

theorem p1100562551927 : Nat.Prime 1100562551927 :=
  certified 1100562551927 5 41 [2, 239, 2302432117]
    ⟨p2, p239, p2302432117⟩ (by decide +kernel)

theorem p1100646479677 : Nat.Prime 1100646479677 :=
  certified 1100646479677 2 41 [2, 2, 3, 91720539973]
    ⟨p2, p2, p3, p91720539973⟩ (by decide +kernel)

theorem p1100822738399 : Nat.Prime 1100822738399 :=
  certified 1100822738399 13 41 [2, 827, 665551837]
    ⟨p2, p827, p665551837⟩ (by decide +kernel)

theorem p1101364192679 : Nat.Prime 1101364192679 :=
  certified 1101364192679 7 41 [2, 550682096339]
    ⟨p2, p550682096339⟩ (by decide +kernel)

theorem p1101742030309 : Nat.Prime 1101742030309 :=
  certified 1101742030309 2 41 [2, 2, 3, 17, 5400696227]
    ⟨p2, p2, p3, p17, p5400696227⟩ (by decide +kernel)

theorem p1101968763989 : Nat.Prime 1101968763989 :=
  certified 1101968763989 2 41 [2, 2, 1999, 137815003]
    ⟨p2, p2, p1999, p137815003⟩ (by decide +kernel)

theorem p1102023351349 : Nat.Prime 1102023351349 :=
  certified 1102023351349 6 41 [2, 2, 3, 91835279279]
    ⟨p2, p2, p3, p91835279279⟩ (by decide +kernel)

theorem p1102287909817 : Nat.Prime 1102287909817 :=
  certified 1102287909817 11 41 [2, 2, 2, 3, 3, 15309554303]
    ⟨p2, p2, p2, p3, p3, p15309554303⟩ (by decide +kernel)

theorem p1102665906187 : Nat.Prime 1102665906187 :=
  certified 1102665906187 3 41 [2, 3, 13, 19, 744039073]
    ⟨p2, p3, p13, p19, p744039073⟩ (by decide +kernel)

theorem p1102791919277 : Nat.Prime 1102791919277 :=
  certified 1102791919277 2 41 [2, 2, 1201, 229557019]
    ⟨p2, p2, p1201, p229557019⟩ (by decide +kernel)

theorem p1103165800469 : Nat.Prime 1103165800469 :=
  certified 1103165800469 2 41 [2, 2, 101, 2730608417]
    ⟨p2, p2, p101, p2730608417⟩ (by decide +kernel)

theorem p1103321251871 : Nat.Prime 1103321251871 :=
  certified 1103321251871 13 41 [2, 5, 17, 6490125011]
    ⟨p2, p5, p17, p6490125011⟩ (by decide +kernel)

theorem p1103417890747 : Nat.Prime 1103417890747 :=
  certified 1103417890747 3 41 [2, 3, 23, 7995781817]
    ⟨p2, p3, p23, p7995781817⟩ (by decide +kernel)

theorem p1103447303347 : Nat.Prime 1103447303347 :=
  certified 1103447303347 2 41 [2, 3, 183907883891]
    ⟨p2, p3, p183907883891⟩ (by decide +kernel)

theorem p1103783473267 : Nat.Prime 1103783473267 :=
  certified 1103783473267 2 41 [2, 3, 19, 67, 1877, 76991]
    ⟨p2, p3, p19, p67, p1877, p76991⟩ (by decide +kernel)

theorem p1104039836303 : Nat.Prime 1104039836303 :=
  certified 1104039836303 5 41 [2, 13, 73, 581685899]
    ⟨p2, p13, p73, p581685899⟩ (by decide +kernel)

theorem p1104363486673 : Nat.Prime 1104363486673 :=
  certified 1104363486673 10 41 [2, 2, 2, 2, 3, 23007572639]
    ⟨p2, p2, p2, p2, p3, p23007572639⟩ (by decide +kernel)

theorem p1104388707979 : Nat.Prime 1104388707979 :=
  certified 1104388707979 2 41 [2, 3, 3, 61354928221]
    ⟨p2, p3, p3, p61354928221⟩ (by decide +kernel)

theorem p1104418131533 : Nat.Prime 1104418131533 :=
  certified 1104418131533 2 41 [2, 2, 2861, 96506303]
    ⟨p2, p2, p2861, p96506303⟩ (by decide +kernel)

theorem p1104519023519 : Nat.Prime 1104519023519 :=
  certified 1104519023519 7 41 [2, 61, 36887, 245437]
    ⟨p2, p61, p36887, p245437⟩ (by decide +kernel)

theorem p1104615714029 : Nat.Prime 1104615714029 :=
  certified 1104615714029 2 41 [2, 2, 276153928507]
    ⟨p2, p2, p276153928507⟩ (by decide +kernel)

theorem p1104746042759 : Nat.Prime 1104746042759 :=
  certified 1104746042759 7 41 [2, 179, 1523, 2026187]
    ⟨p2, p179, p1523, p2026187⟩ (by decide +kernel)

theorem p1104767064187 : Nat.Prime 1104767064187 :=
  certified 1104767064187 2 41 [2, 3, 184127844031]
    ⟨p2, p3, p184127844031⟩ (by decide +kernel)

theorem p1105650146989 : Nat.Prime 1105650146989 :=
  certified 1105650146989 2 41 [2, 2, 3, 3, 3, 43, 181, 1315367]
    ⟨p2, p2, p3, p3, p3, p43, p181, p1315367⟩ (by decide +kernel)

theorem p1105763711713 : Nat.Prime 1105763711713 :=
  certified 1105763711713 7 41 [2, 2, 2, 2, 2, 3, 11, 11, 31, 353, 8699]
    ⟨p2, p2, p2, p2, p2, p3, p11, p11, p31, p353, p8699⟩ (by decide +kernel)

theorem p1105877282387 : Nat.Prime 1105877282387 :=
  certified 1105877282387 2 41 [2, 19, 29102033747]
    ⟨p2, p19, p29102033747⟩ (by decide +kernel)

theorem p1106066579713 : Nat.Prime 1106066579713 :=
  certified 1106066579713 5 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1440190859]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p1440190859⟩ (by decide +kernel)

theorem p1106786057513 : Nat.Prime 1106786057513 :=
  certified 1106786057513 3 41 [2, 2, 2, 103, 5107, 263009]
    ⟨p2, p2, p2, p103, p5107, p263009⟩ (by decide +kernel)

theorem p1106937556141 : Nat.Prime 1106937556141 :=
  certified 1106937556141 6 41 [2, 2, 3, 5, 13, 1419150713]
    ⟨p2, p2, p3, p5, p13, p1419150713⟩ (by decide +kernel)

theorem p1107000683861 : Nat.Prime 1107000683861 :=
  certified 1107000683861 3 41 [2, 2, 5, 55350034193]
    ⟨p2, p2, p5, p55350034193⟩ (by decide +kernel)

theorem p1107202704107 : Nat.Prime 1107202704107 :=
  certified 1107202704107 2 41 [2, 642683, 861391]
    ⟨p2, p642683, p861391⟩ (by decide +kernel)

theorem p1107295302899 : Nat.Prime 1107295302899 :=
  certified 1107295302899 2 41 [2, 553647651449]
    ⟨p2, p553647651449⟩ (by decide +kernel)

theorem p1107712045387 : Nat.Prime 1107712045387 :=
  certified 1107712045387 2 41 [2, 3, 3, 23671, 2599787]
    ⟨p2, p3, p3, p23671, p2599787⟩ (by decide +kernel)

theorem p1107909920233 : Nat.Prime 1107909920233 :=
  certified 1107909920233 5 41 [2, 2, 2, 3, 3, 751, 20489531]
    ⟨p2, p2, p2, p3, p3, p751, p20489531⟩ (by decide +kernel)

theorem p1108162552009 : Nat.Prime 1108162552009 :=
  certified 1108162552009 11 41 [2, 2, 2, 3, 46173439667]
    ⟨p2, p2, p2, p3, p46173439667⟩ (by decide +kernel)

theorem p1108192027847 : Nat.Prime 1108192027847 :=
  certified 1108192027847 5 41 [2, 554096013923]
    ⟨p2, p554096013923⟩ (by decide +kernel)

theorem p1108541554067 : Nat.Prime 1108541554067 :=
  certified 1108541554067 2 41 [2, 139, 3987559547]
    ⟨p2, p139, p3987559547⟩ (by decide +kernel)

theorem p1108592092583 : Nat.Prime 1108592092583 :=
  certified 1108592092583 5 41 [2, 13, 61, 698986187]
    ⟨p2, p13, p61, p698986187⟩ (by decide +kernel)

theorem p1108794258037 : Nat.Prime 1108794258037 :=
  certified 1108794258037 2 41 [2, 2, 3, 3, 659, 46737239]
    ⟨p2, p2, p3, p3, p659, p46737239⟩ (by decide +kernel)

theorem p1108931291753 : Nat.Prime 1108931291753 :=
  certified 1108931291753 3 41 [2, 2, 2, 17, 8153906557]
    ⟨p2, p2, p2, p17, p8153906557⟩ (by decide +kernel)

theorem p1109480915759 : Nat.Prime 1109480915759 :=
  certified 1109480915759 13 41 [2, 554740457879]
    ⟨p2, p554740457879⟩ (by decide +kernel)

theorem p1109653666799 : Nat.Prime 1109653666799 :=
  certified 1109653666799 13 41 [2, 61, 9095521859]
    ⟨p2, p61, p9095521859⟩ (by decide +kernel)

theorem p1109780078027 : Nat.Prime 1109780078027 :=
  certified 1109780078027 2 41 [2, 683, 812430511]
    ⟨p2, p683, p812430511⟩ (by decide +kernel)

theorem p1109843287079 : Nat.Prime 1109843287079 :=
  certified 1109843287079 7 41 [2, 554921643539]
    ⟨p2, p554921643539⟩ (by decide +kernel)

theorem p1109855928983 : Nat.Prime 1109855928983 :=
  certified 1109855928983 5 41 [2, 554927964491]
    ⟨p2, p554927964491⟩ (by decide +kernel)

theorem p1109944424467 : Nat.Prime 1109944424467 :=
  certified 1109944424467 5 41 [2, 3, 3, 3, 3, 17, 4783, 84263]
    ⟨p2, p3, p3, p3, p3, p17, p4783, p84263⟩ (by decide +kernel)

theorem p1110032923541 : Nat.Prime 1110032923541 :=
  certified 1110032923541 3 41 [2, 2, 5, 55501646177]
    ⟨p2, p2, p5, p55501646177⟩ (by decide +kernel)

theorem p1110058209647 : Nat.Prime 1110058209647 :=
  certified 1110058209647 5 41 [2, 555029104823]
    ⟨p2, p555029104823⟩ (by decide +kernel)

theorem p1110264723479 : Nat.Prime 1110264723479 :=
  certified 1110264723479 7 41 [2, 10789, 51453551]
    ⟨p2, p10789, p51453551⟩ (by decide +kernel)

theorem p1110551345741 : Nat.Prime 1110551345741 :=
  certified 1110551345741 2 41 [2, 2, 5, 67, 828769661]
    ⟨p2, p2, p5, p67, p828769661⟩ (by decide +kernel)

theorem p1110846437081 : Nat.Prime 1110846437081 :=
  certified 1110846437081 3 41 [2, 2, 2, 5, 105397, 263491]
    ⟨p2, p2, p2, p5, p105397, p263491⟩ (by decide +kernel)

theorem p1110854868797 : Nat.Prime 1110854868797 :=
  certified 1110854868797 2 41 [2, 2, 149, 1863850451]
    ⟨p2, p2, p149, p1863850451⟩ (by decide +kernel)

theorem p1111044591719 : Nat.Prime 1111044591719 :=
  certified 1111044591719 29 41 [2, 555522295859]
    ⟨p2, p555522295859⟩ (by decide +kernel)

theorem p1111196381627 : Nat.Prime 1111196381627 :=
  certified 1111196381627 2 41 [2, 555598190813]
    ⟨p2, p555598190813⟩ (by decide +kernel)

theorem p1111428303023 : Nat.Prime 1111428303023 :=
  certified 1111428303023 5 41 [2, 181, 5399, 568669]
    ⟨p2, p181, p5399, p568669⟩ (by decide +kernel)

theorem p1111436737007 : Nat.Prime 1111436737007 :=
  certified 1111436737007 5 41 [2, 195863, 2837281]
    ⟨p2, p195863, p2837281⟩ (by decide +kernel)

theorem p1111567467259 : Nat.Prime 1111567467259 :=
  certified 1111567467259 2 41 [2, 3, 3, 3, 26881, 765767]
    ⟨p2, p3, p3, p3, p26881, p765767⟩ (by decide +kernel)

theorem p1111693987981 : Nat.Prime 1111693987981 :=
  certified 1111693987981 2 41 [2, 2, 3, 3, 5, 13229, 466859]
    ⟨p2, p2, p3, p3, p5, p13229, p466859⟩ (by decide +kernel)

theorem p1112006103269 : Nat.Prime 1112006103269 :=
  certified 1112006103269 2 41 [2, 2, 278001525817]
    ⟨p2, p2, p278001525817⟩ (by decide +kernel)

theorem p1112018757527 : Nat.Prime 1112018757527 :=
  certified 1112018757527 5 41 [2, 556009378763]
    ⟨p2, p556009378763⟩ (by decide +kernel)

theorem p1112263420319 : Nat.Prime 1112263420319 :=
  certified 1112263420319 7 41 [2, 556131710159]
    ⟨p2, p556131710159⟩ (by decide +kernel)

theorem p1112335136909 : Nat.Prime 1112335136909 :=
  certified 1112335136909 2 41 [2, 2, 252289, 1102243]
    ⟨p2, p2, p252289, p1102243⟩ (by decide +kernel)

theorem p1112347792987 : Nat.Prime 1112347792987 :=
  certified 1112347792987 2 41 [2, 3, 3881, 47768951]
    ⟨p2, p3, p3881, p47768951⟩ (by decide +kernel)

theorem p1112427950069 : Nat.Prime 1112427950069 :=
  certified 1112427950069 2 41 [2, 2, 2017, 137881501]
    ⟨p2, p2, p2017, p137881501⟩ (by decide +kernel)

theorem p1112714851439 : Nat.Prime 1112714851439 :=
  certified 1112714851439 7 41 [2, 4327, 128578097]
    ⟨p2, p4327, p128578097⟩ (by decide +kernel)

theorem p1112870975327 : Nat.Prime 1112870975327 :=
  certified 1112870975327 5 41 [2, 11, 47, 1621, 663959]
    ⟨p2, p11, p47, p1621, p663959⟩ (by decide +kernel)

theorem p1113314088581 : Nat.Prime 1113314088581 :=
  certified 1113314088581 2 41 [2, 2, 5, 55665704429]
    ⟨p2, p2, p5, p55665704429⟩ (by decide +kernel)

theorem p1113588441269 : Nat.Prime 1113588441269 :=
  certified 1113588441269 2 41 [2, 2, 67, 4155180751]
    ⟨p2, p2, p67, p4155180751⟩ (by decide +kernel)

theorem p1113592662341 : Nat.Prime 1113592662341 :=
  certified 1113592662341 3 41 [2, 2, 5, 1051, 6047, 8761]
    ⟨p2, p2, p5, p1051, p6047, p8761⟩ (by decide +kernel)

theorem p1113917708927 : Nat.Prime 1113917708927 :=
  certified 1113917708927 5 41 [2, 11, 709, 971, 73547]
    ⟨p2, p11, p709, p971, p73547⟩ (by decide +kernel)

theorem p1114019031833 : Nat.Prime 1114019031833 :=
  certified 1114019031833 3 41 [2, 2, 2, 7, 75391, 263867]
    ⟨p2, p2, p2, p7, p75391, p263867⟩ (by decide +kernel)

theorem p1114086583007 : Nat.Prime 1114086583007 :=
  certified 1114086583007 5 41 [2, 193, 839, 3440089]
    ⟨p2, p193, p839, p3440089⟩ (by decide +kernel)

theorem p1114314583267 : Nat.Prime 1114314583267 :=
  certified 1114314583267 2 41 [2, 3, 3, 23, 467, 5763557]
    ⟨p2, p3, p3, p23, p467, p5763557⟩ (by decide +kernel)

theorem p1115366219837 : Nat.Prime 1115366219837 :=
  certified 1115366219837 2 41 [2, 2, 11, 112199, 225931]
    ⟨p2, p2, p11, p112199, p225931⟩ (by decide +kernel)

theorem p1115792928709 : Nat.Prime 1115792928709 :=
  certified 1115792928709 2 41 [2, 2, 3, 92982744059]
    ⟨p2, p2, p3, p92982744059⟩ (by decide +kernel)

theorem p1115868984313 : Nat.Prime 1115868984313 :=
  certified 1115868984313 5 41 [2, 2, 2, 3, 1861, 24983633]
    ⟨p2, p2, p2, p3, p1861, p24983633⟩ (by decide +kernel)

theorem p1116114070367 : Nat.Prime 1116114070367 :=
  certified 1116114070367 5 41 [2, 406247, 1373689]
    ⟨p2, p406247, p1373689⟩ (by decide +kernel)

theorem p1116850313123 : Nat.Prime 1116850313123 :=
  certified 1116850313123 2 41 [2, 558425156561]
    ⟨p2, p558425156561⟩ (by decide +kernel)

theorem p1116887535019 : Nat.Prime 1116887535019 :=
  certified 1116887535019 2 41 [2, 3, 3, 84443, 734807]
    ⟨p2, p3, p3, p84443, p734807⟩ (by decide +kernel)

theorem p1116895989877 : Nat.Prime 1116895989877 :=
  certified 1116895989877 2 41 [2, 2, 3, 23, 5503, 735367]
    ⟨p2, p2, p3, p23, p5503, p735367⟩ (by decide +kernel)

theorem p1116976310419 : Nat.Prime 1116976310419 :=
  certified 1116976310419 7 41 [2, 3, 137869, 1350287]
    ⟨p2, p3, p137869, p1350287⟩ (by decide +kernel)

theorem p1117255341997 : Nat.Prime 1117255341997 :=
  certified 1117255341997 5 41 [2, 2, 3, 3, 43, 721741177]
    ⟨p2, p2, p3, p3, p43, p721741177⟩ (by decide +kernel)

theorem p1117864258627 : Nat.Prime 1117864258627 :=
  certified 1117864258627 2 41 [2, 3, 14779, 12606449]
    ⟨p2, p3, p14779, p12606449⟩ (by decide +kernel)

theorem p1117898092237 : Nat.Prime 1117898092237 :=
  certified 1117898092237 2 41 [2, 2, 3, 17, 43, 127439363]
    ⟨p2, p2, p3, p17, p43, p127439363⟩ (by decide +kernel)

theorem p1118079956387 : Nat.Prime 1118079956387 :=
  certified 1118079956387 2 41 [2, 19, 3761, 7823227]
    ⟨p2, p19, p3761, p7823227⟩ (by decide +kernel)

theorem p1118278755091 : Nat.Prime 1118278755091 :=
  certified 1118278755091 2 41 [2, 3, 3, 3, 5, 7, 7, 84525983]
    ⟨p2, p3, p3, p3, p5, p7, p7, p84525983⟩ (by decide +kernel)

theorem p1118392966297 : Nat.Prime 1118392966297 :=
  certified 1118392966297 5 41 [2, 2, 2, 3, 3, 30881, 503003]
    ⟨p2, p2, p2, p3, p3, p30881, p503003⟩ (by decide +kernel)

theorem p1118583332159 : Nat.Prime 1118583332159 :=
  certified 1118583332159 13 41 [2, 559291666079]
    ⟨p2, p559291666079⟩ (by decide +kernel)

theorem p1118689097707 : Nat.Prime 1118689097707 :=
  certified 1118689097707 3 41 [2, 3, 3, 23, 2702147579]
    ⟨p2, p3, p3, p23, p2702147579⟩ (by decide +kernel)

theorem p1119526937927 : Nat.Prime 1119526937927 :=
  certified 1119526937927 5 41 [2, 6529, 85734947]
    ⟨p2, p6529, p85734947⟩ (by decide +kernel)

theorem p1119890945989 : Nat.Prime 1119890945989 :=
  certified 1119890945989 2 41 [2, 2, 3, 3, 3, 3, 3, 3, 29, 1439, 9203]
    ⟨p2, p2, p3, p3, p3, p3, p3, p3, p29, p1439, p9203⟩ (by decide +kernel)

theorem p1120174574681 : Nat.Prime 1120174574681 :=
  certified 1120174574681 3 41 [2, 2, 2, 5, 7, 17, 4447, 52919]
    ⟨p2, p2, p2, p5, p7, p17, p4447, p52919⟩ (by decide +kernel)

theorem p1120187275099 : Nat.Prime 1120187275099 :=
  certified 1120187275099 2 41 [2, 3, 186697879183]
    ⟨p2, p3, p186697879183⟩ (by decide +kernel)

theorem p1120398963119 : Nat.Prime 1120398963119 :=
  certified 1120398963119 7 41 [2, 560199481559]
    ⟨p2, p560199481559⟩ (by decide +kernel)

theorem p1120691125117 : Nat.Prime 1120691125117 :=
  certified 1120691125117 5 41 [2, 2, 3, 3, 3, 23, 451163899]
    ⟨p2, p2, p3, p3, p3, p23, p451163899⟩ (by decide +kernel)

theorem p1120809694469 : Nat.Prime 1120809694469 :=
  certified 1120809694469 2 41 [2, 2, 13109, 21374813]
    ⟨p2, p2, p13109, p21374813⟩ (by decide +kernel)

theorem p1120911330317 : Nat.Prime 1120911330317 :=
  certified 1120911330317 2 41 [2, 2, 59, 4749624281]
    ⟨p2, p2, p59, p4749624281⟩ (by decide +kernel)

theorem p1120949444957 : Nat.Prime 1120949444957 :=
  certified 1120949444957 2 41 [2, 2, 11, 101, 919, 274471]
    ⟨p2, p2, p11, p101, p919, p274471⟩ (by decide +kernel)

theorem p1121000265527 : Nat.Prime 1121000265527 :=
  certified 1121000265527 5 41 [2, 3361, 10909, 15287]
    ⟨p2, p3361, p10909, p15287⟩ (by decide +kernel)

theorem p1121101909871 : Nat.Prime 1121101909871 :=
  certified 1121101909871 13 41 [2, 5, 112110190987]
    ⟨p2, p5, p112110190987⟩ (by decide +kernel)

theorem p1121478881923 : Nat.Prime 1121478881923 :=
  certified 1121478881923 2 41 [2, 3, 3, 3, 7, 107, 27727807]
    ⟨p2, p3, p3, p3, p7, p107, p27727807⟩ (by decide +kernel)

theorem p1121542422839 : Nat.Prime 1121542422839 :=
  certified 1121542422839 11 41 [2, 37, 61, 2593, 95819]
    ⟨p2, p37, p61, p2593, p95819⟩ (by decide +kernel)

theorem p1121622910487 : Nat.Prime 1121622910487 :=
  certified 1121622910487 7 41 [2, 13, 83, 433, 1200349]
    ⟨p2, p13, p83, p433, p1200349⟩ (by decide +kernel)

theorem p1121635619327 : Nat.Prime 1121635619327 :=
  certified 1121635619327 5 41 [2, 37, 15157238099]
    ⟨p2, p37, p15157238099⟩ (by decide +kernel)

theorem p1121771184767 : Nat.Prime 1121771184767 :=
  certified 1121771184767 5 41 [2, 560885592383]
    ⟨p2, p560885592383⟩ (by decide +kernel)

theorem p1121898284807 : Nat.Prime 1121898284807 :=
  certified 1121898284807 5 41 [2, 13, 1487, 29018113]
    ⟨p2, p13, p1487, p29018113⟩ (by decide +kernel)

theorem p1122101659829 : Nat.Prime 1122101659829 :=
  certified 1122101659829 2 41 [2, 2, 280525414957]
    ⟨p2, p2, p280525414957⟩ (by decide +kernel)

theorem p1122368617507 : Nat.Prime 1122368617507 :=
  certified 1122368617507 2 41 [2, 3, 187061436251]
    ⟨p2, p3, p187061436251⟩ (by decide +kernel)

theorem p1122639845183 : Nat.Prime 1122639845183 :=
  certified 1122639845183 5 41 [2, 561319922591]
    ⟨p2, p561319922591⟩ (by decide +kernel)

theorem p1122830571767 : Nat.Prime 1122830571767 :=
  certified 1122830571767 5 41 [2, 561415285883]
    ⟨p2, p561415285883⟩ (by decide +kernel)

theorem p1122957728773 : Nat.Prime 1122957728773 :=
  certified 1122957728773 2 41 [2, 2, 3, 11, 67, 126973963]
    ⟨p2, p2, p3, p11, p67, p126973963⟩ (by decide +kernel)

theorem p1123055225987 : Nat.Prime 1123055225987 :=
  certified 1123055225987 2 41 [2, 109, 5151629477]
    ⟨p2, p109, p5151629477⟩ (by decide +kernel)

theorem p1123245986879 : Nat.Prime 1123245986879 :=
  certified 1123245986879 7 41 [2, 39163, 14340653]
    ⟨p2, p39163, p14340653⟩ (by decide +kernel)

theorem p1123729323719 : Nat.Prime 1123729323719 :=
  certified 1123729323719 7 41 [2, 947, 593310097]
    ⟨p2, p947, p593310097⟩ (by decide +kernel)

theorem p1124085532433 : Nat.Prime 1124085532433 :=
  certified 1124085532433 3 41 [2, 2, 2, 2, 47, 11279, 132529]
    ⟨p2, p2, p2, p2, p47, p11279, p132529⟩ (by decide +kernel)

theorem p1124242451797 : Nat.Prime 1124242451797 :=
  certified 1124242451797 5 41 [2, 2, 3, 53, 1767676811]
    ⟨p2, p2, p3, p53, p1767676811⟩ (by decide +kernel)

theorem p1124581774357 : Nat.Prime 1124581774357 :=
  certified 1124581774357 5 41 [2, 2, 3, 3, 3, 10412794207]
    ⟨p2, p2, p3, p3, p3, p10412794207⟩ (by decide +kernel)

theorem p1124810845987 : Nat.Prime 1124810845987 :=
  certified 1124810845987 2 41 [2, 3, 187468474331]
    ⟨p2, p3, p187468474331⟩ (by decide +kernel)

theorem p1124916905621 : Nat.Prime 1124916905621 :=
  certified 1124916905621 2 41 [2, 2, 5, 24439, 2301479]
    ⟨p2, p2, p5, p24439, p2301479⟩ (by decide +kernel)

theorem p1125230871353 : Nat.Prime 1125230871353 :=
  certified 1125230871353 3 41 [2, 2, 2, 7, 17, 4457, 265193]
    ⟨p2, p2, p2, p7, p17, p4457, p265193⟩ (by decide +kernel)

theorem p1125612780361 : Nat.Prime 1125612780361 :=
  certified 1125612780361 21 41 [2, 2, 2, 3, 5, 96401, 97303]
    ⟨p2, p2, p2, p3, p5, p96401, p97303⟩ (by decide +kernel)

theorem p1125935332177 : Nat.Prime 1125935332177 :=
  certified 1125935332177 5 41 [2, 2, 2, 2, 3, 17, 101, 103, 132637]
    ⟨p2, p2, p2, p2, p3, p17, p101, p103, p132637⟩ (by decide +kernel)

theorem p1125994754453 : Nat.Prime 1125994754453 :=
  certified 1125994754453 2 41 [2, 2, 17, 16558746389]
    ⟨p2, p2, p17, p16558746389⟩ (by decide +kernel)

theorem p1126274910109 : Nat.Prime 1126274910109 :=
  certified 1126274910109 2 41 [2, 2, 3, 173, 542521633]
    ⟨p2, p2, p3, p173, p542521633⟩ (by decide +kernel)

theorem p1126381038667 : Nat.Prime 1126381038667 :=
  certified 1126381038667 2 41 [2, 3, 13, 73, 197818939]
    ⟨p2, p3, p13, p73, p197818939⟩ (by decide +kernel)

theorem p1126393774477 : Nat.Prime 1126393774477 :=
  certified 1126393774477 2 41 [2, 2, 3, 79, 1193, 995959]
    ⟨p2, p2, p3, p79, p1193, p995959⟩ (by decide +kernel)

theorem p1126746159109 : Nat.Prime 1126746159109 :=
  certified 1126746159109 2 41 [2, 2, 3, 93895513259]
    ⟨p2, p2, p3, p93895513259⟩ (by decide +kernel)

theorem p1127043394051 : Nat.Prime 1127043394051 :=
  certified 1127043394051 3 41 [2, 3, 5, 5, 7, 1073374661]
    ⟨p2, p3, p5, p5, p7, p1073374661⟩ (by decide +kernel)

theorem p1127485072517 : Nat.Prime 1127485072517 :=
  certified 1127485072517 2 41 [2, 2, 11, 29, 883608991]
    ⟨p2, p2, p11, p29, p883608991⟩ (by decide +kernel)

theorem p1127561525669 : Nat.Prime 1127561525669 :=
  certified 1127561525669 2 41 [2, 2, 281890381417]
    ⟨p2, p2, p281890381417⟩ (by decide +kernel)

theorem p1127625238513 : Nat.Prime 1127625238513 :=
  certified 1127625238513 5 41 [2, 2, 2, 2, 3, 3, 631, 12410033]
    ⟨p2, p2, p2, p2, p3, p3, p631, p12410033⟩ (by decide +kernel)

theorem p1127667714827 : Nat.Prime 1127667714827 :=
  certified 1127667714827 2 41 [2, 563833857413]
    ⟨p2, p563833857413⟩ (by decide +kernel)

theorem p1128585397781 : Nat.Prime 1128585397781 :=
  certified 1128585397781 10 41 [2, 2, 5, 17, 3319368817]
    ⟨p2, p2, p5, p17, p3319368817⟩ (by decide +kernel)

theorem p1128950875421 : Nat.Prime 1128950875421 :=
  certified 1128950875421 2 41 [2, 2, 5, 503, 112221757]
    ⟨p2, p2, p5, p503, p112221757⟩ (by decide +kernel)

theorem p1129006127113 : Nat.Prime 1129006127113 :=
  certified 1129006127113 11 41 [2, 2, 2, 3, 47041921963]
    ⟨p2, p2, p2, p3, p47041921963⟩ (by decide +kernel)

theorem p1129210145269 : Nat.Prime 1129210145269 :=
  certified 1129210145269 10 41 [2, 2, 3, 101, 761, 1224299]
    ⟨p2, p2, p3, p101, p761, p1224299⟩ (by decide +kernel)

theorem p1129269654001 : Nat.Prime 1129269654001 :=
  certified 1129269654001 7 41 [2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 107, 195443]
    ⟨p2, p2, p2, p2, p3, p3, p3, p5, p5, p5, p107, p195443⟩ (by decide +kernel)

theorem p1129324913357 : Nat.Prime 1129324913357 :=
  certified 1129324913357 2 41 [2, 2, 1049, 269143211]
    ⟨p2, p2, p1049, p269143211⟩ (by decide +kernel)

theorem p1129920102433 : Nat.Prime 1129920102433 :=
  certified 1129920102433 5 41 [2, 2, 2, 2, 2, 3, 3, 11, 89, 4007491]
    ⟨p2, p2, p2, p2, p2, p3, p3, p11, p89, p4007491⟩ (by decide +kernel)

theorem p1130060419847 : Nat.Prime 1130060419847 :=
  certified 1130060419847 5 41 [2, 565030209923]
    ⟨p2, p565030209923⟩ (by decide +kernel)

theorem p1130481424027 : Nat.Prime 1130481424027 :=
  certified 1130481424027 2 41 [2, 3, 3, 23, 2730631459]
    ⟨p2, p3, p3, p23, p2730631459⟩ (by decide +kernel)

theorem p1130876984309 : Nat.Prime 1130876984309 :=
  certified 1130876984309 2 41 [2, 2, 2957, 95610161]
    ⟨p2, p2, p2957, p95610161⟩ (by decide +kernel)

theorem p1131736396559 : Nat.Prime 1131736396559 :=
  certified 1131736396559 13 41 [2, 565868198279]
    ⟨p2, p565868198279⟩ (by decide +kernel)

theorem p1131927894239 : Nat.Prime 1131927894239 :=
  certified 1131927894239 7 41 [2, 565963947119]
    ⟨p2, p565963947119⟩ (by decide +kernel)

theorem p1132013009069 : Nat.Prime 1132013009069 :=
  certified 1132013009069 2 41 [2, 2, 23, 12304489229]
    ⟨p2, p2, p23, p12304489229⟩ (by decide +kernel)

theorem p1132017264359 : Nat.Prime 1132017264359 :=
  certified 1132017264359 7 41 [2, 246317, 2297887]
    ⟨p2, p246317, p2297887⟩ (by decide +kernel)

theorem p1132221555029 : Nat.Prime 1132221555029 :=
  certified 1132221555029 2 41 [2, 2, 937, 302086861]
    ⟨p2, p2, p937, p302086861⟩ (by decide +kernel)

theorem p1132523768381 : Nat.Prime 1132523768381 :=
  certified 1132523768381 3 41 [2, 2, 5, 56626188419]
    ⟨p2, p2, p5, p56626188419⟩ (by decide +kernel)

theorem p1133013353741 : Nat.Prime 1133013353741 :=
  certified 1133013353741 2 41 [2, 2, 5, 56650667687]
    ⟨p2, p2, p5, p56650667687⟩ (by decide +kernel)

theorem p1133200701317 : Nat.Prime 1133200701317 :=
  certified 1133200701317 2 41 [2, 2, 283300175329]
    ⟨p2, p2, p283300175329⟩ (by decide +kernel)

theorem p1133546670953 : Nat.Prime 1133546670953 :=
  certified 1133546670953 3 41 [2, 2, 2, 141693333869]
    ⟨p2, p2, p2, p141693333869⟩ (by decide +kernel)

theorem p1133801169577 : Nat.Prime 1133801169577 :=
  certified 1133801169577 5 41 [2, 2, 2, 3, 89, 997, 532403]
    ⟨p2, p2, p2, p3, p89, p997, p532403⟩ (by decide +kernel)

theorem p1133941727687 : Nat.Prime 1133941727687 :=
  certified 1133941727687 5 41 [2, 47, 12063209869]
    ⟨p2, p47, p12063209869⟩ (by decide +kernel)

theorem p1133954506103 : Nat.Prime 1133954506103 :=
  certified 1133954506103 5 41 [2, 11, 5639, 9140519]
    ⟨p2, p11, p5639, p9140519⟩ (by decide +kernel)

theorem p1134099333259 : Nat.Prime 1134099333259 :=
  certified 1134099333259 2 41 [2, 3, 189016555543]
    ⟨p2, p3, p189016555543⟩ (by decide +kernel)

theorem p1134457181497 : Nat.Prime 1134457181497 :=
  certified 1134457181497 5 41 [2, 2, 2, 3, 3, 3, 3, 3, 583568509]
    ⟨p2, p2, p2, p3, p3, p3, p3, p3, p583568509⟩ (by decide +kernel)

theorem p1134508307627 : Nat.Prime 1134508307627 :=
  certified 1134508307627 2 41 [2, 567254153813]
    ⟨p2, p567254153813⟩ (by decide +kernel)

theorem p1134955707629 : Nat.Prime 1134955707629 :=
  certified 1134955707629 2 41 [2, 2, 283738926907]
    ⟨p2, p2, p283738926907⟩ (by decide +kernel)

theorem p1134964230383 : Nat.Prime 1134964230383 :=
  certified 1134964230383 5 41 [2, 567482115191]
    ⟨p2, p567482115191⟩ (by decide +kernel)

theorem p1135313690111 : Nat.Prime 1135313690111 :=
  certified 1135313690111 17 41 [2, 5, 271, 3407, 122963]
    ⟨p2, p5, p271, p3407, p122963⟩ (by decide +kernel)

theorem p1135680256427 : Nat.Prime 1135680256427 :=
  certified 1135680256427 2 41 [2, 567840128213]
    ⟨p2, p567840128213⟩ (by decide +kernel)

theorem p1135735672679 : Nat.Prime 1135735672679 :=
  certified 1135735672679 11 41 [2, 62423, 9097093]
    ⟨p2, p62423, p9097093⟩ (by decide +kernel)

theorem p1135948824259 : Nat.Prime 1135948824259 :=
  certified 1135948824259 2 41 [2, 3, 17, 17257, 645347]
    ⟨p2, p3, p17, p17257, p645347⟩ (by decide +kernel)

theorem p1136848545359 : Nat.Prime 1136848545359 :=
  certified 1136848545359 7 41 [2, 83, 937, 7308949]
    ⟨p2, p83, p937, p7308949⟩ (by decide +kernel)

theorem p1136925315277 : Nat.Prime 1136925315277 :=
  certified 1136925315277 5 41 [2, 2, 3, 701, 135155173]
    ⟨p2, p2, p3, p701, p135155173⟩ (by decide +kernel)

theorem p1136989292189 : Nat.Prime 1136989292189 :=
  certified 1136989292189 2 41 [2, 2, 284247323047]
    ⟨p2, p2, p284247323047⟩ (by decide +kernel)

theorem p1137036209717 : Nat.Prime 1137036209717 :=
  certified 1137036209717 2 41 [2, 2, 11, 25841732039]
    ⟨p2, p2, p11, p25841732039⟩ (by decide +kernel)

theorem p1137053270851 : Nat.Prime 1137053270851 :=
  certified 1137053270851 3 41 [2, 3, 5, 5, 7, 1082907877]
    ⟨p2, p3, p5, p5, p7, p1082907877⟩ (by decide +kernel)

theorem p1137206827181 : Nat.Prime 1137206827181 :=
  certified 1137206827181 2 41 [2, 2, 5, 47, 1013, 1194269]
    ⟨p2, p2, p5, p47, p1013, p1194269⟩ (by decide +kernel)

theorem p1137445713113 : Nat.Prime 1137445713113 :=
  certified 1137445713113 3 41 [2, 2, 2, 19, 14033, 533257]
    ⟨p2, p2, p2, p19, p14033, p533257⟩ (by decide +kernel)

theorem p1137586496909 : Nat.Prime 1137586496909 :=
  certified 1137586496909 2 41 [2, 2, 1319, 215615333]
    ⟨p2, p2, p1319, p215615333⟩ (by decide +kernel)

theorem p1137676091137 : Nat.Prime 1137676091137 :=
  certified 1137676091137 7 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 17, 641, 10457]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p13, p17, p641, p10457⟩ (by decide +kernel)

theorem p1137833955263 : Nat.Prime 1137833955263 :=
  certified 1137833955263 5 41 [2, 568916977631]
    ⟨p2, p568916977631⟩ (by decide +kernel)

theorem p1138303349399 : Nat.Prime 1138303349399 :=
  certified 1138303349399 13 41 [2, 569151674699]
    ⟨p2, p569151674699⟩ (by decide +kernel)

theorem p1139306468687 : Nat.Prime 1139306468687 :=
  certified 1139306468687 5 41 [2, 4621, 123274883]
    ⟨p2, p4621, p123274883⟩ (by decide +kernel)

theorem p1139853034301 : Nat.Prime 1139853034301 :=
  certified 1139853034301 2 41 [2, 2, 5, 5, 43, 265082101]
    ⟨p2, p2, p5, p5, p43, p265082101⟩ (by decide +kernel)

theorem p1140263044559 : Nat.Prime 1140263044559 :=
  certified 1140263044559 7 41 [2, 11, 51830138389]
    ⟨p2, p11, p51830138389⟩ (by decide +kernel)

theorem p1140365558617 : Nat.Prime 1140365558617 :=
  certified 1140365558617 5 41 [2, 2, 2, 3, 177979, 266971]
    ⟨p2, p2, p2, p3, p177979, p266971⟩ (by decide +kernel)

theorem p1140664584181 : Nat.Prime 1140664584181 :=
  certified 1140664584181 2 41 [2, 2, 3, 5, 11, 67, 25795219]
    ⟨p2, p2, p3, p5, p11, p67, p25795219⟩ (by decide +kernel)

theorem p1141032012469 : Nat.Prime 1141032012469 :=
  certified 1141032012469 2 41 [2, 2, 3, 95086001039]
    ⟨p2, p2, p3, p95086001039⟩ (by decide +kernel)

theorem p1141033221869 : Nat.Prime 1141033221869 :=
  certified 1141033221869 2 41 [2, 2, 211, 7247, 186551]
    ⟨p2, p2, p211, p7247, p186551⟩ (by decide +kernel)

theorem p1141121742049 : Nat.Prime 1141121742049 :=
  certified 1141121742049 23 41 [2, 2, 2, 2, 2, 3, 3, 3, 113, 11687989]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p113, p11687989⟩ (by decide +kernel)

theorem p1141288392719 : Nat.Prime 1141288392719 :=
  certified 1141288392719 13 41 [2, 23, 24810617233]
    ⟨p2, p23, p24810617233⟩ (by decide +kernel)

theorem p1141561896677 : Nat.Prime 1141561896677 :=
  certified 1141561896677 2 41 [2, 2, 285390474169]
    ⟨p2, p2, p285390474169⟩ (by decide +kernel)

theorem p1141651647359 : Nat.Prime 1141651647359 :=
  certified 1141651647359 11 41 [2, 23, 24818514073]
    ⟨p2, p23, p24818514073⟩ (by decide +kernel)

theorem p1141728579119 : Nat.Prime 1141728579119 :=
  certified 1141728579119 13 41 [2, 17, 151, 222385777]
    ⟨p2, p17, p151, p222385777⟩ (by decide +kernel)

theorem p1141856804927 : Nat.Prime 1141856804927 :=
  certified 1141856804927 5 41 [2, 570928402463]
    ⟨p2, p570928402463⟩ (by decide +kernel)

theorem p1142229971093 : Nat.Prime 1142229971093 :=
  certified 1142229971093 5 41 [2, 2, 7, 138661, 294199]
    ⟨p2, p2, p7, p138661, p294199⟩ (by decide +kernel)

theorem p1142339852713 : Nat.Prime 1142339852713 :=
  certified 1142339852713 5 41 [2, 2, 2, 3, 5573, 8540731]
    ⟨p2, p2, p2, p3, p5573, p8540731⟩ (by decide +kernel)

theorem p1142356953719 : Nat.Prime 1142356953719 :=
  certified 1142356953719 7 41 [2, 571178476859]
    ⟨p2, p571178476859⟩ (by decide +kernel)

theorem p1142549347747 : Nat.Prime 1142549347747 :=
  certified 1142549347747 2 41 [2, 3, 190424891291]
    ⟨p2, p3, p190424891291⟩ (by decide +kernel)

theorem p1142634861311 : Nat.Prime 1142634861311 :=
  certified 1142634861311 11 41 [2, 5, 114263486131]
    ⟨p2, p5, p114263486131⟩ (by decide +kernel)

theorem p1142827278937 : Nat.Prime 1142827278937 :=
  certified 1142827278937 20 41 [2, 2, 2, 3, 7, 25453, 267259]
    ⟨p2, p2, p2, p3, p7, p25453, p267259⟩ (by decide +kernel)

theorem p1142844383477 : Nat.Prime 1142844383477 :=
  certified 1142844383477 2 41 [2, 2, 285711095869]
    ⟨p2, p2, p285711095869⟩ (by decide +kernel)

theorem p1144063412879 : Nat.Prime 1144063412879 :=
  certified 1144063412879 7 41 [2, 97, 5897234087]
    ⟨p2, p97, p5897234087⟩ (by decide +kernel)

theorem p1144127590301 : Nat.Prime 1144127590301 :=
  certified 1144127590301 3 41 [2, 2, 5, 5, 3301, 3466003]
    ⟨p2, p2, p5, p5, p3301, p3466003⟩ (by decide +kernel)

theorem p1144315853543 : Nat.Prime 1144315853543 :=
  certified 1144315853543 5 41 [2, 43, 13305998297]
    ⟨p2, p43, p13305998297⟩ (by decide +kernel)

theorem p1144487017187 : Nat.Prime 1144487017187 :=
  certified 1144487017187 2 41 [2, 2687, 212967439]
    ⟨p2, p2687, p212967439⟩ (by decide +kernel)

theorem p1144512692759 : Nat.Prime 1144512692759 :=
  certified 1144512692759 7 41 [2, 572256346379]
    ⟨p2, p572256346379⟩ (by decide +kernel)

theorem p1144743785327 : Nat.Prime 1144743785327 :=
  certified 1144743785327 5 41 [2, 71, 1129, 7140457]
    ⟨p2, p71, p1129, p7140457⟩ (by decide +kernel)

theorem p1144970621087 : Nat.Prime 1144970621087 :=
  certified 1144970621087 5 41 [2, 572485310543]
    ⟨p2, p572485310543⟩ (by decide +kernel)

theorem p1145514262273 : Nat.Prime 1145514262273 :=
  certified 1145514262273 5 41 [2, 2, 2, 2, 2, 2, 2, 2, 3, 227, 6570727]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p227, p6570727⟩ (by decide +kernel)

theorem p1145522824493 : Nat.Prime 1145522824493 :=
  certified 1145522824493 2 41 [2, 2, 31957, 8961439]
    ⟨p2, p2, p31957, p8961439⟩ (by decide +kernel)

theorem p1145578480477 : Nat.Prime 1145578480477 :=
  certified 1145578480477 2 41 [2, 2, 3, 95464873373]
    ⟨p2, p2, p3, p95464873373⟩ (by decide +kernel)

theorem p1145950981079 : Nat.Prime 1145950981079 :=
  certified 1145950981079 7 41 [2, 572975490539]
    ⟨p2, p572975490539⟩ (by decide +kernel)

theorem p1145963826983 : Nat.Prime 1145963826983 :=
  certified 1145963826983 5 41 [2, 13, 44075531807]
    ⟨p2, p13, p44075531807⟩ (by decide +kernel)

theorem p1146357803707 : Nat.Prime 1146357803707 :=
  certified 1146357803707 2 41 [2, 3, 15107, 12647093]
    ⟨p2, p3, p15107, p12647093⟩ (by decide +kernel)

theorem p1146927476797 : Nat.Prime 1146927476797 :=
  certified 1146927476797 2 41 [2, 2, 3, 257, 8447, 44027]
    ⟨p2, p2, p3, p257, p8447, p44027⟩ (by decide +kernel)

theorem p1147013154073 : Nat.Prime 1147013154073 :=
  certified 1147013154073 5 41 [2, 2, 2, 3, 3, 53, 89, 3377303]
    ⟨p2, p2, p2, p3, p3, p53, p89, p3377303⟩ (by decide +kernel)

theorem p1147154528621 : Nat.Prime 1147154528621 :=
  certified 1147154528621 2 41 [2, 2, 5, 57357726431]
    ⟨p2, p2, p5, p57357726431⟩ (by decide +kernel)

theorem p1147321619159 : Nat.Prime 1147321619159 :=
  certified 1147321619159 7 41 [2, 11, 13, 5867, 683759]
    ⟨p2, p11, p13, p5867, p683759⟩ (by decide +kernel)

theorem p1147518715559 : Nat.Prime 1147518715559 :=
  certified 1147518715559 13 41 [2, 573759357779]
    ⟨p2, p573759357779⟩ (by decide +kernel)

theorem p1147629165029 : Nat.Prime 1147629165029 :=
  certified 1147629165029 2 41 [2, 2, 853, 16547, 20327]
    ⟨p2, p2, p853, p16547, p20327⟩ (by decide +kernel)

theorem p1147900102631 : Nat.Prime 1147900102631 :=
  certified 1147900102631 14 41 [2, 5, 114790010263]
    ⟨p2, p5, p114790010263⟩ (by decide +kernel)

theorem p1148418719447 : Nat.Prime 1148418719447 :=
  certified 1148418719447 5 41 [2, 574209359723]
    ⟨p2, p574209359723⟩ (by decide +kernel)

theorem p1148633058037 : Nat.Prime 1148633058037 :=
  certified 1148633058037 2 41 [2, 2, 3, 29, 3300669707]
    ⟨p2, p2, p3, p29, p3300669707⟩ (by decide +kernel)

theorem p1148727373349 : Nat.Prime 1148727373349 :=
  certified 1148727373349 2 41 [2, 2, 1201, 239118937]
    ⟨p2, p2, p1201, p239118937⟩ (by decide +kernel)

theorem p1148791678453 : Nat.Prime 1148791678453 :=
  certified 1148791678453 2 41 [2, 2, 3, 3, 11, 89, 32595383]
    ⟨p2, p2, p3, p3, p11, p89, p32595383⟩ (by decide +kernel)

theorem p1148843129227 : Nat.Prime 1148843129227 :=
  certified 1148843129227 3 41 [2, 3, 13, 19, 479, 1618367]
    ⟨p2, p3, p13, p19, p479, p1618367⟩ (by decide +kernel)

theorem p1149048931967 : Nat.Prime 1149048931967 :=
  certified 1149048931967 5 41 [2, 13, 97, 455610203]
    ⟨p2, p13, p97, p455610203⟩ (by decide +kernel)

theorem p1149138976429 : Nat.Prime 1149138976429 :=
  certified 1149138976429 6 41 [2, 2, 3, 3, 101, 316044823]
    ⟨p2, p2, p3, p3, p101, p316044823⟩ (by decide +kernel)

theorem p1149404842589 : Nat.Prime 1149404842589 :=
  certified 1149404842589 2 41 [2, 2, 17, 1949, 8672659]
    ⟨p2, p2, p17, p1949, p8672659⟩ (by decide +kernel)

theorem p1149640717349 : Nat.Prime 1149640717349 :=
  certified 1149640717349 2 41 [2, 2, 43, 6683957659]
    ⟨p2, p2, p43, p6683957659⟩ (by decide +kernel)

theorem p1149983851117 : Nat.Prime 1149983851117 :=
  certified 1149983851117 2 41 [2, 2, 3, 6899, 13890707]
    ⟨p2, p2, p3, p6899, p13890707⟩ (by decide +kernel)

theorem p1150112539427 : Nat.Prime 1150112539427 :=
  certified 1150112539427 2 41 [2, 362339, 1587067]
    ⟨p2, p362339, p1587067⟩ (by decide +kernel)

theorem p1150164016627 : Nat.Prime 1150164016627 :=
  certified 1150164016627 3 41 [2, 3, 10079, 19019149]
    ⟨p2, p3, p10079, p19019149⟩ (by decide +kernel)

theorem p1150194045817 : Nat.Prime 1150194045817 :=
  certified 1150194045817 7 41 [2, 2, 2, 3, 3, 31, 31, 31, 536233]
    ⟨p2, p2, p2, p3, p3, p31, p31, p31, p536233⟩ (by decide +kernel)

theorem p1150278932039 : Nat.Prime 1150278932039 :=
  certified 1150278932039 31 41 [2, 575139466019]
    ⟨p2, p575139466019⟩ (by decide +kernel)

theorem p1150820454107 : Nat.Prime 1150820454107 :=
  certified 1150820454107 2 41 [2, 859, 23993, 27919]
    ⟨p2, p859, p23993, p27919⟩ (by decide +kernel)

theorem p1150884820669 : Nat.Prime 1150884820669 :=
  certified 1150884820669 2 41 [2, 2, 3, 11, 24473, 356263]
    ⟨p2, p2, p3, p11, p24473, p356263⟩ (by decide +kernel)

theorem p1150949188657 : Nat.Prime 1150949188657 :=
  certified 1150949188657 5 41 [2, 2, 2, 2, 3, 3, 3, 23, 2617, 44263]
    ⟨p2, p2, p2, p2, p3, p3, p3, p23, p2617, p44263⟩ (by decide +kernel)

theorem p1151262474883 : Nat.Prime 1151262474883 :=
  certified 1151262474883 2 41 [2, 3, 13, 73, 202188703]
    ⟨p2, p3, p13, p73, p202188703⟩ (by decide +kernel)

theorem p1151309686069 : Nat.Prime 1151309686069 :=
  certified 1151309686069 2 41 [2, 2, 3, 3, 3, 3, 3553424957]
    ⟨p2, p2, p3, p3, p3, p3, p3553424957⟩ (by decide +kernel)

theorem p1151322561997 : Nat.Prime 1151322561997 :=
  certified 1151322561997 2 41 [2, 2, 3, 17, 5643738049]
    ⟨p2, p2, p3, p17, p5643738049⟩ (by decide +kernel)

theorem p1151927811779 : Nat.Prime 1151927811779 :=
  certified 1151927811779 2 41 [2, 29, 44687, 444443]
    ⟨p2, p29, p44687, p444443⟩ (by decide +kernel)

theorem p1152417279023 : Nat.Prime 1152417279023 :=
  certified 1152417279023 5 41 [2, 71, 157, 51691813]
    ⟨p2, p71, p157, p51691813⟩ (by decide +kernel)

theorem p1152481690307 : Nat.Prime 1152481690307 :=
  certified 1152481690307 2 41 [2, 12491, 46132483]
    ⟨p2, p12491, p46132483⟩ (by decide +kernel)

theorem p1153439483473 : Nat.Prime 1153439483473 :=
  certified 1153439483473 5 41 [2, 2, 2, 2, 3, 3, 8009996413]
    ⟨p2, p2, p2, p2, p3, p3, p8009996413⟩ (by decide +kernel)

theorem p1153645698229 : Nat.Prime 1153645698229 :=
  certified 1153645698229 2 41 [2, 2, 3, 15227, 6313597]
    ⟨p2, p2, p3, p15227, p6313597⟩ (by decide +kernel)

theorem p1153705847447 : Nat.Prime 1153705847447 :=
  certified 1153705847447 5 41 [2, 23, 131, 191454671]
    ⟨p2, p23, p131, p191454671⟩ (by decide +kernel)

theorem p1153718736767 : Nat.Prime 1153718736767 :=
  certified 1153718736767 5 41 [2, 45757, 12607019]
    ⟨p2, p45757, p12607019⟩ (by decide +kernel)

theorem p1153876459289 : Nat.Prime 1153876459289 :=
  certified 1153876459289 3 41 [2, 2, 2, 7, 457, 45087389]
    ⟨p2, p2, p2, p7, p457, p45087389⟩ (by decide +kernel)

theorem p1154251558081 : Nat.Prime 1154251558081 :=
  certified 1154251558081 14 41 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5531, 72461]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p5, p5531, p72461⟩ (by decide +kernel)

theorem p1154290235401 : Nat.Prime 1154290235401 :=
  certified 1154290235401 22 41 [2, 2, 2, 3, 3, 3, 5, 5, 213757451]
    ⟨p2, p2, p2, p3, p3, p3, p5, p5, p213757451⟩ (by decide +kernel)

theorem p1154621167993 : Nat.Prime 1154621167993 :=
  certified 1154621167993 5 41 [2, 2, 2, 3, 3, 3517, 4559683]
    ⟨p2, p2, p2, p3, p3, p3517, p4559683⟩ (by decide +kernel)

theorem p1154960745479 : Nat.Prime 1154960745479 :=
  certified 1154960745479 7 41 [2, 23, 109, 230347177]
    ⟨p2, p23, p109, p230347177⟩ (by decide +kernel)

theorem p1155111207119 : Nat.Prime 1155111207119 :=
  certified 1155111207119 7 41 [2, 11, 37, 47, 4993, 6047]
    ⟨p2, p11, p37, p47, p4993, p6047⟩ (by decide +kernel)

theorem p1155296073389 : Nat.Prime 1155296073389 :=
  certified 1155296073389 2 41 [2, 2, 3533, 81750359]
    ⟨p2, p2, p3533, p81750359⟩ (by decide +kernel)

theorem p1155450856559 : Nat.Prime 1155450856559 :=
  certified 1155450856559 17 41 [2, 577725428279]
    ⟨p2, p577725428279⟩ (by decide +kernel)

theorem p1155773354699 : Nat.Prime 1155773354699 :=
  certified 1155773354699 2 41 [2, 577886677349]
    ⟨p2, p577886677349⟩ (by decide +kernel)

theorem p1155966875237 : Nat.Prime 1155966875237 :=
  certified 1155966875237 2 41 [2, 2, 288991718809]
    ⟨p2, p2, p288991718809⟩ (by decide +kernel)

theorem p1156027084967 : Nat.Prime 1156027084967 :=
  certified 1156027084967 10 41 [2, 13, 44462580191]
    ⟨p2, p13, p44462580191⟩ (by decide +kernel)

theorem p1156057190389 : Nat.Prime 1156057190389 :=
  certified 1156057190389 2 41 [2, 2, 3, 3, 23789, 1349897]
    ⟨p2, p2, p3, p3, p23789, p1349897⟩ (by decide +kernel)

theorem p1156392677423 : Nat.Prime 1156392677423 :=
  certified 1156392677423 5 41 [2, 659, 877384429]
    ⟨p2, p659, p877384429⟩ (by decide +kernel)

theorem p1156779838343 : Nat.Prime 1156779838343 :=
  certified 1156779838343 5 41 [2, 47, 59, 208579127]
    ⟨p2, p47, p59, p208579127⟩ (by decide +kernel)

theorem p1157257425901 : Nat.Prime 1157257425901 :=
  certified 1157257425901 7 41 [2, 2, 3, 5, 5, 3857524753]
    ⟨p2, p2, p3, p5, p5, p3857524753⟩ (by decide +kernel)

theorem p1157283244253 : Nat.Prime 1157283244253 :=
  certified 1157283244253 2 41 [2, 2, 17, 163, 104410253]
    ⟨p2, p2, p17, p163, p104410253⟩ (by decide +kernel)

theorem p1157317669367 : Nat.Prime 1157317669367 :=
  certified 1157317669367 5 41 [2, 578658834683]
    ⟨p2, p578658834683⟩ (by decide +kernel)

theorem p1157885754581 : Nat.Prime 1157885754581 :=
  certified 1157885754581 3 41 [2, 2, 5, 17, 151, 1601, 14087]
    ⟨p2, p2, p5, p17, p151, p1601, p14087⟩ (by decide +kernel)

theorem p1158019188317 : Nat.Prime 1158019188317 :=
  certified 1158019188317 2 41 [2, 2, 289504797079]
    ⟨p2, p2, p289504797079⟩ (by decide +kernel)

theorem p1158342045073 : Nat.Prime 1158342045073 :=
  certified 1158342045073 5 41 [2, 2, 2, 2, 3, 353, 68362963]
    ⟨p2, p2, p2, p2, p3, p353, p68362963⟩ (by decide +kernel)

theorem p1158535780601 : Nat.Prime 1158535780601 :=
  certified 1158535780601 3 41 [2, 2, 2, 5, 5, 11, 19, 103, 269089]
    ⟨p2, p2, p2, p5, p5, p11, p19, p103, p269089⟩ (by decide +kernel)

theorem p1158738143137 : Nat.Prime 1158738143137 :=
  certified 1158738143137 5 41 [2, 2, 2, 2, 2, 3, 7, 1724312713]
    ⟨p2, p2, p2, p2, p2, p3, p7, p1724312713⟩ (by decide +kernel)

theorem p1158802731467 : Nat.Prime 1158802731467 :=
  certified 1158802731467 2 41 [2, 579401365733]
    ⟨p2, p579401365733⟩ (by decide +kernel)

theorem p1159039568347 : Nat.Prime 1159039568347 :=
  certified 1159039568347 2 41 [2, 3, 11, 17, 1033012093]
    ⟨p2, p3, p11, p17, p1033012093⟩ (by decide +kernel)

theorem p1159151536243 : Nat.Prime 1159151536243 :=
  certified 1159151536243 2 41 [2, 3, 3, 7, 9199615367]
    ⟨p2, p3, p3, p7, p9199615367⟩ (by decide +kernel)

theorem p1159349645689 : Nat.Prime 1159349645689 :=
  certified 1159349645689 19 41 [2, 2, 2, 3, 13, 3715864249]
    ⟨p2, p2, p2, p3, p13, p3715864249⟩ (by decide +kernel)

theorem p1159543465979 : Nat.Prime 1159543465979 :=
  certified 1159543465979 6 41 [2, 37, 47, 333393751]
    ⟨p2, p37, p47, p333393751⟩ (by decide +kernel)

theorem p1160598990659 : Nat.Prime 1160598990659 :=
  certified 1160598990659 2 41 [2, 31, 109, 171737051]
    ⟨p2, p31, p109, p171737051⟩ (by decide +kernel)

theorem p1160832368669 : Nat.Prime 1160832368669 :=
  certified 1160832368669 3 41 [2, 2, 7, 599, 69212519]
    ⟨p2, p2, p7, p599, p69212519⟩ (by decide +kernel)

theorem p1161004094981 : Nat.Prime 1161004094981 :=
  certified 1161004094981 2 41 [2, 2, 5, 58050204749]
    ⟨p2, p2, p5, p58050204749⟩ (by decide +kernel)

theorem p1161077366077 : Nat.Prime 1161077366077 :=
  certified 1161077366077 6 41 [2, 2, 3, 23, 23, 182904437]
    ⟨p2, p2, p3, p23, p23, p182904437⟩ (by decide +kernel)

theorem p1161379094833 : Nat.Prime 1161379094833 :=
  certified 1161379094833 15 41 [2, 2, 2, 2, 3, 3, 11, 733193873]
    ⟨p2, p2, p2, p2, p3, p3, p11, p733193873⟩ (by decide +kernel)

theorem p1161417891301 : Nat.Prime 1161417891301 :=
  certified 1161417891301 11 41 [2, 2, 3, 5, 5, 3871392971]
    ⟨p2, p2, p3, p5, p5, p3871392971⟩ (by decide +kernel)

theorem p1161568773119 : Nat.Prime 1161568773119 :=
  certified 1161568773119 17 41 [2, 13, 1009, 44277227]
    ⟨p2, p13, p1009, p44277227⟩ (by decide +kernel)

theorem p1161819936869 : Nat.Prime 1161819936869 :=
  certified 1161819936869 2 41 [2, 2, 139, 2089604203]
    ⟨p2, p2, p139, p2089604203⟩ (by decide +kernel)

theorem p1162034412433 : Nat.Prime 1162034412433 :=
  certified 1162034412433 5 41 [2, 2, 2, 2, 3, 33457, 723587]
    ⟨p2, p2, p2, p2, p3, p33457, p723587⟩ (by decide +kernel)

theorem p1162103404061 : Nat.Prime 1162103404061 :=
  certified 1162103404061 3 41 [2, 2, 5, 479, 121305157]
    ⟨p2, p2, p5, p479, p121305157⟩ (by decide +kernel)

theorem p1162150836941 : Nat.Prime 1162150836941 :=
  certified 1162150836941 3 41 [2, 2, 5, 58107541847]
    ⟨p2, p2, p5, p58107541847⟩ (by decide +kernel)

theorem p1162357828109 : Nat.Prime 1162357828109 :=
  certified 1162357828109 2 41 [2, 2, 290589457027]
    ⟨p2, p2, p290589457027⟩ (by decide +kernel)

theorem p1162435454381 : Nat.Prime 1162435454381 :=
  certified 1162435454381 2 41 [2, 2, 5, 17, 43, 311, 255659]
    ⟨p2, p2, p5, p17, p43, p311, p255659⟩ (by decide +kernel)

theorem p1162513083547 : Nat.Prime 1162513083547 :=
  certified 1162513083547 2 41 [2, 3, 3, 19, 3399161063]
    ⟨p2, p3, p3, p19, p3399161063⟩ (by decide +kernel)

theorem p1162875386681 : Nat.Prime 1162875386681 :=
  certified 1162875386681 3 41 [2, 2, 2, 5, 7, 19, 2027, 107837]
    ⟨p2, p2, p2, p5, p7, p19, p2027, p107837⟩ (by decide +kernel)

theorem p1162888327033 : Nat.Prime 1162888327033 :=
  certified 1162888327033 5 41 [2, 2, 2, 3, 109, 444529177]
    ⟨p2, p2, p2, p3, p109, p444529177⟩ (by decide +kernel)

theorem p1162970284919 : Nat.Prime 1162970284919 :=
  certified 1162970284919 7 41 [2, 13, 61, 997, 735479]
    ⟨p2, p13, p61, p997, p735479⟩ (by decide +kernel)

theorem p1163289516041 : Nat.Prime 1163289516041 :=
  certified 1163289516041 3 41 [2, 2, 2, 5, 199, 271, 539269]
    ⟨p2, p2, p2, p5, p199, p271, p539269⟩ (by decide +kernel)

theorem p1163846119487 : Nat.Prime 1163846119487 :=
  certified 1163846119487 5 41 [2, 71, 3947, 2076539]
    ⟨p2, p71, p3947, p2076539⟩ (by decide +kernel)

theorem p1163897903261 : Nat.Prime 1163897903261 :=
  certified 1163897903261 2 41 [2, 2, 5, 4877, 11932519]
    ⟨p2, p2, p5, p4877, p11932519⟩ (by decide +kernel)

theorem p1163966950109 : Nat.Prime 1163966950109 :=
  certified 1163966950109 2 41 [2, 2, 17, 17117161031]
    ⟨p2, p2, p17, p17117161031⟩ (by decide +kernel)

theorem p1164117996577 : Nat.Prime 1164117996577 :=
  certified 1164117996577 10 41 [2, 2, 2, 2, 2, 3, 3, 22973, 175949]
    ⟨p2, p2, p2, p2, p2, p3, p3, p22973, p175949⟩ (by decide +kernel)

theorem p1164225893861 : Nat.Prime 1164225893861 :=
  certified 1164225893861 2 41 [2, 2, 5, 1381, 42151553]
    ⟨p2, p2, p5, p1381, p42151553⟩ (by decide +kernel)

theorem p1164441702587 : Nat.Prime 1164441702587 :=
  certified 1164441702587 2 41 [2, 53, 10985299081]
    ⟨p2, p53, p10985299081⟩ (by decide +kernel)

theorem p1164458968139 : Nat.Prime 1164458968139 :=
  certified 1164458968139 2 41 [2, 29, 20076878761]
    ⟨p2, p29, p20076878761⟩ (by decide +kernel)

theorem p1164558247439 : Nat.Prime 1164558247439 :=
  certified 1164558247439 11 41 [2, 9013, 64604363]
    ⟨p2, p9013, p64604363⟩ (by decide +kernel)

theorem p1164614363851 : Nat.Prime 1164614363851 :=
  certified 1164614363851 2 41 [2, 3, 5, 5, 7, 89, 12462433]
    ⟨p2, p3, p5, p5, p7, p89, p12462433⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
