import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD01S009
import SquareAdjacentStripPrimesD01S010
import SquareAdjacentStripPrimesD01S011
import SquareAdjacentStripPrimesD01S012
import SquareAdjacentStripPrimesD01S014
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
import SquareAdjacentStripPrimesD02S025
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
import SquareAdjacentStripPrimesD02S037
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
import SquareAdjacentStripPrimesD02S078
import SquareAdjacentStripPrimesD02S079
import SquareAdjacentStripPrimesD02S080
import SquareAdjacentStripPrimesD02S081
import SquareAdjacentStripPrimesD02S083
import SquareAdjacentStripPrimesD02S084
import SquareAdjacentStripPrimesD02S085
import SquareAdjacentStripPrimesD02S086
import SquareAdjacentStripPrimesD02S087
import SquareAdjacentStripPrimesD02S088
import SquareAdjacentStripPrimesD02S089
import SquareAdjacentStripPrimesD02S091
import SquareAdjacentStripPrimesD02S092
import SquareAdjacentStripPrimesD02S093
import SquareAdjacentStripPrimesD02S095

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p19456623161 : Nat.Prime 19456623161 :=
  certified 19456623161 6 35 [2, 2, 2, 5, 13, 29, 37, 34871]
    ⟨p2, p2, p2, p5, p13, p29, p37, p34871⟩ (by decide +kernel)

theorem p19460528999 : Nat.Prime 19460528999 :=
  certified 19460528999 7 35 [2, 157, 827, 74941]
    ⟨p2, p157, p827, p74941⟩ (by decide +kernel)

theorem p19473364769 : Nat.Prime 19473364769 :=
  certified 19473364769 3 35 [2, 2, 2, 2, 2, 11, 13, 61, 69763]
    ⟨p2, p2, p2, p2, p2, p11, p13, p61, p69763⟩ (by decide +kernel)

theorem p19474582069 : Nat.Prime 19474582069 :=
  certified 19474582069 2 35 [2, 2, 3, 3, 67, 157, 51427]
    ⟨p2, p2, p3, p3, p67, p157, p51427⟩ (by decide +kernel)

theorem p19485088393 : Nat.Prime 19485088393 :=
  certified 19485088393 17 35 [2, 2, 2, 3, 7, 11, 19, 167, 3323]
    ⟨p2, p2, p2, p3, p7, p11, p19, p167, p3323⟩ (by decide +kernel)

theorem p19487321957 : Nat.Prime 19487321957 :=
  certified 19487321957 2 35 [2, 2, 19, 256412131]
    ⟨p2, p2, p19, p256412131⟩ (by decide +kernel)

theorem p19493465153 : Nat.Prime 19493465153 :=
  certified 19493465153 3 35 [2, 2, 2, 2, 2, 2, 7, 4363, 9973]
    ⟨p2, p2, p2, p2, p2, p2, p7, p4363, p9973⟩ (by decide +kernel)

theorem p19494256343 : Nat.Prime 19494256343 :=
  certified 19494256343 5 35 [2, 11, 4231, 209431]
    ⟨p2, p11, p4231, p209431⟩ (by decide +kernel)

theorem p19505753507 : Nat.Prime 19505753507 :=
  certified 19505753507 2 35 [2, 643, 15167771]
    ⟨p2, p643, p15167771⟩ (by decide +kernel)

theorem p19506172513 : Nat.Prime 19506172513 :=
  certified 19506172513 5 35 [2, 2, 2, 2, 2, 3, 203189297]
    ⟨p2, p2, p2, p2, p2, p3, p203189297⟩ (by decide +kernel)

theorem p19506929657 : Nat.Prime 19506929657 :=
  certified 19506929657 3 35 [2, 2, 2, 1999, 1219793]
    ⟨p2, p2, p2, p1999, p1219793⟩ (by decide +kernel)

theorem p19510781539 : Nat.Prime 19510781539 :=
  certified 19510781539 3 35 [2, 3, 1451, 2241073]
    ⟨p2, p3, p1451, p2241073⟩ (by decide +kernel)

theorem p19515596887 : Nat.Prime 19515596887 :=
  certified 19515596887 3 35 [2, 3, 3, 8677, 124951]
    ⟨p2, p3, p3, p8677, p124951⟩ (by decide +kernel)

theorem p19516928201 : Nat.Prime 19516928201 :=
  certified 19516928201 21 35 [2, 2, 2, 5, 5, 7, 11, 17, 127, 587]
    ⟨p2, p2, p2, p5, p5, p7, p11, p17, p127, p587⟩ (by decide +kernel)

theorem p19518604673 : Nat.Prime 19518604673 :=
  certified 19518604673 5 35 [2, 2, 2, 2, 2, 2, 2, 7, 17, 37, 59, 587]
    ⟨p2, p2, p2, p2, p2, p2, p2, p7, p17, p37, p59, p587⟩ (by decide +kernel)

theorem p19521957821 : Nat.Prime 19521957821 :=
  certified 19521957821 2 35 [2, 2, 5, 17, 57417523]
    ⟨p2, p2, p5, p17, p57417523⟩ (by decide +kernel)

theorem p19522987031 : Nat.Prime 19522987031 :=
  certified 19522987031 7 35 [2, 5, 659, 2962517]
    ⟨p2, p5, p659, p2962517⟩ (by decide +kernel)

theorem p19524193433 : Nat.Prime 19524193433 :=
  certified 19524193433 3 35 [2, 2, 2, 19, 181, 193, 3677]
    ⟨p2, p2, p2, p19, p181, p193, p3677⟩ (by decide +kernel)

theorem p19526988113 : Nat.Prime 19526988113 :=
  certified 19526988113 3 35 [2, 2, 2, 2, 107, 653, 17467]
    ⟨p2, p2, p2, p2, p107, p653, p17467⟩ (by decide +kernel)

theorem p19530900841 : Nat.Prime 19530900841 :=
  certified 19530900841 19 35 [2, 2, 2, 3, 5, 11, 17, 137, 6353]
    ⟨p2, p2, p2, p3, p5, p11, p17, p137, p6353⟩ (by decide +kernel)

theorem p19532578073 : Nat.Prime 19532578073 :=
  certified 19532578073 5 35 [2, 2, 2, 7, 67, 149, 34939]
    ⟨p2, p2, p2, p7, p67, p149, p34939⟩ (by decide +kernel)

theorem p19532958899 : Nat.Prime 19532958899 :=
  certified 19532958899 2 35 [2, 9766479449]
    ⟨p2, p9766479449⟩ (by decide +kernel)

theorem p19535330417 : Nat.Prime 19535330417 :=
  certified 19535330417 3 35 [2, 2, 2, 2, 7, 23, 47, 317, 509]
    ⟨p2, p2, p2, p2, p7, p23, p47, p317, p509⟩ (by decide +kernel)

theorem p19537886821 : Nat.Prime 19537886821 :=
  certified 19537886821 10 35 [2, 2, 3, 5, 17, 23, 211, 3947]
    ⟨p2, p2, p3, p5, p17, p23, p211, p3947⟩ (by decide +kernel)

theorem p19539284213 : Nat.Prime 19539284213 :=
  certified 19539284213 3 35 [2, 2, 7, 697831579]
    ⟨p2, p2, p7, p697831579⟩ (by decide +kernel)

theorem p19539422359 : Nat.Prime 19539422359 :=
  certified 19539422359 3 35 [2, 3, 7237, 449989]
    ⟨p2, p3, p7237, p449989⟩ (by decide +kernel)

theorem p19544319523 : Nat.Prime 19544319523 :=
  certified 19544319523 2 35 [2, 3, 3, 3, 7, 13, 3977273]
    ⟨p2, p3, p3, p3, p7, p13, p3977273⟩ (by decide +kernel)

theorem p19552708507 : Nat.Prime 19552708507 :=
  certified 19552708507 14 35 [2, 3, 73, 73, 89, 6871]
    ⟨p2, p3, p73, p73, p89, p6871⟩ (by decide +kernel)

theorem p19554386567 : Nat.Prime 19554386567 :=
  certified 19554386567 5 35 [2, 11, 13, 47, 479, 3037]
    ⟨p2, p11, p13, p47, p479, p3037⟩ (by decide +kernel)

theorem p19559447669 : Nat.Prime 19559447669 :=
  certified 19559447669 2 35 [2, 2, 43, 83, 1370093]
    ⟨p2, p2, p43, p83, p1370093⟩ (by decide +kernel)

theorem p19561099309 : Nat.Prime 19561099309 :=
  certified 19561099309 2 35 [2, 2, 3, 79, 127, 162473]
    ⟨p2, p2, p3, p79, p127, p162473⟩ (by decide +kernel)

theorem p19564332101 : Nat.Prime 19564332101 :=
  certified 19564332101 10 35 [2, 2, 5, 5, 2971, 65851]
    ⟨p2, p2, p5, p5, p2971, p65851⟩ (by decide +kernel)

theorem p19567253677 : Nat.Prime 19567253677 :=
  certified 19567253677 2 35 [2, 2, 3, 857, 1283, 1483]
    ⟨p2, p2, p3, p857, p1283, p1483⟩ (by decide +kernel)

theorem p19571069143 : Nat.Prime 19571069143 :=
  certified 19571069143 5 35 [2, 3, 3, 433, 2511043]
    ⟨p2, p3, p3, p433, p2511043⟩ (by decide +kernel)

theorem p19572289757 : Nat.Prime 19572289757 :=
  certified 19572289757 2 35 [2, 2, 2729, 1792991]
    ⟨p2, p2, p2729, p1792991⟩ (by decide +kernel)

theorem p19574761463 : Nat.Prime 19574761463 :=
  certified 19574761463 5 35 [2, 59, 149, 313, 3557]
    ⟨p2, p59, p149, p313, p3557⟩ (by decide +kernel)

theorem p19574843399 : Nat.Prime 19574843399 :=
  certified 19574843399 11 35 [2, 11, 1301, 683909]
    ⟨p2, p11, p1301, p683909⟩ (by decide +kernel)

theorem p19579632353 : Nat.Prime 19579632353 :=
  certified 19579632353 3 35 [2, 2, 2, 2, 2, 7, 6421, 13613]
    ⟨p2, p2, p2, p2, p2, p7, p6421, p13613⟩ (by decide +kernel)

theorem p19583623417 : Nat.Prime 19583623417 :=
  certified 19583623417 5 35 [2, 2, 2, 3, 7, 7, 7, 17, 139939]
    ⟨p2, p2, p2, p3, p7, p7, p7, p17, p139939⟩ (by decide +kernel)

theorem p19584757993 : Nat.Prime 19584757993 :=
  certified 19584757993 5 35 [2, 2, 2, 3, 18461, 44203]
    ⟨p2, p2, p2, p3, p18461, p44203⟩ (by decide +kernel)

theorem p19590761027 : Nat.Prime 19590761027 :=
  certified 19590761027 2 35 [2, 10949, 894637]
    ⟨p2, p10949, p894637⟩ (by decide +kernel)

theorem p19597472107 : Nat.Prime 19597472107 :=
  certified 19597472107 5 35 [2, 3, 73, 73, 191, 3209]
    ⟨p2, p3, p73, p73, p191, p3209⟩ (by decide +kernel)

theorem p19602520073 : Nat.Prime 19602520073 :=
  certified 19602520073 3 35 [2, 2, 2, 17, 29, 71, 70003]
    ⟨p2, p2, p2, p17, p29, p71, p70003⟩ (by decide +kernel)

theorem p19617417719 : Nat.Prime 19617417719 :=
  certified 19617417719 7 35 [2, 71, 138150829]
    ⟨p2, p71, p138150829⟩ (by decide +kernel)

theorem p19619324717 : Nat.Prime 19619324717 :=
  certified 19619324717 2 35 [2, 2, 419, 499, 23459]
    ⟨p2, p2, p419, p499, p23459⟩ (by decide +kernel)

theorem p19619885029 : Nat.Prime 19619885029 :=
  certified 19619885029 2 35 [2, 2, 3, 17, 43, 139, 16091]
    ⟨p2, p2, p3, p17, p43, p139, p16091⟩ (by decide +kernel)

theorem p19637458019 : Nat.Prime 19637458019 :=
  certified 19637458019 2 35 [2, 19, 521, 709, 1399]
    ⟨p2, p19, p521, p709, p1399⟩ (by decide +kernel)

theorem p19642440967 : Nat.Prime 19642440967 :=
  certified 19642440967 3 35 [2, 3, 41, 1249, 63929]
    ⟨p2, p3, p41, p1249, p63929⟩ (by decide +kernel)

theorem p19646787869 : Nat.Prime 19646787869 :=
  certified 19646787869 2 35 [2, 2, 17, 41, 7046911]
    ⟨p2, p2, p17, p41, p7046911⟩ (by decide +kernel)

theorem p19655198789 : Nat.Prime 19655198789 :=
  certified 19655198789 2 35 [2, 2, 17, 289047041]
    ⟨p2, p2, p17, p289047041⟩ (by decide +kernel)

theorem p19661928763 : Nat.Prime 19661928763 :=
  certified 19661928763 3 35 [2, 3, 7, 101, 4635061]
    ⟨p2, p3, p7, p101, p4635061⟩ (by decide +kernel)

theorem p19663611433 : Nat.Prime 19663611433 :=
  certified 19663611433 5 35 [2, 2, 2, 3, 4219, 194197]
    ⟨p2, p2, p2, p3, p4219, p194197⟩ (by decide +kernel)

theorem p19666006163 : Nat.Prime 19666006163 :=
  certified 19666006163 2 35 [2, 11, 893909371]
    ⟨p2, p11, p893909371⟩ (by decide +kernel)

theorem p19666415947 : Nat.Prime 19666415947 :=
  certified 19666415947 5 35 [2, 3, 29, 79, 439, 3259]
    ⟨p2, p3, p29, p79, p439, p3259⟩ (by decide +kernel)

theorem p19673709091 : Nat.Prime 19673709091 :=
  certified 19673709091 3 35 [2, 3, 5, 7, 93684329]
    ⟨p2, p3, p5, p7, p93684329⟩ (by decide +kernel)

theorem p19675392307 : Nat.Prime 19675392307 :=
  certified 19675392307 2 35 [2, 3, 17, 73, 1367, 1933]
    ⟨p2, p3, p17, p73, p1367, p1933⟩ (by decide +kernel)

theorem p19688079991 : Nat.Prime 19688079991 :=
  certified 19688079991 3 35 [2, 3, 5, 29, 37, 611621]
    ⟨p2, p3, p5, p29, p37, p611621⟩ (by decide +kernel)

theorem p19688860487 : Nat.Prime 19688860487 :=
  certified 19688860487 5 35 [2, 179, 54996817]
    ⟨p2, p179, p54996817⟩ (by decide +kernel)

theorem p19692198023 : Nat.Prime 19692198023 :=
  certified 19692198023 5 35 [2, 7, 24029, 58537]
    ⟨p2, p7, p24029, p58537⟩ (by decide +kernel)

theorem p19695034913 : Nat.Prime 19695034913 :=
  certified 19695034913 6 35 [2, 2, 2, 2, 2, 7, 7, 47, 179, 1493]
    ⟨p2, p2, p2, p2, p2, p7, p7, p47, p179, p1493⟩ (by decide +kernel)

theorem p19713776221 : Nat.Prime 19713776221 :=
  certified 19713776221 10 35 [2, 2, 3, 3, 3, 5, 71, 431, 1193]
    ⟨p2, p2, p3, p3, p3, p5, p71, p431, p1193⟩ (by decide +kernel)

theorem p19714369837 : Nat.Prime 19714369837 :=
  certified 19714369837 13 35 [2, 2, 3, 7, 191, 1013, 1213]
    ⟨p2, p2, p3, p7, p191, p1013, p1213⟩ (by decide +kernel)

theorem p19715248913 : Nat.Prime 19715248913 :=
  certified 19715248913 3 35 [2, 2, 2, 2, 17551, 70207]
    ⟨p2, p2, p2, p2, p17551, p70207⟩ (by decide +kernel)

theorem p19718618851 : Nat.Prime 19718618851 :=
  certified 19718618851 7 35 [2, 3, 3, 5, 5, 7, 101, 61979]
    ⟨p2, p3, p3, p5, p5, p7, p101, p61979⟩ (by decide +kernel)

theorem p19727045189 : Nat.Prime 19727045189 :=
  certified 19727045189 2 35 [2, 2, 4751, 1038047]
    ⟨p2, p2, p4751, p1038047⟩ (by decide +kernel)

theorem p19730039321 : Nat.Prime 19730039321 :=
  certified 19730039321 6 35 [2, 2, 2, 5, 493250983]
    ⟨p2, p2, p2, p5, p493250983⟩ (by decide +kernel)

theorem p19732663277 : Nat.Prime 19732663277 :=
  certified 19732663277 2 35 [2, 2, 4933165819]
    ⟨p2, p2, p4933165819⟩ (by decide +kernel)

theorem p19733787349 : Nat.Prime 19733787349 :=
  certified 19733787349 2 35 [2, 2, 3, 11, 37, 59, 68483]
    ⟨p2, p2, p3, p11, p37, p59, p68483⟩ (by decide +kernel)

theorem p19734206137 : Nat.Prime 19734206137 :=
  certified 19734206137 5 35 [2, 2, 2, 3, 53, 61, 419, 607]
    ⟨p2, p2, p2, p3, p53, p61, p419, p607⟩ (by decide +kernel)

theorem p19746151433 : Nat.Prime 19746151433 :=
  certified 19746151433 3 35 [2, 2, 2, 7, 19, 43, 43, 10037]
    ⟨p2, p2, p2, p7, p19, p43, p43, p10037⟩ (by decide +kernel)

theorem p19748647189 : Nat.Prime 19748647189 :=
  certified 19748647189 7 35 [2, 2, 3, 3, 181, 223, 13591]
    ⟨p2, p2, p3, p3, p181, p223, p13591⟩ (by decide +kernel)

theorem p19766391587 : Nat.Prime 19766391587 :=
  certified 19766391587 2 35 [2, 457, 1823, 11863]
    ⟨p2, p457, p1823, p11863⟩ (by decide +kernel)

theorem p19773140501 : Nat.Prime 19773140501 :=
  certified 19773140501 2 35 [2, 2, 5, 5, 5, 67, 590243]
    ⟨p2, p2, p5, p5, p5, p67, p590243⟩ (by decide +kernel)

theorem p19779328277 : Nat.Prime 19779328277 :=
  certified 19779328277 2 35 [2, 2, 79, 62592811]
    ⟨p2, p2, p79, p62592811⟩ (by decide +kernel)

theorem p19786079557 : Nat.Prime 19786079557 :=
  certified 19786079557 2 35 [2, 2, 3, 3, 4651, 118171]
    ⟨p2, p2, p3, p3, p4651, p118171⟩ (by decide +kernel)

theorem p19790018327 : Nat.Prime 19790018327 :=
  certified 19790018327 5 35 [2, 13, 229, 1237, 2687]
    ⟨p2, p13, p229, p1237, p2687⟩ (by decide +kernel)

theorem p19791143741 : Nat.Prime 19791143741 :=
  certified 19791143741 2 35 [2, 2, 5, 6703, 147629]
    ⟨p2, p2, p5, p6703, p147629⟩ (by decide +kernel)

theorem p19792191901 : Nat.Prime 19792191901 :=
  certified 19792191901 2 35 [2, 2, 3, 5, 5, 13, 1291, 3931]
    ⟨p2, p2, p3, p5, p5, p13, p1291, p3931⟩ (by decide +kernel)

theorem p19793394713 : Nat.Prime 19793394713 :=
  certified 19793394713 3 35 [2, 2, 2, 7, 13, 17, 773, 2069]
    ⟨p2, p2, p2, p7, p13, p17, p773, p2069⟩ (by decide +kernel)

theorem p19798506751 : Nat.Prime 19798506751 :=
  certified 19798506751 3 35 [2, 3, 5, 5, 5, 11, 307, 7817]
    ⟨p2, p3, p5, p5, p5, p11, p307, p7817⟩ (by decide +kernel)

theorem p19801274027 : Nat.Prime 19801274027 :=
  certified 19801274027 2 35 [2, 59, 167807407]
    ⟨p2, p59, p167807407⟩ (by decide +kernel)

theorem p19804651429 : Nat.Prime 19804651429 :=
  certified 19804651429 7 35 [2, 2, 3, 14741, 111959]
    ⟨p2, p2, p3, p14741, p111959⟩ (by decide +kernel)

theorem p19805214349 : Nat.Prime 19805214349 :=
  certified 19805214349 2 35 [2, 2, 3, 3, 23, 3709, 6449]
    ⟨p2, p2, p3, p3, p23, p3709, p6449⟩ (by decide +kernel)

theorem p19808029061 : Nat.Prime 19808029061 :=
  certified 19808029061 2 35 [2, 2, 5, 17, 41, 1420949]
    ⟨p2, p2, p5, p17, p41, p1420949⟩ (by decide +kernel)

theorem p19816578407 : Nat.Prime 19816578407 :=
  certified 19816578407 5 35 [2, 239, 41457277]
    ⟨p2, p239, p41457277⟩ (by decide +kernel)

theorem p19827258383 : Nat.Prime 19827258383 :=
  certified 19827258383 5 35 [2, 2297, 4315903]
    ⟨p2, p2297, p4315903⟩ (by decide +kernel)

theorem p19828300957 : Nat.Prime 19828300957 :=
  certified 19828300957 2 35 [2, 2, 3, 131, 367, 34369]
    ⟨p2, p2, p3, p131, p367, p34369⟩ (by decide +kernel)

theorem p19835623733 : Nat.Prime 19835623733 :=
  certified 19835623733 2 35 [2, 2, 17, 291700349]
    ⟨p2, p2, p17, p291700349⟩ (by decide +kernel)

theorem p19843511663 : Nat.Prime 19843511663 :=
  certified 19843511663 5 35 [2, 13, 37, 20627351]
    ⟨p2, p13, p37, p20627351⟩ (by decide +kernel)

theorem p19860222923 : Nat.Prime 19860222923 :=
  certified 19860222923 2 35 [2, 9930111461]
    ⟨p2, p9930111461⟩ (by decide +kernel)

theorem p19863801667 : Nat.Prime 19863801667 :=
  certified 19863801667 2 35 [2, 3, 3, 3, 47, 2663, 2939]
    ⟨p2, p3, p3, p3, p47, p2663, p2939⟩ (by decide +kernel)

theorem p19874514433 : Nat.Prime 19874514433 :=
  certified 19874514433 10 35 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 61, 212117]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p61, p212117⟩ (by decide +kernel)

theorem p19874796479 : Nat.Prime 19874796479 :=
  certified 19874796479 13 35 [2, 23, 73, 311, 19031]
    ⟨p2, p23, p73, p311, p19031⟩ (by decide +kernel)

theorem p19875953579 : Nat.Prime 19875953579 :=
  certified 19875953579 2 35 [2, 13, 9433, 81041]
    ⟨p2, p13, p9433, p81041⟩ (by decide +kernel)

theorem p19876205837 : Nat.Prime 19876205837 :=
  certified 19876205837 2 35 [2, 2, 4969051459]
    ⟨p2, p2, p4969051459⟩ (by decide +kernel)

theorem p19887486077 : Nat.Prime 19887486077 :=
  certified 19887486077 2 35 [2, 2, 41, 113, 1073143]
    ⟨p2, p2, p41, p113, p1073143⟩ (by decide +kernel)

theorem p19888683233 : Nat.Prime 19888683233 :=
  certified 19888683233 3 35 [2, 2, 2, 2, 2, 11, 56501941]
    ⟨p2, p2, p2, p2, p2, p11, p56501941⟩ (by decide +kernel)

theorem p19898205709 : Nat.Prime 19898205709 :=
  certified 19898205709 2 35 [2, 2, 3, 113, 373, 39341]
    ⟨p2, p2, p3, p113, p373, p39341⟩ (by decide +kernel)

theorem p19899898481 : Nat.Prime 19899898481 :=
  certified 19899898481 24 35 [2, 2, 2, 2, 5, 7, 11, 229, 14107]
    ⟨p2, p2, p2, p2, p5, p7, p11, p229, p14107⟩ (by decide +kernel)

theorem p19901591321 : Nat.Prime 19901591321 :=
  certified 19901591321 3 35 [2, 2, 2, 5, 13, 2713, 14107]
    ⟨p2, p2, p2, p5, p13, p2713, p14107⟩ (by decide +kernel)

theorem p19903507289 : Nat.Prime 19903507289 :=
  certified 19903507289 3 35 [2, 2, 2, 7, 409, 868997]
    ⟨p2, p2, p2, p7, p409, p868997⟩ (by decide +kernel)

theorem p19912652861 : Nat.Prime 19912652861 :=
  certified 19912652861 2 35 [2, 2, 5, 41, 24283723]
    ⟨p2, p2, p5, p41, p24283723⟩ (by decide +kernel)

theorem p19915136629 : Nat.Prime 19915136629 :=
  certified 19915136629 6 35 [2, 2, 3, 157, 257, 41131]
    ⟨p2, p2, p3, p157, p257, p41131⟩ (by decide +kernel)

theorem p19917385483 : Nat.Prime 19917385483 :=
  certified 19917385483 2 35 [2, 3, 283, 11729909]
    ⟨p2, p3, p283, p11729909⟩ (by decide +kernel)

theorem p19926420989 : Nat.Prime 19926420989 :=
  certified 19926420989 2 35 [2, 2, 41, 47, 2585161]
    ⟨p2, p2, p41, p47, p2585161⟩ (by decide +kernel)

theorem p19932074717 : Nat.Prime 19932074717 :=
  certified 19932074717 2 35 [2, 2, 19, 262264141]
    ⟨p2, p2, p19, p262264141⟩ (by decide +kernel)

theorem p19937157593 : Nat.Prime 19937157593 :=
  certified 19937157593 3 35 [2, 2, 2, 11, 17, 3209, 4153]
    ⟨p2, p2, p2, p11, p17, p3209, p4153⟩ (by decide +kernel)

theorem p19939212551 : Nat.Prime 19939212551 :=
  certified 19939212551 22 35 [2, 5, 5, 421, 839, 1129]
    ⟨p2, p5, p5, p421, p839, p1129⟩ (by decide +kernel)

theorem p19945185613 : Nat.Prime 19945185613 :=
  certified 19945185613 2 35 [2, 2, 3, 11, 631, 239461]
    ⟨p2, p2, p3, p11, p631, p239461⟩ (by decide +kernel)

theorem p19950244703 : Nat.Prime 19950244703 :=
  certified 19950244703 5 35 [2, 17, 71, 83, 99571]
    ⟨p2, p17, p71, p83, p99571⟩ (by decide +kernel)

theorem p19952291287 : Nat.Prime 19952291287 :=
  certified 19952291287 3 35 [2, 3, 3, 19, 643, 90731]
    ⟨p2, p3, p3, p19, p643, p90731⟩ (by decide +kernel)

theorem p19956930353 : Nat.Prime 19956930353 :=
  certified 19956930353 3 35 [2, 2, 2, 2, 23, 37, 83, 17659]
    ⟨p2, p2, p2, p2, p23, p37, p83, p17659⟩ (by decide +kernel)

theorem p19965972589 : Nat.Prime 19965972589 :=
  certified 19965972589 2 35 [2, 2, 3, 15601, 106649]
    ⟨p2, p2, p3, p15601, p106649⟩ (by decide +kernel)

theorem p19967668241 : Nat.Prime 19967668241 :=
  certified 19967668241 14 35 [2, 2, 2, 2, 5, 13, 17, 1039, 1087]
    ⟨p2, p2, p2, p2, p5, p13, p17, p1039, p1087⟩ (by decide +kernel)

theorem p19971059749 : Nat.Prime 19971059749 :=
  certified 19971059749 2 35 [2, 2, 3, 1741, 955919]
    ⟨p2, p2, p3, p1741, p955919⟩ (by decide +kernel)

theorem p19985759639 : Nat.Prime 19985759639 :=
  certified 19985759639 19 35 [2, 13, 227, 1621, 2089]
    ⟨p2, p13, p227, p1621, p2089⟩ (by decide +kernel)

theorem p19993540691 : Nat.Prime 19993540691 :=
  certified 19993540691 2 35 [2, 5, 1283, 1558343]
    ⟨p2, p5, p1283, p1558343⟩ (by decide +kernel)

theorem p19997635753 : Nat.Prime 19997635753 :=
  certified 19997635753 15 35 [2, 2, 2, 3, 3, 3, 3, 23, 881, 1523]
    ⟨p2, p2, p2, p3, p3, p3, p3, p23, p881, p1523⟩ (by decide +kernel)

theorem p19998626471 : Nat.Prime 19998626471 :=
  certified 19998626471 13 35 [2, 5, 28283, 70709]
    ⟨p2, p5, p28283, p70709⟩ (by decide +kernel)

theorem p20006122247 : Nat.Prime 20006122247 :=
  certified 20006122247 5 35 [2, 11, 23, 877, 45083]
    ⟨p2, p11, p23, p877, p45083⟩ (by decide +kernel)

theorem p20011214513 : Nat.Prime 20011214513 :=
  certified 20011214513 3 35 [2, 2, 2, 2, 17683, 70729]
    ⟨p2, p2, p2, p2, p17683, p70729⟩ (by decide +kernel)

theorem p20015353991 : Nat.Prime 20015353991 :=
  certified 20015353991 17 35 [2, 5, 1109, 1217, 1483]
    ⟨p2, p5, p1109, p1217, p1483⟩ (by decide +kernel)

theorem p20021400983 : Nat.Prime 20021400983 :=
  certified 20021400983 5 35 [2, 11, 131, 6947051]
    ⟨p2, p11, p131, p6947051⟩ (by decide +kernel)

theorem p20024797069 : Nat.Prime 20024797069 :=
  certified 20024797069 2 35 [2, 2, 3, 3, 251, 2216113]
    ⟨p2, p2, p3, p3, p251, p2216113⟩ (by decide +kernel)

theorem p20027570441 : Nat.Prime 20027570441 :=
  certified 20027570441 3 35 [2, 2, 2, 5, 47, 73, 145931]
    ⟨p2, p2, p2, p5, p47, p73, p145931⟩ (by decide +kernel)

theorem p20028076501 : Nat.Prime 20028076501 :=
  certified 20028076501 10 35 [2, 2, 3, 5, 5, 5, 13352051]
    ⟨p2, p2, p3, p5, p5, p5, p13352051⟩ (by decide +kernel)

theorem p20036685577 : Nat.Prime 20036685577 :=
  certified 20036685577 5 35 [2, 2, 2, 3, 31, 43, 761, 823]
    ⟨p2, p2, p2, p3, p31, p43, p761, p823⟩ (by decide +kernel)

theorem p20043056977 : Nat.Prime 20043056977 :=
  certified 20043056977 5 35 [2, 2, 2, 2, 3, 9209, 45343]
    ⟨p2, p2, p2, p2, p3, p9209, p45343⟩ (by decide +kernel)

theorem p20049105749 : Nat.Prime 20049105749 :=
  certified 20049105749 2 35 [2, 2, 7, 19, 461, 81749]
    ⟨p2, p2, p7, p19, p461, p81749⟩ (by decide +kernel)

theorem p20053264747 : Nat.Prime 20053264747 :=
  certified 20053264747 2 35 [2, 3, 3342210791]
    ⟨p2, p3, p3342210791⟩ (by decide +kernel)

theorem p20058773401 : Nat.Prime 20058773401 :=
  certified 20058773401 22 35 [2, 2, 2, 3, 3, 5, 5, 1663, 6701]
    ⟨p2, p2, p2, p3, p3, p5, p5, p1663, p6701⟩ (by decide +kernel)

theorem p20069538877 : Nat.Prime 20069538877 :=
  certified 20069538877 2 35 [2, 2, 3, 3, 103, 5412497]
    ⟨p2, p2, p3, p3, p103, p5412497⟩ (by decide +kernel)

theorem p20070672001 : Nat.Prime 20070672001 :=
  certified 20070672001 22 35 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 257, 1627]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p5, p5, p257, p1627⟩ (by decide +kernel)

theorem p20072665883 : Nat.Prime 20072665883 :=
  certified 20072665883 2 35 [2, 109, 92076449]
    ⟨p2, p109, p92076449⟩ (by decide +kernel)

theorem p20079098639 : Nat.Prime 20079098639 :=
  certified 20079098639 13 35 [2, 8387, 1197037]
    ⟨p2, p8387, p1197037⟩ (by decide +kernel)

theorem p20081440637 : Nat.Prime 20081440637 :=
  certified 20081440637 2 35 [2, 2, 26209, 191551]
    ⟨p2, p2, p26209, p191551⟩ (by decide +kernel)

theorem p20081901481 : Nat.Prime 20081901481 :=
  certified 20081901481 7 35 [2, 2, 2, 3, 5, 991, 168869]
    ⟨p2, p2, p2, p3, p5, p991, p168869⟩ (by decide +kernel)

theorem p20087676341 : Nat.Prime 20087676341 :=
  certified 20087676341 2 35 [2, 2, 5, 17, 1663, 35527]
    ⟨p2, p2, p5, p17, p1663, p35527⟩ (by decide +kernel)

theorem p20089376063 : Nat.Prime 20089376063 :=
  certified 20089376063 5 35 [2, 7, 41, 541, 64693]
    ⟨p2, p7, p41, p541, p64693⟩ (by decide +kernel)

theorem p20091861971 : Nat.Prime 20091861971 :=
  certified 20091861971 6 35 [2, 5, 2113, 950869]
    ⟨p2, p5, p2113, p950869⟩ (by decide +kernel)

theorem p20096712379 : Nat.Prime 20096712379 :=
  certified 20096712379 3 35 [2, 3, 3, 29, 4547, 8467]
    ⟨p2, p3, p3, p29, p4547, p8467⟩ (by decide +kernel)

theorem p20105254837 : Nat.Prime 20105254837 :=
  certified 20105254837 2 35 [2, 2, 3, 3, 3, 157, 181, 6551]
    ⟨p2, p2, p3, p3, p3, p157, p181, p6551⟩ (by decide +kernel)

theorem p20108090801 : Nat.Prime 20108090801 :=
  certified 20108090801 3 35 [2, 2, 2, 2, 5, 5, 7, 7, 709, 1447]
    ⟨p2, p2, p2, p2, p5, p5, p7, p7, p709, p1447⟩ (by decide +kernel)

theorem p20110359553 : Nat.Prime 20110359553 :=
  certified 20110359553 13 35 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 277, 23633]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p277, p23633⟩ (by decide +kernel)

theorem p20113848421 : Nat.Prime 20113848421 :=
  certified 20113848421 10 35 [2, 2, 3, 5, 29, 31, 61, 6113]
    ⟨p2, p2, p3, p5, p29, p31, p61, p6113⟩ (by decide +kernel)

theorem p20115465233 : Nat.Prime 20115465233 :=
  certified 20115465233 3 35 [2, 2, 2, 2, 17729, 70913]
    ⟨p2, p2, p2, p2, p17729, p70913⟩ (by decide +kernel)

theorem p20120807821 : Nat.Prime 20120807821 :=
  certified 20120807821 6 35 [2, 2, 3, 5, 15761, 21277]
    ⟨p2, p2, p3, p5, p15761, p21277⟩ (by decide +kernel)

theorem p20121705761 : Nat.Prime 20121705761 :=
  certified 20121705761 6 35 [2, 2, 2, 2, 2, 5, 13, 1091, 8867]
    ⟨p2, p2, p2, p2, p2, p5, p13, p1091, p8867⟩ (by decide +kernel)

theorem p20122273441 : Nat.Prime 20122273441 :=
  certified 20122273441 23 35 [2, 2, 2, 2, 2, 3, 3, 5, 89, 197, 797]
    ⟨p2, p2, p2, p2, p2, p3, p3, p5, p89, p197, p797⟩ (by decide +kernel)

theorem p20125110767 : Nat.Prime 20125110767 :=
  certified 20125110767 5 35 [2, 5519, 1823257]
    ⟨p2, p5519, p1823257⟩ (by decide +kernel)

theorem p20131730407 : Nat.Prime 20131730407 :=
  certified 20131730407 5 35 [2, 3, 3, 1118429467]
    ⟨p2, p3, p3, p1118429467⟩ (by decide +kernel)

theorem p20133763873 : Nat.Prime 20133763873 :=
  certified 20133763873 7 35 [2, 2, 2, 2, 2, 3, 97, 661, 3271]
    ⟨p2, p2, p2, p2, p2, p3, p97, p661, p3271⟩ (by decide +kernel)

theorem p20144408309 : Nat.Prime 20144408309 :=
  certified 20144408309 2 35 [2, 2, 6029, 835313]
    ⟨p2, p2, p6029, p835313⟩ (by decide +kernel)

theorem p20146111943 : Nat.Prime 20146111943 :=
  certified 20146111943 5 35 [2, 11, 277, 467, 7079]
    ⟨p2, p11, p277, p467, p7079⟩ (by decide +kernel)

theorem p20152925477 : Nat.Prime 20152925477 :=
  certified 20152925477 2 35 [2, 2, 281, 1129, 15881]
    ⟨p2, p2, p281, p1129, p15881⟩ (by decide +kernel)

theorem p20165987869 : Nat.Prime 20165987869 :=
  certified 20165987869 2 35 [2, 2, 3, 13, 13, 29, 342889]
    ⟨p2, p2, p3, p13, p13, p29, p342889⟩ (by decide +kernel)

theorem p20170704067 : Nat.Prime 20170704067 :=
  certified 20170704067 3 35 [2, 3, 53, 63429887]
    ⟨p2, p3, p53, p63429887⟩ (by decide +kernel)

theorem p20175077513 : Nat.Prime 20175077513 :=
  certified 20175077513 3 35 [2, 2, 2, 29, 31, 79, 35509]
    ⟨p2, p2, p2, p29, p31, p79, p35509⟩ (by decide +kernel)

theorem p20177918389 : Nat.Prime 20177918389 :=
  certified 20177918389 2 35 [2, 2, 3, 3, 43, 13034831]
    ⟨p2, p2, p3, p3, p43, p13034831⟩ (by decide +kernel)

theorem p20179449343 : Nat.Prime 20179449343 :=
  certified 20179449343 5 35 [2, 3, 3, 13, 47, 167, 10987]
    ⟨p2, p3, p3, p13, p47, p167, p10987⟩ (by decide +kernel)

theorem p20179935547 : Nat.Prime 20179935547 :=
  certified 20179935547 2 35 [2, 3, 23, 5147, 28411]
    ⟨p2, p3, p23, p5147, p28411⟩ (by decide +kernel)

theorem p20183032487 : Nat.Prime 20183032487 :=
  certified 20183032487 5 35 [2, 5651, 1785793]
    ⟨p2, p5651, p1785793⟩ (by decide +kernel)

theorem p20183628251 : Nat.Prime 20183628251 :=
  certified 20183628251 2 35 [2, 5, 5, 5, 17, 863, 5503]
    ⟨p2, p5, p5, p5, p17, p863, p5503⟩ (by decide +kernel)

theorem p20188627787 : Nat.Prime 20188627787 :=
  certified 20188627787 2 35 [2, 2543, 3969451]
    ⟨p2, p2543, p3969451⟩ (by decide +kernel)

theorem p20191557401 : Nat.Prime 20191557401 :=
  certified 20191557401 3 35 [2, 2, 2, 5, 5, 7, 7, 23, 29, 3089]
    ⟨p2, p2, p2, p5, p5, p7, p7, p23, p29, p3089⟩ (by decide +kernel)

theorem p20195536313 : Nat.Prime 20195536313 :=
  certified 20195536313 3 35 [2, 2, 2, 7, 10151, 35527]
    ⟨p2, p2, p2, p7, p10151, p35527⟩ (by decide +kernel)

theorem p20203072447 : Nat.Prime 20203072447 :=
  certified 20203072447 3 35 [2, 3, 89, 37833469]
    ⟨p2, p3, p89, p37833469⟩ (by decide +kernel)

theorem p20206906799 : Nat.Prime 20206906799 :=
  certified 20206906799 7 35 [2, 13, 599, 1297477]
    ⟨p2, p13, p599, p1297477⟩ (by decide +kernel)

theorem p20208612647 : Nat.Prime 20208612647 :=
  certified 20208612647 5 35 [2, 157, 64358639]
    ⟨p2, p157, p64358639⟩ (by decide +kernel)

theorem p20210574463 : Nat.Prime 20210574463 :=
  certified 20210574463 3 35 [2, 3, 13, 13, 701, 28433]
    ⟨p2, p3, p13, p13, p701, p28433⟩ (by decide +kernel)

theorem p20212024559 : Nat.Prime 20212024559 :=
  certified 20212024559 11 35 [2, 11, 37, 337, 73681]
    ⟨p2, p11, p37, p337, p73681⟩ (by decide +kernel)

theorem p20216112757 : Nat.Prime 20216112757 :=
  certified 20216112757 2 35 [2, 2, 3, 7, 1303, 184703]
    ⟨p2, p2, p3, p7, p1303, p184703⟩ (by decide +kernel)

theorem p20217711281 : Nat.Prime 20217711281 :=
  certified 20217711281 6 35 [2, 2, 2, 2, 5, 13, 1367, 14221]
    ⟨p2, p2, p2, p2, p5, p13, p1367, p14221⟩ (by decide +kernel)

theorem p20220162713 : Nat.Prime 20220162713 :=
  certified 20220162713 3 35 [2, 2, 2, 17, 53, 1549, 1811]
    ⟨p2, p2, p2, p17, p53, p1549, p1811⟩ (by decide +kernel)

theorem p20223136103 : Nat.Prime 20223136103 :=
  certified 20223136103 5 35 [2, 13, 37, 41, 229, 2239]
    ⟨p2, p13, p37, p41, p229, p2239⟩ (by decide +kernel)

theorem p20223968477 : Nat.Prime 20223968477 :=
  certified 20223968477 2 35 [2, 2, 1319, 3833201]
    ⟨p2, p2, p1319, p3833201⟩ (by decide +kernel)

theorem p20226789137 : Nat.Prime 20226789137 :=
  certified 20226789137 3 35 [2, 2, 2, 2, 281, 4498841]
    ⟨p2, p2, p2, p2, p281, p4498841⟩ (by decide +kernel)

theorem p20227381721 : Nat.Prime 20227381721 :=
  certified 20227381721 12 35 [2, 2, 2, 5, 7, 13, 547, 10159]
    ⟨p2, p2, p2, p5, p7, p13, p547, p10159⟩ (by decide +kernel)

theorem p20235148823 : Nat.Prime 20235148823 :=
  certified 20235148823 5 35 [2, 7, 4139, 349207]
    ⟨p2, p7, p4139, p349207⟩ (by decide +kernel)

theorem p20245292453 : Nat.Prime 20245292453 :=
  certified 20245292453 2 35 [2, 2, 7, 11, 17, 19, 109, 1867]
    ⟨p2, p2, p7, p11, p17, p19, p109, p1867⟩ (by decide +kernel)

theorem p20254664939 : Nat.Prime 20254664939 :=
  certified 20254664939 2 35 [2, 23, 29, 41, 107, 3461]
    ⟨p2, p23, p29, p41, p107, p3461⟩ (by decide +kernel)

theorem p20268931993 : Nat.Prime 20268931993 :=
  certified 20268931993 10 35 [2, 2, 2, 3, 11863, 71191]
    ⟨p2, p2, p2, p3, p11863, p71191⟩ (by decide +kernel)

theorem p20280004579 : Nat.Prime 20280004579 :=
  certified 20280004579 7 35 [2, 3, 3, 19, 19, 41, 163, 467]
    ⟨p2, p3, p3, p19, p19, p41, p163, p467⟩ (by decide +kernel)

theorem p20291963677 : Nat.Prime 20291963677 :=
  certified 20291963677 2 35 [2, 2, 3, 43, 47, 836713]
    ⟨p2, p2, p3, p43, p47, p836713⟩ (by decide +kernel)

theorem p20294612123 : Nat.Prime 20294612123 :=
  certified 20294612123 2 35 [2, 8273, 1226557]
    ⟨p2, p8273, p1226557⟩ (by decide +kernel)

theorem p20301128279 : Nat.Prime 20301128279 :=
  certified 20301128279 11 35 [2, 349, 4259, 6829]
    ⟨p2, p349, p4259, p6829⟩ (by decide +kernel)

theorem p20314515839 : Nat.Prime 20314515839 :=
  certified 20314515839 7 35 [2, 3323, 3056653]
    ⟨p2, p3323, p3056653⟩ (by decide +kernel)

theorem p20319647189 : Nat.Prime 20319647189 :=
  certified 20319647189 2 35 [2, 2, 17, 12517, 23873]
    ⟨p2, p2, p17, p12517, p23873⟩ (by decide +kernel)

theorem p20323068473 : Nat.Prime 20323068473 :=
  certified 20323068473 3 35 [2, 2, 2, 7, 17, 157, 227, 599]
    ⟨p2, p2, p2, p7, p17, p157, p227, p599⟩ (by decide +kernel)

theorem p20332193237 : Nat.Prime 20332193237 :=
  certified 20332193237 2 35 [2, 2, 5083048309]
    ⟨p2, p2, p5083048309⟩ (by decide +kernel)

theorem p20336190961 : Nat.Prime 20336190961 :=
  certified 20336190961 13 35 [2, 2, 2, 2, 3, 5, 19, 31, 263, 547]
    ⟨p2, p2, p2, p2, p3, p5, p19, p31, p263, p547⟩ (by decide +kernel)

theorem p20336756441 : Nat.Prime 20336756441 :=
  certified 20336756441 15 35 [2, 2, 2, 5, 7, 11, 13, 463, 1097]
    ⟨p2, p2, p2, p5, p7, p11, p13, p463, p1097⟩ (by decide +kernel)

theorem p20343123061 : Nat.Prime 20343123061 :=
  certified 20343123061 10 35 [2, 2, 3, 5, 13, 71, 101, 3637]
    ⟨p2, p2, p3, p5, p13, p71, p101, p3637⟩ (by decide +kernel)

theorem p20366429519 : Nat.Prime 20366429519 :=
  certified 20366429519 7 35 [2, 479, 21259321]
    ⟨p2, p479, p21259321⟩ (by decide +kernel)

theorem p20372823353 : Nat.Prime 20372823353 :=
  certified 20372823353 5 35 [2, 2, 2, 7, 10301, 35317]
    ⟨p2, p2, p2, p7, p10301, p35317⟩ (by decide +kernel)

theorem p20379086779 : Nat.Prime 20379086779 :=
  certified 20379086779 3 35 [2, 3, 83, 331, 123631]
    ⟨p2, p3, p83, p331, p123631⟩ (by decide +kernel)

theorem p20379657437 : Nat.Prime 20379657437 :=
  certified 20379657437 2 35 [2, 2, 1091, 4669949]
    ⟨p2, p2, p1091, p4669949⟩ (by decide +kernel)

theorem p20380131697 : Nat.Prime 20380131697 :=
  certified 20380131697 5 35 [2, 2, 2, 2, 3, 347, 1223591]
    ⟨p2, p2, p2, p2, p3, p347, p1223591⟩ (by decide +kernel)

theorem p20391554017 : Nat.Prime 20391554017 :=
  certified 20391554017 5 35 [2, 2, 2, 2, 2, 3, 3, 41, 1726927]
    ⟨p2, p2, p2, p2, p2, p3, p3, p41, p1726927⟩ (by decide +kernel)

theorem p20392507073 : Nat.Prime 20392507073 :=
  certified 20392507073 5 35 [2, 2, 2, 2, 2, 2, 7, 919, 49531]
    ⟨p2, p2, p2, p2, p2, p2, p7, p919, p49531⟩ (by decide +kernel)

theorem p20407706651 : Nat.Prime 20407706651 :=
  certified 20407706651 2 35 [2, 5, 5, 408154133]
    ⟨p2, p5, p5, p408154133⟩ (by decide +kernel)

theorem p20410979627 : Nat.Prime 20410979627 :=
  certified 20410979627 2 35 [2, 37, 9623, 28663]
    ⟨p2, p37, p9623, p28663⟩ (by decide +kernel)

theorem p20412122597 : Nat.Prime 20412122597 :=
  certified 20412122597 2 35 [2, 2, 541, 9432589]
    ⟨p2, p2, p541, p9432589⟩ (by decide +kernel)

theorem p20414597711 : Nat.Prime 20414597711 :=
  certified 20414597711 7 35 [2, 5, 13, 31, 887, 5711]
    ⟨p2, p5, p13, p31, p887, p5711⟩ (by decide +kernel)

theorem p20422153417 : Nat.Prime 20422153417 :=
  certified 20422153417 5 35 [2, 2, 2, 3, 7, 1361, 89317]
    ⟨p2, p2, p2, p3, p7, p1361, p89317⟩ (by decide +kernel)

theorem p20424203593 : Nat.Prime 20424203593 :=
  certified 20424203593 5 35 [2, 2, 2, 3, 13, 2423, 27017]
    ⟨p2, p2, p2, p3, p13, p2423, p27017⟩ (by decide +kernel)

theorem p20431557701 : Nat.Prime 20431557701 :=
  certified 20431557701 2 35 [2, 2, 5, 5, 204315577]
    ⟨p2, p2, p5, p5, p204315577⟩ (by decide +kernel)

theorem p20434166509 : Nat.Prime 20434166509 :=
  certified 20434166509 6 35 [2, 2, 3, 7, 5237, 46451]
    ⟨p2, p2, p3, p7, p5237, p46451⟩ (by decide +kernel)

theorem p20434416593 : Nat.Prime 20434416593 :=
  certified 20434416593 3 35 [2, 2, 2, 2, 107, 167, 71473]
    ⟨p2, p2, p2, p2, p107, p167, p71473⟩ (by decide +kernel)

theorem p20444713411 : Nat.Prime 20444713411 :=
  certified 20444713411 3 35 [2, 3, 5, 11, 71, 872587]
    ⟨p2, p3, p5, p11, p71, p872587⟩ (by decide +kernel)

theorem p20453530631 : Nat.Prime 20453530631 :=
  certified 20453530631 7 35 [2, 5, 13, 109, 1443439]
    ⟨p2, p5, p13, p109, p1443439⟩ (by decide +kernel)

theorem p20461802489 : Nat.Prime 20461802489 :=
  certified 20461802489 3 35 [2, 2, 2, 5297, 482863]
    ⟨p2, p2, p2, p5297, p482863⟩ (by decide +kernel)

theorem p20461824343 : Nat.Prime 20461824343 :=
  certified 20461824343 3 35 [2, 3, 3, 3, 17, 883, 25243]
    ⟨p2, p3, p3, p3, p17, p883, p25243⟩ (by decide +kernel)

theorem p20475822649 : Nat.Prime 20475822649 :=
  certified 20475822649 17 35 [2, 2, 2, 3, 31, 2383, 11549]
    ⟨p2, p2, p2, p3, p31, p2383, p11549⟩ (by decide +kernel)

theorem p20490115931 : Nat.Prime 20490115931 :=
  certified 20490115931 2 35 [2, 5, 137, 463, 32303]
    ⟨p2, p5, p137, p463, p32303⟩ (by decide +kernel)

theorem p20491292681 : Nat.Prime 20491292681 :=
  certified 20491292681 3 35 [2, 2, 2, 5, 97, 199, 26539]
    ⟨p2, p2, p2, p5, p97, p199, p26539⟩ (by decide +kernel)

theorem p20506004249 : Nat.Prime 20506004249 :=
  certified 20506004249 3 35 [2, 2, 2, 17, 17, 31, 223, 1283]
    ⟨p2, p2, p2, p17, p17, p31, p223, p1283⟩ (by decide +kernel)

theorem p20506952861 : Nat.Prime 20506952861 :=
  certified 20506952861 2 35 [2, 2, 5, 1025347643]
    ⟨p2, p2, p5, p1025347643⟩ (by decide +kernel)

theorem p20517411077 : Nat.Prime 20517411077 :=
  certified 20517411077 2 35 [2, 2, 5129352769]
    ⟨p2, p2, p5129352769⟩ (by decide +kernel)

theorem p20518557041 : Nat.Prime 20518557041 :=
  certified 20518557041 3 35 [2, 2, 2, 2, 5, 67, 1069, 3581]
    ⟨p2, p2, p2, p2, p5, p67, p1069, p3581⟩ (by decide +kernel)

theorem p20520275957 : Nat.Prime 20520275957 :=
  certified 20520275957 2 35 [2, 2, 19, 509, 571, 929]
    ⟨p2, p2, p19, p509, p571, p929⟩ (by decide +kernel)

theorem p20522568047 : Nat.Prime 20522568047 :=
  certified 20522568047 5 35 [2, 10261284023]
    ⟨p2, p10261284023⟩ (by decide +kernel)

theorem p20524286929 : Nat.Prime 20524286929 :=
  certified 20524286929 14 35 [2, 2, 2, 2, 3, 29, 1637, 9007]
    ⟨p2, p2, p2, p2, p3, p29, p1637, p9007⟩ (by decide +kernel)

theorem p20528936257 : Nat.Prime 20528936257 :=
  certified 20528936257 5 35 [2, 2, 2, 2, 2, 2, 3, 547, 195469]
    ⟨p2, p2, p2, p2, p2, p2, p3, p547, p195469⟩ (by decide +kernel)

theorem p20532310679 : Nat.Prime 20532310679 :=
  certified 20532310679 11 35 [2, 11, 11, 47, 107, 16871]
    ⟨p2, p11, p11, p47, p107, p16871⟩ (by decide +kernel)

theorem p20539772971 : Nat.Prime 20539772971 :=
  certified 20539772971 3 35 [2, 3, 5, 23561, 29059]
    ⟨p2, p3, p5, p23561, p29059⟩ (by decide +kernel)

theorem p20544348793 : Nat.Prime 20544348793 :=
  certified 20544348793 5 35 [2, 2, 2, 3, 11, 79, 985057]
    ⟨p2, p2, p2, p3, p11, p79, p985057⟩ (by decide +kernel)

theorem p20549316679 : Nat.Prime 20549316679 :=
  certified 20549316679 11 35 [2, 3, 11, 17, 17, 1077347]
    ⟨p2, p3, p11, p17, p17, p1077347⟩ (by decide +kernel)

theorem p20557205129 : Nat.Prime 20557205129 :=
  certified 20557205129 3 35 [2, 2, 2, 1913, 1343257]
    ⟨p2, p2, p2, p1913, p1343257⟩ (by decide +kernel)

theorem p20559831707 : Nat.Prime 20559831707 :=
  certified 20559831707 2 35 [2, 29, 283, 1252579]
    ⟨p2, p29, p283, p1252579⟩ (by decide +kernel)

theorem p20567288561 : Nat.Prime 20567288561 :=
  certified 20567288561 3 35 [2, 2, 2, 2, 5, 7, 13, 197, 14341]
    ⟨p2, p2, p2, p2, p5, p7, p13, p197, p14341⟩ (by decide +kernel)

theorem p20582779417 : Nat.Prime 20582779417 :=
  certified 20582779417 5 35 [2, 2, 2, 3, 617, 1171, 1187]
    ⟨p2, p2, p2, p3, p617, p1171, p1187⟩ (by decide +kernel)

theorem p20589093113 : Nat.Prime 20589093113 :=
  certified 20589093113 5 35 [2, 2, 2, 7, 29, 37, 277, 1237]
    ⟨p2, p2, p2, p7, p29, p37, p277, p1237⟩ (by decide +kernel)

theorem p20592536981 : Nat.Prime 20592536981 :=
  certified 20592536981 2 35 [2, 2, 5, 89, 251, 46091]
    ⟨p2, p2, p5, p89, p251, p46091⟩ (by decide +kernel)

theorem p20593110787 : Nat.Prime 20593110787 :=
  certified 20593110787 2 35 [2, 3, 17, 101, 1998943]
    ⟨p2, p3, p17, p101, p1998943⟩ (by decide +kernel)

theorem p20596239493 : Nat.Prime 20596239493 :=
  certified 20596239493 13 35 [2, 2, 3, 28703, 59797]
    ⟨p2, p2, p3, p28703, p59797⟩ (by decide +kernel)

theorem p20597703359 : Nat.Prime 20597703359 :=
  certified 20597703359 7 35 [2, 71, 145054249]
    ⟨p2, p71, p145054249⟩ (by decide +kernel)

theorem p20606889581 : Nat.Prime 20606889581 :=
  certified 20606889581 7 35 [2, 2, 5, 1223, 842473]
    ⟨p2, p2, p5, p1223, p842473⟩ (by decide +kernel)

theorem p20612057737 : Nat.Prime 20612057737 :=
  certified 20612057737 7 35 [2, 2, 2, 3, 19, 1889, 23929]
    ⟨p2, p2, p2, p3, p19, p1889, p23929⟩ (by decide +kernel)

theorem p20618949641 : Nat.Prime 20618949641 :=
  certified 20618949641 3 35 [2, 2, 2, 5, 83, 173, 35899]
    ⟨p2, p2, p2, p5, p83, p173, p35899⟩ (by decide +kernel)

theorem p20623544861 : Nat.Prime 20623544861 :=
  certified 20623544861 2 35 [2, 2, 5, 1031177243]
    ⟨p2, p2, p5, p1031177243⟩ (by decide +kernel)

theorem p20625842681 : Nat.Prime 20625842681 :=
  certified 20625842681 3 35 [2, 2, 2, 5, 43, 167, 71807]
    ⟨p2, p2, p2, p5, p43, p167, p71807⟩ (by decide +kernel)

theorem p20643079343 : Nat.Prime 20643079343 :=
  certified 20643079343 5 35 [2, 10321539671]
    ⟨p2, p10321539671⟩ (by decide +kernel)

theorem p20649402593 : Nat.Prime 20649402593 :=
  certified 20649402593 3 35 [2, 2, 2, 2, 2, 7, 13, 1283, 5527]
    ⟨p2, p2, p2, p2, p2, p7, p13, p1283, p5527⟩ (by decide +kernel)

theorem p20650313581 : Nat.Prime 20650313581 :=
  certified 20650313581 2 35 [2, 2, 3, 5, 13, 199, 133039]
    ⟨p2, p2, p3, p5, p13, p199, p133039⟩ (by decide +kernel)

theorem p20658025429 : Nat.Prime 20658025429 :=
  certified 20658025429 7 35 [2, 2, 3, 43, 4099, 9767]
    ⟨p2, p2, p3, p43, p4099, p9767⟩ (by decide +kernel)

theorem p20672508889 : Nat.Prime 20672508889 :=
  certified 20672508889 11 35 [2, 2, 2, 3, 3, 4463, 64333]
    ⟨p2, p2, p2, p3, p3, p4463, p64333⟩ (by decide +kernel)

theorem p20680453223 : Nat.Prime 20680453223 :=
  certified 20680453223 5 35 [2, 11, 13, 72309277]
    ⟨p2, p11, p13, p72309277⟩ (by decide +kernel)

theorem p20687356537 : Nat.Prime 20687356537 :=
  certified 20687356537 19 35 [2, 2, 2, 3, 7, 11, 467, 23971]
    ⟨p2, p2, p2, p3, p7, p11, p467, p23971⟩ (by decide +kernel)

theorem p20699440121 : Nat.Prime 20699440121 :=
  certified 20699440121 3 35 [2, 2, 2, 5, 14387, 35969]
    ⟨p2, p2, p2, p5, p14387, p35969⟩ (by decide +kernel)

theorem p20701166621 : Nat.Prime 20701166621 :=
  certified 20701166621 2 35 [2, 2, 5, 30013, 34487]
    ⟨p2, p2, p5, p30013, p34487⟩ (by decide +kernel)

theorem p20701742141 : Nat.Prime 20701742141 :=
  certified 20701742141 2 35 [2, 2, 5, 41, 83, 304169]
    ⟨p2, p2, p5, p41, p83, p304169⟩ (by decide +kernel)

theorem p20713649233 : Nat.Prime 20713649233 :=
  certified 20713649233 5 35 [2, 2, 2, 2, 3, 241, 1790599]
    ⟨p2, p2, p2, p2, p3, p241, p1790599⟩ (by decide +kernel)

theorem p20727648817 : Nat.Prime 20727648817 :=
  certified 20727648817 5 35 [2, 2, 2, 2, 3, 7, 857, 71983]
    ⟨p2, p2, p2, p2, p3, p7, p857, p71983⟩ (by decide +kernel)

theorem p20735711999 : Nat.Prime 20735711999 :=
  certified 20735711999 7 35 [2, 12409, 835511]
    ⟨p2, p12409, p835511⟩ (by decide +kernel)

theorem p20753571277 : Nat.Prime 20753571277 :=
  certified 20753571277 5 35 [2, 2, 3, 3, 3, 192162697]
    ⟨p2, p2, p3, p3, p3, p192162697⟩ (by decide +kernel)

theorem p20756453033 : Nat.Prime 20756453033 :=
  certified 20756453033 3 35 [2, 2, 2, 7, 41, 251, 36017]
    ⟨p2, p2, p2, p7, p41, p251, p36017⟩ (by decide +kernel)

theorem p20769259117 : Nat.Prime 20769259117 :=
  certified 20769259117 5 35 [2, 2, 3, 1730771593]
    ⟨p2, p2, p3, p1730771593⟩ (by decide +kernel)

theorem p20771700511 : Nat.Prime 20771700511 :=
  certified 20771700511 6 35 [2, 3, 5, 11, 359, 175333]
    ⟨p2, p3, p5, p11, p359, p175333⟩ (by decide +kernel)

theorem p20783934671 : Nat.Prime 20783934671 :=
  certified 20783934671 11 35 [2, 5, 10369, 200443]
    ⟨p2, p5, p10369, p200443⟩ (by decide +kernel)

theorem p20785853689 : Nat.Prime 20785853689 :=
  certified 20785853689 7 35 [2, 2, 2, 3, 79, 10963003]
    ⟨p2, p2, p2, p3, p79, p10963003⟩ (by decide +kernel)

theorem p20794107791 : Nat.Prime 20794107791 :=
  certified 20794107791 7 35 [2, 5, 1429, 1455151]
    ⟨p2, p5, p1429, p1455151⟩ (by decide +kernel)

theorem p20794505201 : Nat.Prime 20794505201 :=
  certified 20794505201 11 35 [2, 2, 2, 2, 5, 5, 7, 103, 72103]
    ⟨p2, p2, p2, p2, p5, p5, p7, p103, p72103⟩ (by decide +kernel)

theorem p20795766949 : Nat.Prime 20795766949 :=
  certified 20795766949 2 35 [2, 2, 3, 3, 11, 29, 29, 41, 1523]
    ⟨p2, p2, p3, p3, p11, p29, p29, p41, p1523⟩ (by decide +kernel)

theorem p20805603529 : Nat.Prime 20805603529 :=
  certified 20805603529 11 35 [2, 2, 2, 3, 2087, 415381]
    ⟨p2, p2, p2, p3, p2087, p415381⟩ (by decide +kernel)

theorem p20808746039 : Nat.Prime 20808746039 :=
  certified 20808746039 7 35 [2, 127, 4951, 16547]
    ⟨p2, p127, p4951, p16547⟩ (by decide +kernel)

theorem p20811539509 : Nat.Prime 20811539509 :=
  certified 20811539509 2 35 [2, 2, 3, 113, 499, 30757]
    ⟨p2, p2, p3, p113, p499, p30757⟩ (by decide +kernel)

theorem p20814121439 : Nat.Prime 20814121439 :=
  certified 20814121439 11 35 [2, 11, 2939, 321911]
    ⟨p2, p11, p2939, p321911⟩ (by decide +kernel)

theorem p20822200961 : Nat.Prime 20822200961 :=
  certified 20822200961 3 35 [2, 2, 2, 2, 2, 2, 2, 5, 11, 41, 72139]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p11, p41, p72139⟩ (by decide +kernel)

theorem p20823204929 : Nat.Prime 20823204929 :=
  certified 20823204929 3 35 [2, 2, 2, 2, 2, 2, 23, 31, 456329]
    ⟨p2, p2, p2, p2, p2, p2, p23, p31, p456329⟩ (by decide +kernel)

theorem p20823624631 : Nat.Prime 20823624631 :=
  certified 20823624631 3 35 [2, 3, 3, 5, 149, 1552843]
    ⟨p2, p3, p3, p5, p149, p1552843⟩ (by decide +kernel)

theorem p20824501651 : Nat.Prime 20824501651 :=
  certified 20824501651 3 35 [2, 3, 5, 5, 8387, 16553]
    ⟨p2, p3, p5, p5, p8387, p16553⟩ (by decide +kernel)

theorem p20834324257 : Nat.Prime 20834324257 :=
  certified 20834324257 10 35 [2, 2, 2, 2, 2, 3, 31, 97, 72173]
    ⟨p2, p2, p2, p2, p2, p3, p31, p97, p72173⟩ (by decide +kernel)

theorem p20853381623 : Nat.Prime 20853381623 :=
  certified 20853381623 5 35 [2, 3407, 3060373]
    ⟨p2, p3407, p3060373⟩ (by decide +kernel)

theorem p20853958787 : Nat.Prime 20853958787 :=
  certified 20853958787 2 35 [2, 17, 467, 659, 1993]
    ⟨p2, p17, p467, p659, p1993⟩ (by decide +kernel)

theorem p20855114473 : Nat.Prime 20855114473 :=
  certified 20855114473 5 35 [2, 2, 2, 3, 283, 3070541]
    ⟨p2, p2, p2, p3, p283, p3070541⟩ (by decide +kernel)

theorem p20859158233 : Nat.Prime 20859158233 :=
  certified 20859158233 5 35 [2, 2, 2, 3, 3, 3, 3, 11, 31, 94399]
    ⟨p2, p2, p2, p3, p3, p3, p3, p11, p31, p94399⟩ (by decide +kernel)

theorem p20863792003 : Nat.Prime 20863792003 :=
  certified 20863792003 2 35 [2, 3, 1327, 2620421]
    ⟨p2, p3, p1327, p2620421⟩ (by decide +kernel)

theorem p20879382989 : Nat.Prime 20879382989 :=
  certified 20879382989 2 35 [2, 2, 1973, 2645639]
    ⟨p2, p2, p1973, p2645639⟩ (by decide +kernel)

theorem p20883428953 : Nat.Prime 20883428953 :=
  certified 20883428953 5 35 [2, 2, 2, 3, 24083, 36131]
    ⟨p2, p2, p2, p3, p24083, p36131⟩ (by decide +kernel)

theorem p20892100441 : Nat.Prime 20892100441 :=
  certified 20892100441 29 35 [2, 2, 2, 3, 5, 174100837]
    ⟨p2, p2, p2, p3, p5, p174100837⟩ (by decide +kernel)

theorem p20899011409 : Nat.Prime 20899011409 :=
  certified 20899011409 7 35 [2, 2, 2, 2, 3, 11, 1033, 38317]
    ⟨p2, p2, p2, p2, p3, p11, p1033, p38317⟩ (by decide +kernel)

theorem p20900195759 : Nat.Prime 20900195759 :=
  certified 20900195759 7 35 [2, 13, 803853683]
    ⟨p2, p13, p803853683⟩ (by decide +kernel)

theorem p20901790639 : Nat.Prime 20901790639 :=
  certified 20901790639 7 35 [2, 3, 3, 3, 3, 23, 5609713]
    ⟨p2, p3, p3, p3, p3, p23, p5609713⟩ (by decide +kernel)

theorem p20903409361 : Nat.Prime 20903409361 :=
  certified 20903409361 17 35 [2, 2, 2, 2, 3, 3, 5, 19, 139, 10993]
    ⟨p2, p2, p2, p2, p3, p3, p5, p19, p139, p10993⟩ (by decide +kernel)

theorem p20904243881 : Nat.Prime 20904243881 :=
  certified 20904243881 3 35 [2, 2, 2, 5, 13, 67, 83, 7229]
    ⟨p2, p2, p2, p5, p13, p67, p83, p7229⟩ (by decide +kernel)

theorem p20906814679 : Nat.Prime 20906814679 :=
  certified 20906814679 3 35 [2, 3, 27827, 125219]
    ⟨p2, p3, p27827, p125219⟩ (by decide +kernel)

theorem p20910751781 : Nat.Prime 20910751781 :=
  certified 20910751781 2 35 [2, 2, 5, 31, 691, 48809]
    ⟨p2, p2, p5, p31, p691, p48809⟩ (by decide +kernel)

theorem p20911039841 : Nat.Prime 20911039841 :=
  certified 20911039841 3 35 [2, 2, 2, 2, 2, 5, 4519, 28921]
    ⟨p2, p2, p2, p2, p2, p5, p4519, p28921⟩ (by decide +kernel)

theorem p20912341319 : Nat.Prime 20912341319 :=
  certified 20912341319 7 35 [2, 11, 37, 191, 134507]
    ⟨p2, p11, p37, p191, p134507⟩ (by decide +kernel)

theorem p20917547617 : Nat.Prime 20917547617 :=
  certified 20917547617 13 35 [2, 2, 2, 2, 2, 3, 7, 23, 131, 10331]
    ⟨p2, p2, p2, p2, p2, p3, p7, p23, p131, p10331⟩ (by decide +kernel)

theorem p20922320669 : Nat.Prime 20922320669 :=
  certified 20922320669 2 35 [2, 2, 19, 23, 331, 36161]
    ⟨p2, p2, p19, p23, p331, p36161⟩ (by decide +kernel)

theorem p20925361913 : Nat.Prime 20925361913 :=
  certified 20925361913 3 35 [2, 2, 2, 7, 13, 23, 587, 2129]
    ⟨p2, p2, p2, p7, p13, p23, p587, p2129⟩ (by decide +kernel)

theorem p20926226273 : Nat.Prime 20926226273 :=
  certified 20926226273 3 35 [2, 2, 2, 2, 2, 7, 9041, 10333]
    ⟨p2, p2, p2, p2, p2, p7, p9041, p10333⟩ (by decide +kernel)

theorem p20928540887 : Nat.Prime 20928540887 :=
  certified 20928540887 5 35 [2, 11, 951297313]
    ⟨p2, p11, p951297313⟩ (by decide +kernel)

theorem p20929697801 : Nat.Prime 20929697801 :=
  certified 20929697801 6 35 [2, 2, 2, 5, 5, 11, 61, 263, 593]
    ⟨p2, p2, p2, p5, p5, p11, p61, p263, p593⟩ (by decide +kernel)

theorem p20932447069 : Nat.Prime 20932447069 :=
  certified 20932447069 14 35 [2, 2, 3, 3, 13, 31, 359, 4019]
    ⟨p2, p2, p3, p3, p13, p31, p359, p4019⟩ (by decide +kernel)

theorem p20932701539 : Nat.Prime 20932701539 :=
  certified 20932701539 2 35 [2, 7, 11933, 125299]
    ⟨p2, p7, p11933, p125299⟩ (by decide +kernel)

theorem p20936685647 : Nat.Prime 20936685647 :=
  certified 20936685647 5 35 [2, 389, 26910907]
    ⟨p2, p389, p26910907⟩ (by decide +kernel)

theorem p20938379389 : Nat.Prime 20938379389 :=
  certified 20938379389 2 35 [2, 2, 3, 521, 3349069]
    ⟨p2, p2, p3, p521, p3349069⟩ (by decide +kernel)

theorem p20940694513 : Nat.Prime 20940694513 :=
  certified 20940694513 5 35 [2, 2, 2, 2, 3, 269, 269, 6029]
    ⟨p2, p2, p2, p2, p3, p269, p269, p6029⟩ (by decide +kernel)

theorem p20948136371 : Nat.Prime 20948136371 :=
  certified 20948136371 2 35 [2, 5, 7, 29, 1031, 10009]
    ⟨p2, p5, p7, p29, p1031, p10009⟩ (by decide +kernel)

theorem p20948794981 : Nat.Prime 20948794981 :=
  certified 20948794981 2 35 [2, 2, 3, 5, 31, 79, 142567]
    ⟨p2, p2, p3, p5, p31, p79, p142567⟩ (by decide +kernel)

theorem p20952851993 : Nat.Prime 20952851993 :=
  certified 20952851993 3 35 [2, 2, 2, 157, 461, 36187]
    ⟨p2, p2, p2, p157, p461, p36187⟩ (by decide +kernel)

theorem p20959221527 : Nat.Prime 20959221527 :=
  certified 20959221527 5 35 [2, 10479610763]
    ⟨p2, p10479610763⟩ (by decide +kernel)

theorem p20962068823 : Nat.Prime 20962068823 :=
  certified 20962068823 3 35 [2, 3, 3, 109, 10684031]
    ⟨p2, p3, p3, p109, p10684031⟩ (by decide +kernel)

theorem p20963935961 : Nat.Prime 20963935961 :=
  certified 20963935961 3 35 [2, 2, 2, 5, 11, 47645309]
    ⟨p2, p2, p2, p5, p11, p47645309⟩ (by decide +kernel)

theorem p20964433669 : Nat.Prime 20964433669 :=
  certified 20964433669 6 35 [2, 2, 3, 23, 373, 203641]
    ⟨p2, p2, p3, p23, p373, p203641⟩ (by decide +kernel)

theorem p20978180819 : Nat.Prime 20978180819 :=
  certified 20978180819 2 35 [2, 7, 21011, 71317]
    ⟨p2, p7, p21011, p71317⟩ (by decide +kernel)

theorem p20981865503 : Nat.Prime 20981865503 :=
  certified 20981865503 5 35 [2, 13, 37, 2347, 9293]
    ⟨p2, p13, p37, p2347, p9293⟩ (by decide +kernel)

theorem p20985861493 : Nat.Prime 20985861493 :=
  certified 20985861493 5 35 [2, 2, 3, 3, 149, 421, 9293]
    ⟨p2, p2, p3, p3, p149, p421, p9293⟩ (by decide +kernel)

theorem p20994668771 : Nat.Prime 20994668771 :=
  certified 20994668771 2 35 [2, 5, 14783, 142019]
    ⟨p2, p5, p14783, p142019⟩ (by decide +kernel)

theorem p20994924637 : Nat.Prime 20994924637 :=
  certified 20994924637 6 35 [2, 2, 3, 3, 7, 151, 551743]
    ⟨p2, p2, p3, p3, p7, p151, p551743⟩ (by decide +kernel)

theorem p21004660549 : Nat.Prime 21004660549 :=
  certified 21004660549 2 35 [2, 2, 3, 3, 73, 2371, 3371]
    ⟨p2, p2, p3, p3, p73, p2371, p3371⟩ (by decide +kernel)

theorem p21004994749 : Nat.Prime 21004994749 :=
  certified 21004994749 2 35 [2, 2, 3, 1750416229]
    ⟨p2, p2, p3, p1750416229⟩ (by decide +kernel)

theorem p21005470573 : Nat.Prime 21005470573 :=
  certified 21005470573 2 35 [2, 2, 3, 17, 419, 245747]
    ⟨p2, p2, p3, p17, p419, p245747⟩ (by decide +kernel)

theorem p21006252601 : Nat.Prime 21006252601 :=
  certified 21006252601 14 35 [2, 2, 2, 3, 5, 5, 103, 339907]
    ⟨p2, p2, p2, p3, p5, p5, p103, p339907⟩ (by decide +kernel)

theorem p21007893311 : Nat.Prime 21007893311 :=
  certified 21007893311 11 35 [2, 5, 17, 313, 394811]
    ⟨p2, p5, p17, p313, p394811⟩ (by decide +kernel)

theorem p21015431069 : Nat.Prime 21015431069 :=
  certified 21015431069 2 35 [2, 2, 7681, 684007]
    ⟨p2, p2, p7681, p684007⟩ (by decide +kernel)

theorem p21021085177 : Nat.Prime 21021085177 :=
  certified 21021085177 10 35 [2, 2, 2, 3, 7, 13, 19, 587, 863]
    ⟨p2, p2, p2, p3, p7, p13, p19, p587, p863⟩ (by decide +kernel)

theorem p21024357503 : Nat.Prime 21024357503 :=
  certified 21024357503 5 35 [2, 233, 6229, 7243]
    ⟨p2, p233, p6229, p7243⟩ (by decide +kernel)

theorem p21031035853 : Nat.Prime 21031035853 :=
  certified 21031035853 5 35 [2, 2, 3, 17, 9643, 10691]
    ⟨p2, p2, p3, p17, p9643, p10691⟩ (by decide +kernel)

theorem p21031090363 : Nat.Prime 21031090363 :=
  certified 21031090363 2 35 [2, 3, 3, 13063, 89443]
    ⟨p2, p3, p3, p13063, p89443⟩ (by decide +kernel)

theorem p21037471837 : Nat.Prime 21037471837 :=
  certified 21037471837 2 35 [2, 2, 3, 1303, 1345451]
    ⟨p2, p2, p3, p1303, p1345451⟩ (by decide +kernel)

theorem p21040872793 : Nat.Prime 21040872793 :=
  certified 21040872793 5 35 [2, 2, 2, 3, 31, 3967, 7129]
    ⟨p2, p2, p2, p3, p31, p3967, p7129⟩ (by decide +kernel)

theorem p21045014539 : Nat.Prime 21045014539 :=
  certified 21045014539 2 35 [2, 3, 53, 7243, 9137]
    ⟨p2, p3, p53, p7243, p9137⟩ (by decide +kernel)

theorem p21051398273 : Nat.Prime 21051398273 :=
  certified 21051398273 3 35 [2, 2, 2, 2, 2, 2, 2, 2267, 72547]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2267, p72547⟩ (by decide +kernel)

theorem p21053551117 : Nat.Prime 21053551117 :=
  certified 21053551117 17 35 [2, 2, 3, 13, 179, 753959]
    ⟨p2, p2, p3, p13, p179, p753959⟩ (by decide +kernel)

theorem p21056621497 : Nat.Prime 21056621497 :=
  certified 21056621497 10 35 [2, 2, 2, 3, 43, 941, 21683]
    ⟨p2, p2, p2, p3, p43, p941, p21683⟩ (by decide +kernel)

theorem p21063587687 : Nat.Prime 21063587687 :=
  certified 21063587687 5 35 [2, 443, 563, 42227]
    ⟨p2, p443, p563, p42227⟩ (by decide +kernel)

theorem p21067270643 : Nat.Prime 21067270643 :=
  certified 21067270643 2 35 [2, 11, 19, 50400169]
    ⟨p2, p11, p19, p50400169⟩ (by decide +kernel)

theorem p21087984893 : Nat.Prime 21087984893 :=
  certified 21087984893 2 35 [2, 2, 13, 241, 643, 2617]
    ⟨p2, p2, p13, p241, p643, p2617⟩ (by decide +kernel)

theorem p21088557949 : Nat.Prime 21088557949 :=
  certified 21088557949 6 35 [2, 2, 3, 311, 569, 9931]
    ⟨p2, p2, p3, p311, p569, p9931⟩ (by decide +kernel)

theorem p21098433913 : Nat.Prime 21098433913 :=
  certified 21098433913 10 35 [2, 2, 2, 3, 11243, 78191]
    ⟨p2, p2, p2, p3, p11243, p78191⟩ (by decide +kernel)

theorem p21100177003 : Nat.Prime 21100177003 :=
  certified 21100177003 2 35 [2, 3, 127, 659, 42019]
    ⟨p2, p3, p127, p659, p42019⟩ (by decide +kernel)

theorem p21102501193 : Nat.Prime 21102501193 :=
  certified 21102501193 5 35 [2, 2, 2, 3, 733, 1199551]
    ⟨p2, p2, p2, p3, p733, p1199551⟩ (by decide +kernel)

theorem p21107522171 : Nat.Prime 21107522171 :=
  certified 21107522171 2 35 [2, 5, 7, 1213, 248587]
    ⟨p2, p5, p7, p1213, p248587⟩ (by decide +kernel)

theorem p21110160263 : Nat.Prime 21110160263 :=
  certified 21110160263 10 35 [2, 47, 224576173]
    ⟨p2, p47, p224576173⟩ (by decide +kernel)

theorem p21114271441 : Nat.Prime 21114271441 :=
  certified 21114271441 22 35 [2, 2, 2, 2, 3, 3, 5, 53, 553309]
    ⟨p2, p2, p2, p2, p3, p3, p5, p53, p553309⟩ (by decide +kernel)

theorem p21122985047 : Nat.Prime 21122985047 :=
  certified 21122985047 5 35 [2, 797, 1021, 12979]
    ⟨p2, p797, p1021, p12979⟩ (by decide +kernel)

theorem p21133555517 : Nat.Prime 21133555517 :=
  certified 21133555517 2 35 [2, 2, 11971, 441349]
    ⟨p2, p2, p11971, p441349⟩ (by decide +kernel)

theorem p21134475367 : Nat.Prime 21134475367 :=
  certified 21134475367 5 35 [2, 3, 13411, 262651]
    ⟨p2, p3, p13411, p262651⟩ (by decide +kernel)

theorem p21134507347 : Nat.Prime 21134507347 :=
  certified 21134507347 2 35 [2, 3, 3, 359, 3270583]
    ⟨p2, p3, p3, p359, p3270583⟩ (by decide +kernel)

theorem p21138542861 : Nat.Prime 21138542861 :=
  certified 21138542861 3 35 [2, 2, 5, 43, 2903, 8467]
    ⟨p2, p2, p5, p43, p2903, p8467⟩ (by decide +kernel)

theorem p21140869193 : Nat.Prime 21140869193 :=
  certified 21140869193 3 35 [2, 2, 2, 163, 223, 72701]
    ⟨p2, p2, p2, p163, p223, p72701⟩ (by decide +kernel)

theorem p21142799351 : Nat.Prime 21142799351 :=
  certified 21142799351 7 35 [2, 5, 5, 4211, 100417]
    ⟨p2, p5, p5, p4211, p100417⟩ (by decide +kernel)

theorem p21144213499 : Nat.Prime 21144213499 :=
  certified 21144213499 2 35 [2, 3, 19, 2551, 72707]
    ⟨p2, p3, p19, p2551, p72707⟩ (by decide +kernel)

theorem p21146103863 : Nat.Prime 21146103863 :=
  certified 21146103863 5 35 [2, 13, 1367, 594961]
    ⟨p2, p13, p1367, p594961⟩ (by decide +kernel)

theorem p21155989703 : Nat.Prime 21155989703 :=
  certified 21155989703 5 35 [2, 79, 1063, 125963]
    ⟨p2, p79, p1063, p125963⟩ (by decide +kernel)

theorem p21159484201 : Nat.Prime 21159484201 :=
  certified 21159484201 13 35 [2, 2, 2, 3, 3, 3, 3, 5, 5, 449, 2909]
    ⟨p2, p2, p2, p3, p3, p3, p3, p5, p5, p449, p2909⟩ (by decide +kernel)

theorem p21170540977 : Nat.Prime 21170540977 :=
  certified 21170540977 7 35 [2, 2, 2, 2, 3, 13, 1399, 24251]
    ⟨p2, p2, p2, p2, p3, p13, p1399, p24251⟩ (by decide +kernel)

theorem p21173451109 : Nat.Prime 21173451109 :=
  certified 21173451109 7 35 [2, 2, 3, 17, 103791427]
    ⟨p2, p2, p3, p17, p103791427⟩ (by decide +kernel)

theorem p21174033161 : Nat.Prime 21174033161 :=
  certified 21174033161 3 35 [2, 2, 2, 5, 7, 5197, 14551]
    ⟨p2, p2, p2, p5, p7, p5197, p14551⟩ (by decide +kernel)

theorem p21182764829 : Nat.Prime 21182764829 :=
  certified 21182764829 2 35 [2, 2, 47, 109, 797, 1297]
    ⟨p2, p2, p47, p109, p797, p1297⟩ (by decide +kernel)

theorem p21184511389 : Nat.Prime 21184511389 :=
  certified 21184511389 6 35 [2, 2, 3, 79, 22346531]
    ⟨p2, p2, p3, p79, p22346531⟩ (by decide +kernel)

theorem p21185998871 : Nat.Prime 21185998871 :=
  certified 21185998871 11 35 [2, 5, 251, 8440637]
    ⟨p2, p5, p251, p8440637⟩ (by decide +kernel)

theorem p21196156901 : Nat.Prime 21196156901 :=
  certified 21196156901 2 35 [2, 2, 5, 5, 151, 929, 1511]
    ⟨p2, p2, p5, p5, p151, p929, p1511⟩ (by decide +kernel)

theorem p21205023971 : Nat.Prime 21205023971 :=
  certified 21205023971 2 35 [2, 5, 13, 163115569]
    ⟨p2, p5, p13, p163115569⟩ (by decide +kernel)

theorem p21207646099 : Nat.Prime 21207646099 :=
  certified 21207646099 2 35 [2, 3, 3, 3, 17, 53, 401, 1087]
    ⟨p2, p3, p3, p3, p17, p53, p401, p1087⟩ (by decide +kernel)

theorem p21211883447 : Nat.Prime 21211883447 :=
  certified 21211883447 5 35 [2, 13, 23, 1103, 32159]
    ⟨p2, p13, p23, p1103, p32159⟩ (by decide +kernel)

theorem p21216852763 : Nat.Prime 21216852763 :=
  certified 21216852763 2 35 [2, 3, 7, 823, 613807]
    ⟨p2, p3, p7, p823, p613807⟩ (by decide +kernel)

theorem p21222953749 : Nat.Prime 21222953749 :=
  certified 21222953749 10 35 [2, 2, 3, 3, 3, 17, 1013, 11411]
    ⟨p2, p2, p3, p3, p3, p17, p1013, p11411⟩ (by decide +kernel)

theorem p21224701961 : Nat.Prime 21224701961 :=
  certified 21224701961 12 35 [2, 2, 2, 5, 7, 11, 11, 17, 43, 857]
    ⟨p2, p2, p2, p5, p7, p11, p11, p17, p43, p857⟩ (by decide +kernel)

theorem p21229364197 : Nat.Prime 21229364197 :=
  certified 21229364197 2 35 [2, 2, 3, 3, 3, 3, 103, 127, 5009]
    ⟨p2, p2, p3, p3, p3, p3, p103, p127, p5009⟩ (by decide +kernel)

theorem p21234689279 : Nat.Prime 21234689279 :=
  certified 21234689279 11 35 [2, 11, 965213149]
    ⟨p2, p11, p965213149⟩ (by decide +kernel)

theorem p21235014527 : Nat.Prime 21235014527 :=
  certified 21235014527 5 35 [2, 11, 193, 1013, 4937]
    ⟨p2, p11, p193, p1013, p4937⟩ (by decide +kernel)

theorem p21236795669 : Nat.Prime 21236795669 :=
  certified 21236795669 2 35 [2, 2, 11, 11, 643, 68239]
    ⟨p2, p2, p11, p11, p643, p68239⟩ (by decide +kernel)

theorem p21239826973 : Nat.Prime 21239826973 :=
  certified 21239826973 5 35 [2, 2, 3, 7, 13, 347, 56053]
    ⟨p2, p2, p3, p7, p13, p347, p56053⟩ (by decide +kernel)

theorem p21243936997 : Nat.Prime 21243936997 :=
  certified 21243936997 2 35 [2, 2, 3, 3, 590109361]
    ⟨p2, p2, p3, p3, p590109361⟩ (by decide +kernel)

theorem p21245101453 : Nat.Prime 21245101453 :=
  certified 21245101453 2 35 [2, 2, 3, 3, 590141707]
    ⟨p2, p2, p3, p3, p590141707⟩ (by decide +kernel)

theorem p21250187851 : Nat.Prime 21250187851 :=
  certified 21250187851 2 35 [2, 3, 5, 5, 17, 8333407]
    ⟨p2, p3, p5, p5, p17, p8333407⟩ (by decide +kernel)

theorem p21263739127 : Nat.Prime 21263739127 :=
  certified 21263739127 5 35 [2, 3, 7, 1871, 270593]
    ⟨p2, p3, p7, p1871, p270593⟩ (by decide +kernel)

theorem p21280682617 : Nat.Prime 21280682617 :=
  certified 21280682617 7 35 [2, 2, 2, 3, 12157, 72937]
    ⟨p2, p2, p2, p3, p12157, p72937⟩ (by decide +kernel)

theorem p21289898327 : Nat.Prime 21289898327 :=
  certified 21289898327 5 35 [2, 103, 349, 296129]
    ⟨p2, p103, p349, p296129⟩ (by decide +kernel)

theorem p21296440469 : Nat.Prime 21296440469 :=
  certified 21296440469 2 35 [2, 2, 5324110117]
    ⟨p2, p2, p5324110117⟩ (by decide +kernel)

theorem p21298612981 : Nat.Prime 21298612981 :=
  certified 21298612981 2 35 [2, 2, 3, 5, 2687, 132109]
    ⟨p2, p2, p3, p5, p2687, p132109⟩ (by decide +kernel)

theorem p21305197357 : Nat.Prime 21305197357 :=
  certified 21305197357 2 35 [2, 2, 3, 28123, 63131]
    ⟨p2, p2, p3, p28123, p63131⟩ (by decide +kernel)

theorem p21306364993 : Nat.Prime 21306364993 :=
  certified 21306364993 5 35 [2, 2, 2, 2, 2, 2, 3, 3, 11, 61, 55127]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p11, p61, p55127⟩ (by decide +kernel)

theorem p21312347237 : Nat.Prime 21312347237 :=
  certified 21312347237 2 35 [2, 2, 331, 16096939]
    ⟨p2, p2, p331, p16096939⟩ (by decide +kernel)

theorem p21316375733 : Nat.Prime 21316375733 :=
  certified 21316375733 2 35 [2, 2, 83, 64205951]
    ⟨p2, p2, p83, p64205951⟩ (by decide +kernel)

theorem p21322711909 : Nat.Prime 21322711909 :=
  certified 21322711909 13 35 [2, 2, 3, 3, 857, 691129]
    ⟨p2, p2, p3, p3, p857, p691129⟩ (by decide +kernel)

theorem p21327817421 : Nat.Prime 21327817421 :=
  certified 21327817421 2 35 [2, 2, 5, 7, 7, 13, 29, 57727]
    ⟨p2, p2, p5, p7, p7, p13, p29, p57727⟩ (by decide +kernel)

theorem p21329592289 : Nat.Prime 21329592289 :=
  certified 21329592289 7 35 [2, 2, 2, 2, 2, 3, 97, 107, 21407]
    ⟨p2, p2, p2, p2, p2, p3, p97, p107, p21407⟩ (by decide +kernel)

theorem p21333231461 : Nat.Prime 21333231461 :=
  certified 21333231461 3 35 [2, 2, 5, 28439, 37507]
    ⟨p2, p2, p5, p28439, p37507⟩ (by decide +kernel)

theorem p21333353309 : Nat.Prime 21333353309 :=
  certified 21333353309 2 35 [2, 2, 7349, 725723]
    ⟨p2, p2, p7349, p725723⟩ (by decide +kernel)

theorem p21334399949 : Nat.Prime 21334399949 :=
  certified 21334399949 2 35 [2, 2, 37, 43, 587, 5711]
    ⟨p2, p2, p37, p43, p587, p5711⟩ (by decide +kernel)

theorem p21338803247 : Nat.Prime 21338803247 :=
  certified 21338803247 5 35 [2, 853, 12508091]
    ⟨p2, p853, p12508091⟩ (by decide +kernel)

theorem p21343164209 : Nat.Prime 21343164209 :=
  certified 21343164209 3 35 [2, 2, 2, 2, 19, 31, 31, 43, 1699]
    ⟨p2, p2, p2, p2, p19, p31, p31, p43, p1699⟩ (by decide +kernel)

theorem p21348808031 : Nat.Prime 21348808031 :=
  certified 21348808031 19 35 [2, 5, 11, 11, 977, 18059]
    ⟨p2, p5, p11, p11, p977, p18059⟩ (by decide +kernel)

theorem p21350177687 : Nat.Prime 21350177687 :=
  certified 21350177687 5 35 [2, 827, 12908209]
    ⟨p2, p827, p12908209⟩ (by decide +kernel)

theorem p21355044869 : Nat.Prime 21355044869 :=
  certified 21355044869 2 35 [2, 2, 25409, 210113]
    ⟨p2, p2, p25409, p210113⟩ (by decide +kernel)

theorem p21355492027 : Nat.Prime 21355492027 :=
  certified 21355492027 2 35 [2, 3, 11, 7691, 42071]
    ⟨p2, p3, p11, p7691, p42071⟩ (by decide +kernel)

theorem p21356087707 : Nat.Prime 21356087707 :=
  certified 21356087707 2 35 [2, 3, 3, 13807, 85931]
    ⟨p2, p3, p3, p13807, p85931⟩ (by decide +kernel)

theorem p21356558603 : Nat.Prime 21356558603 :=
  certified 21356558603 2 35 [2, 67, 1187, 134269]
    ⟨p2, p67, p1187, p134269⟩ (by decide +kernel)

theorem p21357833267 : Nat.Prime 21357833267 :=
  certified 21357833267 2 35 [2, 7, 11, 59, 2350631]
    ⟨p2, p7, p11, p59, p2350631⟩ (by decide +kernel)

theorem p21366545909 : Nat.Prime 21366545909 :=
  certified 21366545909 2 35 [2, 2, 5341636477]
    ⟨p2, p2, p5341636477⟩ (by decide +kernel)

theorem p21371808041 : Nat.Prime 21371808041 :=
  certified 21371808041 3 35 [2, 2, 2, 5, 11, 47, 311, 3323]
    ⟨p2, p2, p2, p5, p11, p47, p311, p3323⟩ (by decide +kernel)

theorem p21375317189 : Nat.Prime 21375317189 :=
  certified 21375317189 2 35 [2, 2, 17791, 300367]
    ⟨p2, p2, p17791, p300367⟩ (by decide +kernel)

theorem p21376447067 : Nat.Prime 21376447067 :=
  certified 21376447067 2 35 [2, 13, 23, 73, 489679]
    ⟨p2, p13, p23, p73, p489679⟩ (by decide +kernel)

theorem p21377278297 : Nat.Prime 21377278297 :=
  certified 21377278297 5 35 [2, 2, 2, 3, 3, 3, 3, 11, 1103, 2719]
    ⟨p2, p2, p2, p3, p3, p3, p3, p11, p1103, p2719⟩ (by decide +kernel)

theorem p21377630723 : Nat.Prime 21377630723 :=
  certified 21377630723 2 35 [2, 7, 7, 7, 89, 337, 1039]
    ⟨p2, p7, p7, p7, p89, p337, p1039⟩ (by decide +kernel)

theorem p21380580829 : Nat.Prime 21380580829 :=
  certified 21380580829 2 35 [2, 2, 3, 3, 3, 3, 2213, 29819]
    ⟨p2, p2, p3, p3, p3, p3, p2213, p29819⟩ (by decide +kernel)

theorem p21383895347 : Nat.Prime 21383895347 :=
  certified 21383895347 2 35 [2, 11, 163, 1583, 3767]
    ⟨p2, p11, p163, p1583, p3767⟩ (by decide +kernel)

theorem p21385845043 : Nat.Prime 21385845043 :=
  certified 21385845043 2 35 [2, 3, 199, 1997, 8969]
    ⟨p2, p3, p199, p1997, p8969⟩ (by decide +kernel)

theorem p21388769993 : Nat.Prime 21388769993 :=
  certified 21388769993 3 35 [2, 2, 2, 83, 881, 36563]
    ⟨p2, p2, p2, p83, p881, p36563⟩ (by decide +kernel)

theorem p21395790349 : Nat.Prime 21395790349 :=
  certified 21395790349 2 35 [2, 2, 3, 37, 48188717]
    ⟨p2, p2, p3, p37, p48188717⟩ (by decide +kernel)

theorem p21395804879 : Nat.Prime 21395804879 :=
  certified 21395804879 17 35 [2, 7, 23, 89, 113, 6607]
    ⟨p2, p7, p23, p89, p113, p6607⟩ (by decide +kernel)

theorem p21396690673 : Nat.Prime 21396690673 :=
  certified 21396690673 5 35 [2, 2, 2, 2, 3, 7, 63680627]
    ⟨p2, p2, p2, p2, p3, p7, p63680627⟩ (by decide +kernel)

theorem p21402811223 : Nat.Prime 21402811223 :=
  certified 21402811223 10 35 [2, 13, 101, 1289, 6323]
    ⟨p2, p13, p101, p1289, p6323⟩ (by decide +kernel)

theorem p21403397233 : Nat.Prime 21403397233 :=
  certified 21403397233 10 35 [2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 43, 18289]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p3, p7, p43, p18289⟩ (by decide +kernel)

theorem p21408664469 : Nat.Prime 21408664469 :=
  certified 21408664469 3 35 [2, 2, 17, 41, 7678861]
    ⟨p2, p2, p17, p41, p7678861⟩ (by decide +kernel)

theorem p21417444397 : Nat.Prime 21417444397 :=
  certified 21417444397 2 35 [2, 2, 3, 3, 594929011]
    ⟨p2, p2, p3, p3, p594929011⟩ (by decide +kernel)

theorem p21420810517 : Nat.Prime 21420810517 :=
  certified 21420810517 2 35 [2, 2, 3, 7, 5227, 48787]
    ⟨p2, p2, p3, p7, p5227, p48787⟩ (by decide +kernel)

theorem p21427396993 : Nat.Prime 21427396993 :=
  certified 21427396993 5 35 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 2287, 2711]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p2287, p2711⟩ (by decide +kernel)

theorem p21428019143 : Nat.Prime 21428019143 :=
  certified 21428019143 5 35 [2, 601, 17826971]
    ⟨p2, p601, p17826971⟩ (by decide +kernel)

theorem p21435009647 : Nat.Prime 21435009647 :=
  certified 21435009647 5 35 [2, 1523, 7037101]
    ⟨p2, p1523, p7037101⟩ (by decide +kernel)

theorem p21439694917 : Nat.Prime 21439694917 :=
  certified 21439694917 5 35 [2, 2, 3, 3, 1543, 385967]
    ⟨p2, p2, p3, p3, p1543, p385967⟩ (by decide +kernel)

theorem p21440357249 : Nat.Prime 21440357249 :=
  certified 21440357249 3 35 [2, 2, 2, 2, 2, 2, 2, 167502791]
    ⟨p2, p2, p2, p2, p2, p2, p2, p167502791⟩ (by decide +kernel)

theorem p21465712799 : Nat.Prime 21465712799 :=
  certified 21465712799 11 35 [2, 3119, 3441121]
    ⟨p2, p3119, p3441121⟩ (by decide +kernel)

theorem p21467817307 : Nat.Prime 21467817307 :=
  certified 21467817307 2 35 [2, 3, 3, 13, 359, 255551]
    ⟨p2, p3, p3, p13, p359, p255551⟩ (by decide +kernel)

theorem p21470161667 : Nat.Prime 21470161667 :=
  certified 21470161667 2 35 [2, 102433, 104801]
    ⟨p2, p102433, p104801⟩ (by decide +kernel)

theorem p21471894679 : Nat.Prime 21471894679 :=
  certified 21471894679 3 35 [2, 3, 13, 151, 1823051]
    ⟨p2, p3, p13, p151, p1823051⟩ (by decide +kernel)

theorem p21473678509 : Nat.Prime 21473678509 :=
  certified 21473678509 2 35 [2, 2, 3, 23, 77803183]
    ⟨p2, p2, p3, p23, p77803183⟩ (by decide +kernel)

theorem p21474948739 : Nat.Prime 21474948739 :=
  certified 21474948739 2 35 [2, 3, 59, 239, 253823]
    ⟨p2, p3, p59, p239, p253823⟩ (by decide +kernel)

theorem p21480709891 : Nat.Prime 21480709891 :=
  certified 21480709891 7 35 [2, 3, 5, 17, 42119039]
    ⟨p2, p3, p5, p17, p42119039⟩ (by decide +kernel)

theorem p21490560643 : Nat.Prime 21490560643 :=
  certified 21490560643 2 35 [2, 3, 17, 179, 887, 1327]
    ⟨p2, p3, p17, p179, p887, p1327⟩ (by decide +kernel)

theorem p21492438937 : Nat.Prime 21492438937 :=
  certified 21492438937 5 35 [2, 2, 2, 3, 29, 37, 834593]
    ⟨p2, p2, p2, p3, p29, p37, p834593⟩ (by decide +kernel)

theorem p21496544249 : Nat.Prime 21496544249 :=
  certified 21496544249 3 35 [2, 2, 2, 67, 157, 467, 547]
    ⟨p2, p2, p2, p67, p157, p467, p547⟩ (by decide +kernel)

theorem p21501715307 : Nat.Prime 21501715307 :=
  certified 21501715307 2 35 [2, 10750857653]
    ⟨p2, p10750857653⟩ (by decide +kernel)

theorem p21515315749 : Nat.Prime 21515315749 :=
  certified 21515315749 6 35 [2, 2, 3, 883, 2030513]
    ⟨p2, p2, p3, p883, p2030513⟩ (by decide +kernel)

theorem p21517082413 : Nat.Prime 21517082413 :=
  certified 21517082413 2 35 [2, 2, 3, 7, 4729, 54167]
    ⟨p2, p2, p3, p7, p4729, p54167⟩ (by decide +kernel)

theorem p21534192751 : Nat.Prime 21534192751 :=
  certified 21534192751 3 35 [2, 3, 5, 5, 5, 7, 23, 139, 1283]
    ⟨p2, p3, p5, p5, p5, p7, p23, p139, p1283⟩ (by decide +kernel)

theorem p21534216373 : Nat.Prime 21534216373 :=
  certified 21534216373 6 35 [2, 2, 3, 3, 15643, 38239]
    ⟨p2, p2, p3, p3, p15643, p38239⟩ (by decide +kernel)

theorem p21535268779 : Nat.Prime 21535268779 :=
  certified 21535268779 2 35 [2, 3, 3, 41, 53, 550577]
    ⟨p2, p3, p3, p41, p53, p550577⟩ (by decide +kernel)

theorem p21540552277 : Nat.Prime 21540552277 :=
  certified 21540552277 2 35 [2, 2, 3, 1795046023]
    ⟨p2, p2, p3, p1795046023⟩ (by decide +kernel)

theorem p21541199483 : Nat.Prime 21541199483 :=
  certified 21541199483 2 35 [2, 11, 11, 11, 8092111]
    ⟨p2, p11, p11, p11, p8092111⟩ (by decide +kernel)

theorem p21541624561 : Nat.Prime 21541624561 :=
  certified 21541624561 13 35 [2, 2, 2, 2, 3, 3, 5, 29, 541, 1907]
    ⟨p2, p2, p2, p2, p3, p3, p5, p29, p541, p1907⟩ (by decide +kernel)

theorem p21543487703 : Nat.Prime 21543487703 :=
  certified 21543487703 5 35 [2, 11, 979249441]
    ⟨p2, p11, p979249441⟩ (by decide +kernel)

theorem p21564628739 : Nat.Prime 21564628739 :=
  certified 21564628739 2 35 [2, 59, 3559, 51349]
    ⟨p2, p59, p3559, p51349⟩ (by decide +kernel)

theorem p21566978227 : Nat.Prime 21566978227 :=
  certified 21566978227 2 35 [2, 3, 3, 17, 70480321]
    ⟨p2, p3, p3, p17, p70480321⟩ (by decide +kernel)

theorem p21576965869 : Nat.Prime 21576965869 :=
  certified 21576965869 2 35 [2, 2, 3, 3, 3, 11821, 16901]
    ⟨p2, p2, p3, p3, p3, p11821, p16901⟩ (by decide +kernel)

theorem p21577553447 : Nat.Prime 21577553447 :=
  certified 21577553447 5 35 [2, 107, 100829689]
    ⟨p2, p107, p100829689⟩ (by decide +kernel)

theorem p21578711419 : Nat.Prime 21578711419 :=
  certified 21578711419 3 35 [2, 3, 3, 3, 11, 11, 3302527]
    ⟨p2, p3, p3, p3, p11, p11, p3302527⟩ (by decide +kernel)

theorem p21584604869 : Nat.Prime 21584604869 :=
  certified 21584604869 2 35 [2, 2, 1429, 3776173]
    ⟨p2, p2, p1429, p3776173⟩ (by decide +kernel)

theorem p21590849309 : Nat.Prime 21590849309 :=
  certified 21590849309 2 35 [2, 2, 7, 18367, 41983]
    ⟨p2, p2, p7, p18367, p41983⟩ (by decide +kernel)

theorem p21605178143 : Nat.Prime 21605178143 :=
  certified 21605178143 5 35 [2, 83399, 129529]
    ⟨p2, p83399, p129529⟩ (by decide +kernel)

theorem p21605384321 : Nat.Prime 21605384321 :=
  certified 21605384321 3 35 [2, 2, 2, 2, 2, 2, 2, 5, 13, 17, 152753]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p13, p17, p152753⟩ (by decide +kernel)

theorem p21609005321 : Nat.Prime 21609005321 :=
  certified 21609005321 3 35 [2, 2, 2, 5, 7, 17, 467, 9721]
    ⟨p2, p2, p2, p5, p7, p17, p467, p9721⟩ (by decide +kernel)

theorem p21618114941 : Nat.Prime 21618114941 :=
  certified 21618114941 2 35 [2, 2, 5, 17, 63582691]
    ⟨p2, p2, p5, p17, p63582691⟩ (by decide +kernel)

theorem p21620549239 : Nat.Prime 21620549239 :=
  certified 21620549239 6 35 [2, 3, 17, 71, 211, 14149]
    ⟨p2, p3, p17, p71, p211, p14149⟩ (by decide +kernel)

theorem p21622820201 : Nat.Prime 21622820201 :=
  certified 21622820201 3 35 [2, 2, 2, 5, 5, 17, 173, 36761]
    ⟨p2, p2, p2, p5, p5, p17, p173, p36761⟩ (by decide +kernel)

theorem p21626967133 : Nat.Prime 21626967133 :=
  certified 21626967133 5 35 [2, 2, 3, 3, 19, 43, 735311]
    ⟨p2, p2, p3, p3, p19, p43, p735311⟩ (by decide +kernel)

theorem p21630118441 : Nat.Prime 21630118441 :=
  certified 21630118441 17 35 [2, 2, 2, 3, 5, 7, 2857, 9013]
    ⟨p2, p2, p2, p3, p5, p7, p2857, p9013⟩ (by decide +kernel)

theorem p21630467149 : Nat.Prime 21630467149 :=
  certified 21630467149 2 35 [2, 2, 3, 5801, 310729]
    ⟨p2, p2, p3, p5801, p310729⟩ (by decide +kernel)

theorem p21633408877 : Nat.Prime 21633408877 :=
  certified 21633408877 5 35 [2, 2, 3, 43, 181, 231631]
    ⟨p2, p2, p3, p43, p181, p231631⟩ (by decide +kernel)

theorem p21635173877 : Nat.Prime 21635173877 :=
  certified 21635173877 2 35 [2, 2, 739, 7319071]
    ⟨p2, p2, p739, p7319071⟩ (by decide +kernel)

theorem p21635296307 : Nat.Prime 21635296307 :=
  certified 21635296307 2 35 [2, 13, 37, 73, 308081]
    ⟨p2, p13, p37, p73, p308081⟩ (by decide +kernel)

theorem p21636109283 : Nat.Prime 21636109283 :=
  certified 21636109283 2 35 [2, 307, 35237963]
    ⟨p2, p307, p35237963⟩ (by decide +kernel)

theorem p21637527407 : Nat.Prime 21637527407 :=
  certified 21637527407 5 35 [2, 11, 37, 26581729]
    ⟨p2, p11, p37, p26581729⟩ (by decide +kernel)

theorem p21649885319 : Nat.Prime 21649885319 :=
  certified 21649885319 17 35 [2, 97, 8831, 12637]
    ⟨p2, p97, p8831, p12637⟩ (by decide +kernel)

theorem p21650503309 : Nat.Prime 21650503309 :=
  certified 21650503309 10 35 [2, 2, 3, 7, 127, 1051, 1931]
    ⟨p2, p2, p3, p7, p127, p1051, p1931⟩ (by decide +kernel)

theorem p21656948491 : Nat.Prime 21656948491 :=
  certified 21656948491 2 35 [2, 3, 3, 5, 4643, 51827]
    ⟨p2, p3, p3, p5, p4643, p51827⟩ (by decide +kernel)

theorem p21669361093 : Nat.Prime 21669361093 :=
  certified 21669361093 2 35 [2, 2, 3, 3, 29, 47, 441619]
    ⟨p2, p2, p3, p3, p29, p47, p441619⟩ (by decide +kernel)

theorem p21676378433 : Nat.Prime 21676378433 :=
  certified 21676378433 3 35 [2, 2, 2, 2, 2, 2, 43, 107, 73613]
    ⟨p2, p2, p2, p2, p2, p2, p43, p107, p73613⟩ (by decide +kernel)

theorem p21679143989 : Nat.Prime 21679143989 :=
  certified 21679143989 2 35 [2, 2, 17, 3209, 99349]
    ⟨p2, p2, p17, p3209, p99349⟩ (by decide +kernel)

theorem p21692350067 : Nat.Prime 21692350067 :=
  certified 21692350067 2 35 [2, 4759, 2279087]
    ⟨p2, p4759, p2279087⟩ (by decide +kernel)

theorem p21696995393 : Nat.Prime 21696995393 :=
  certified 21696995393 3 35 [2, 2, 2, 2, 2, 2, 4603, 73651]
    ⟨p2, p2, p2, p2, p2, p2, p4603, p73651⟩ (by decide +kernel)

theorem p21709370261 : Nat.Prime 21709370261 :=
  certified 21709370261 3 35 [2, 2, 5, 17, 101, 632189]
    ⟨p2, p2, p5, p17, p101, p632189⟩ (by decide +kernel)

theorem p21711138389 : Nat.Prime 21711138389 :=
  certified 21711138389 2 35 [2, 2, 37, 146696881]
    ⟨p2, p2, p37, p146696881⟩ (by decide +kernel)

theorem p21725320361 : Nat.Prime 21725320361 :=
  certified 21725320361 6 35 [2, 2, 2, 5, 5861, 92669]
    ⟨p2, p2, p2, p5, p5861, p92669⟩ (by decide +kernel)

theorem p21725875547 : Nat.Prime 21725875547 :=
  certified 21725875547 2 35 [2, 19, 199, 2873033]
    ⟨p2, p19, p199, p2873033⟩ (by decide +kernel)

theorem p21738835571 : Nat.Prime 21738835571 :=
  certified 21738835571 6 35 [2, 5, 2173883557]
    ⟨p2, p5, p2173883557⟩ (by decide +kernel)

theorem p21740074339 : Nat.Prime 21740074339 :=
  certified 21740074339 2 35 [2, 3, 137, 26447779]
    ⟨p2, p3, p137, p26447779⟩ (by decide +kernel)

theorem p21741796949 : Nat.Prime 21741796949 :=
  certified 21741796949 2 35 [2, 2, 107, 3083, 16477]
    ⟨p2, p2, p107, p3083, p16477⟩ (by decide +kernel)

theorem p21743566837 : Nat.Prime 21743566837 :=
  certified 21743566837 5 35 [2, 2, 3, 1811963903]
    ⟨p2, p2, p3, p1811963903⟩ (by decide +kernel)

theorem p21746786939 : Nat.Prime 21746786939 :=
  certified 21746786939 2 35 [2, 10873393469]
    ⟨p2, p10873393469⟩ (by decide +kernel)

theorem p21748397471 : Nat.Prime 21748397471 :=
  certified 21748397471 11 35 [2, 5, 103, 1721, 12269]
    ⟨p2, p5, p103, p1721, p12269⟩ (by decide +kernel)

theorem p21749175073 : Nat.Prime 21749175073 :=
  certified 21749175073 5 35 [2, 2, 2, 2, 2, 3, 3, 151, 500119]
    ⟨p2, p2, p2, p2, p2, p3, p3, p151, p500119⟩ (by decide +kernel)

theorem p21768346679 : Nat.Prime 21768346679 :=
  certified 21768346679 7 35 [2, 13, 37, 3613, 6263]
    ⟨p2, p13, p37, p3613, p6263⟩ (by decide +kernel)

theorem p21771297217 : Nat.Prime 21771297217 :=
  certified 21771297217 5 35 [2, 2, 2, 2, 2, 2, 3, 3, 37797391]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p37797391⟩ (by decide +kernel)

theorem p21780741709 : Nat.Prime 21780741709 :=
  certified 21780741709 2 35 [2, 2, 3, 3, 11, 101, 227, 2399]
    ⟨p2, p2, p3, p3, p11, p101, p227, p2399⟩ (by decide +kernel)

theorem p21787826429 : Nat.Prime 21787826429 :=
  certified 21787826429 2 35 [2, 2, 5446956607]
    ⟨p2, p2, p5446956607⟩ (by decide +kernel)

theorem p21789228493 : Nat.Prime 21789228493 :=
  certified 21789228493 5 35 [2, 2, 3, 3, 43, 2767, 5087]
    ⟨p2, p2, p3, p3, p43, p2767, p5087⟩ (by decide +kernel)

theorem p21793494781 : Nat.Prime 21793494781 :=
  certified 21793494781 6 35 [2, 2, 3, 3, 5, 29, 43, 151, 643]
    ⟨p2, p2, p3, p3, p5, p29, p43, p151, p643⟩ (by decide +kernel)

theorem p21801129227 : Nat.Prime 21801129227 :=
  certified 21801129227 2 35 [2, 19, 389, 1474843]
    ⟨p2, p19, p389, p1474843⟩ (by decide +kernel)

theorem p21803770909 : Nat.Prime 21803770909 :=
  certified 21803770909 2 35 [2, 2, 3, 3, 2939, 206077]
    ⟨p2, p2, p3, p3, p2939, p206077⟩ (by decide +kernel)

theorem p21805021181 : Nat.Prime 21805021181 :=
  certified 21805021181 2 35 [2, 2, 5, 31, 35169389]
    ⟨p2, p2, p5, p31, p35169389⟩ (by decide +kernel)

theorem p21805629529 : Nat.Prime 21805629529 :=
  certified 21805629529 7 35 [2, 2, 2, 3, 19, 1657, 28859]
    ⟨p2, p2, p2, p3, p19, p1657, p28859⟩ (by decide +kernel)

theorem p21808939357 : Nat.Prime 21808939357 :=
  certified 21808939357 5 35 [2, 2, 3, 3, 61, 269, 36919]
    ⟨p2, p2, p3, p3, p61, p269, p36919⟩ (by decide +kernel)

theorem p21810088373 : Nat.Prime 21810088373 :=
  certified 21810088373 2 35 [2, 2, 19, 79, 241, 15073]
    ⟨p2, p2, p19, p79, p241, p15073⟩ (by decide +kernel)

theorem p21812040709 : Nat.Prime 21812040709 :=
  certified 21812040709 6 35 [2, 2, 3, 23, 263, 300491]
    ⟨p2, p2, p3, p23, p263, p300491⟩ (by decide +kernel)

theorem p21816176147 : Nat.Prime 21816176147 :=
  certified 21816176147 2 35 [2, 10908088073]
    ⟨p2, p10908088073⟩ (by decide +kernel)

theorem p21816521999 : Nat.Prime 21816521999 :=
  certified 21816521999 31 35 [2, 29, 337, 1116163]
    ⟨p2, p29, p337, p1116163⟩ (by decide +kernel)

theorem p21820093679 : Nat.Prime 21820093679 :=
  certified 21820093679 13 35 [2, 991, 1361, 8089]
    ⟨p2, p991, p1361, p8089⟩ (by decide +kernel)

theorem p21820164367 : Nat.Prime 21820164367 :=
  certified 21820164367 3 35 [2, 3, 7, 11, 13, 1033, 3517]
    ⟨p2, p3, p7, p11, p13, p1033, p3517⟩ (by decide +kernel)

theorem p21827993881 : Nat.Prime 21827993881 :=
  certified 21827993881 26 35 [2, 2, 2, 3, 5, 7, 11, 17, 79, 1759]
    ⟨p2, p2, p2, p3, p5, p7, p11, p17, p79, p1759⟩ (by decide +kernel)

theorem p21833313097 : Nat.Prime 21833313097 :=
  certified 21833313097 10 35 [2, 2, 2, 3, 7, 1759, 73883]
    ⟨p2, p2, p2, p3, p7, p1759, p73883⟩ (by decide +kernel)

theorem p21839037023 : Nat.Prime 21839037023 :=
  certified 21839037023 5 35 [2, 11, 992683501]
    ⟨p2, p11, p992683501⟩ (by decide +kernel)

theorem p21841820687 : Nat.Prime 21841820687 :=
  certified 21841820687 5 35 [2, 7, 37, 1907, 22111]
    ⟨p2, p7, p37, p1907, p22111⟩ (by decide +kernel)

theorem p21842770669 : Nat.Prime 21842770669 :=
  certified 21842770669 2 35 [2, 2, 3, 59, 30851371]
    ⟨p2, p2, p3, p59, p30851371⟩ (by decide +kernel)

theorem p21848091553 : Nat.Prime 21848091553 :=
  certified 21848091553 15 35 [2, 2, 2, 2, 2, 3, 3, 3, 7, 17, 23, 9239]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p7, p17, p23, p9239⟩ (by decide +kernel)

theorem p21852821927 : Nat.Prime 21852821927 :=
  certified 21852821927 5 35 [2, 13, 47, 227, 78779]
    ⟨p2, p13, p47, p227, p78779⟩ (by decide +kernel)

theorem p21860509607 : Nat.Prime 21860509607 :=
  certified 21860509607 5 35 [2, 13, 109, 7713659]
    ⟨p2, p13, p109, p7713659⟩ (by decide +kernel)

theorem p21861718499 : Nat.Prime 21861718499 :=
  certified 21861718499 2 35 [2, 29, 167, 313, 7211]
    ⟨p2, p29, p167, p313, p7211⟩ (by decide +kernel)

theorem p21870823571 : Nat.Prime 21870823571 :=
  certified 21870823571 2 35 [2, 5, 29, 347, 217339]
    ⟨p2, p5, p29, p347, p217339⟩ (by decide +kernel)

theorem p21878007647 : Nat.Prime 21878007647 :=
  certified 21878007647 10 35 [2, 11, 9769, 101797]
    ⟨p2, p11, p9769, p101797⟩ (by decide +kernel)

theorem p21880242577 : Nat.Prime 21880242577 :=
  certified 21880242577 10 35 [2, 2, 2, 2, 3, 3, 7823, 19423]
    ⟨p2, p2, p2, p2, p3, p3, p7823, p19423⟩ (by decide +kernel)

theorem p21885355967 : Nat.Prime 21885355967 :=
  certified 21885355967 5 35 [2, 131, 83531893]
    ⟨p2, p131, p83531893⟩ (by decide +kernel)

theorem p21902204939 : Nat.Prime 21902204939 :=
  certified 21902204939 2 35 [2, 2593, 4223333]
    ⟨p2, p2593, p4223333⟩ (by decide +kernel)

theorem p21906176213 : Nat.Prime 21906176213 :=
  certified 21906176213 2 35 [2, 2, 23, 1087, 219053]
    ⟨p2, p2, p23, p1087, p219053⟩ (by decide +kernel)

theorem p21907848143 : Nat.Prime 21907848143 :=
  certified 21907848143 5 35 [2, 131, 7583, 11027]
    ⟨p2, p131, p7583, p11027⟩ (by decide +kernel)

theorem p21922059659 : Nat.Prime 21922059659 :=
  certified 21922059659 2 35 [2, 137, 80007517]
    ⟨p2, p137, p80007517⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
