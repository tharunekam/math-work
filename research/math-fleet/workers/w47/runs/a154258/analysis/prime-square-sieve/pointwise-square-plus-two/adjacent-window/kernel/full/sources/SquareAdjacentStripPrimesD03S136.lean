import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S006
import SquareAdjacentStripPrimesD01S007
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD01S009
import SquareAdjacentStripPrimesD01S015
import SquareAdjacentStripPrimesD01S016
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
import SquareAdjacentStripPrimesD02S015
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S017
import SquareAdjacentStripPrimesD02S018
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S020
import SquareAdjacentStripPrimesD02S022
import SquareAdjacentStripPrimesD02S023
import SquareAdjacentStripPrimesD02S024
import SquareAdjacentStripPrimesD02S025
import SquareAdjacentStripPrimesD02S026
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S028
import SquareAdjacentStripPrimesD02S029
import SquareAdjacentStripPrimesD02S030
import SquareAdjacentStripPrimesD02S031
import SquareAdjacentStripPrimesD02S032
import SquareAdjacentStripPrimesD02S033
import SquareAdjacentStripPrimesD02S035
import SquareAdjacentStripPrimesD02S038
import SquareAdjacentStripPrimesD02S039
import SquareAdjacentStripPrimesD02S040
import SquareAdjacentStripPrimesD02S041
import SquareAdjacentStripPrimesD02S042
import SquareAdjacentStripPrimesD02S048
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
import SquareAdjacentStripPrimesD02S083
import SquareAdjacentStripPrimesD02S084
import SquareAdjacentStripPrimesD02S085
import SquareAdjacentStripPrimesD02S086
import SquareAdjacentStripPrimesD02S087
import SquareAdjacentStripPrimesD02S088
import SquareAdjacentStripPrimesD02S089
import SquareAdjacentStripPrimesD02S090
import SquareAdjacentStripPrimesD02S091
import SquareAdjacentStripPrimesD02S092
import SquareAdjacentStripPrimesD02S093
import SquareAdjacentStripPrimesD02S094
import SquareAdjacentStripPrimesD02S095
import SquareAdjacentStripPrimesD02S097
import SquareAdjacentStripPrimesD02S098
import SquareAdjacentStripPrimesD02S099
import SquareAdjacentStripPrimesD02S100
import SquareAdjacentStripPrimesD02S101
import SquareAdjacentStripPrimesD02S104
import SquareAdjacentStripPrimesD02S107
import SquareAdjacentStripPrimesD02S108

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p388566469177 : Nat.Prime 388566469177 :=
  certified 388566469177 5 39 [2, 2, 2, 3, 17, 23, 89, 103, 4517]
    ⟨p2, p2, p2, p3, p17, p23, p89, p103, p4517⟩ (by decide +kernel)

theorem p388568962387 : Nat.Prime 388568962387 :=
  certified 388568962387 3 39 [2, 3, 3, 11, 241, 1931, 4217]
    ⟨p2, p3, p3, p11, p241, p1931, p4217⟩ (by decide +kernel)

theorem p388606364687 : Nat.Prime 388606364687 :=
  certified 388606364687 5 39 [2, 59, 52859, 62303]
    ⟨p2, p59, p52859, p62303⟩ (by decide +kernel)

theorem p388618832429 : Nat.Prime 388618832429 :=
  certified 388618832429 2 39 [2, 2, 41, 563, 1319, 3191]
    ⟨p2, p2, p41, p563, p1319, p3191⟩ (by decide +kernel)

theorem p388791531487 : Nat.Prime 388791531487 :=
  certified 388791531487 3 39 [2, 3, 3, 29, 31, 89, 113, 2389]
    ⟨p2, p3, p3, p29, p31, p89, p113, p2389⟩ (by decide +kernel)

theorem p388830814529 : Nat.Prime 388830814529 :=
  certified 388830814529 3 39 [2, 2, 2, 2, 2, 2, 13, 19, 61, 269, 1499]
    ⟨p2, p2, p2, p2, p2, p2, p13, p19, p61, p269, p1499⟩ (by decide +kernel)

theorem p388865735273 : Nat.Prime 388865735273 :=
  certified 388865735273 3 39 [2, 2, 2, 7, 17, 18341, 22271]
    ⟨p2, p2, p2, p7, p17, p18341, p22271⟩ (by decide +kernel)

theorem p388888797431 : Nat.Prime 388888797431 :=
  certified 388888797431 7 39 [2, 5, 7, 7, 793650607]
    ⟨p2, p5, p7, p7, p793650607⟩ (by decide +kernel)

theorem p388943064401 : Nat.Prime 388943064401 :=
  certified 388943064401 3 39 [2, 2, 2, 2, 5, 5, 11, 19, 373, 12473]
    ⟨p2, p2, p2, p2, p5, p5, p11, p19, p373, p12473⟩ (by decide +kernel)

theorem p388950534083 : Nat.Prime 388950534083 :=
  certified 388950534083 2 39 [2, 11, 31, 19391, 29411]
    ⟨p2, p11, p31, p19391, p29411⟩ (by decide +kernel)

theorem p388963021177 : Nat.Prime 388963021177 :=
  certified 388963021177 5 39 [2, 2, 2, 3, 3, 349, 2719, 5693]
    ⟨p2, p2, p2, p3, p3, p349, p2719, p5693⟩ (by decide +kernel)

theorem p388973000321 : Nat.Prime 388973000321 :=
  certified 388973000321 3 39 [2, 2, 2, 2, 2, 2, 2, 5, 29, 1949, 10753]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p29, p1949, p10753⟩ (by decide +kernel)

theorem p388980484469 : Nat.Prime 388980484469 :=
  certified 388980484469 2 39 [2, 2, 463, 1033, 203323]
    ⟨p2, p2, p463, p1033, p203323⟩ (by decide +kernel)

theorem p389003455103 : Nat.Prime 389003455103 :=
  certified 389003455103 5 39 [2, 19, 54121, 189149]
    ⟨p2, p19, p54121, p189149⟩ (by decide +kernel)

theorem p389021096213 : Nat.Prime 389021096213 :=
  certified 389021096213 3 39 [2, 2, 7, 311, 773, 57793]
    ⟨p2, p2, p7, p311, p773, p57793⟩ (by decide +kernel)

theorem p389025390917 : Nat.Prime 389025390917 :=
  certified 389025390917 2 39 [2, 2, 97256347729]
    ⟨p2, p2, p97256347729⟩ (by decide +kernel)

theorem p389030380709 : Nat.Prime 389030380709 :=
  certified 389030380709 2 39 [2, 2, 43, 5503, 411013]
    ⟨p2, p2, p43, p5503, p411013⟩ (by decide +kernel)

theorem p389055329987 : Nat.Prime 389055329987 :=
  certified 389055329987 2 39 [2, 29, 109, 113, 544601]
    ⟨p2, p29, p109, p113, p544601⟩ (by decide +kernel)

theorem p389158254439 : Nat.Prime 389158254439 :=
  certified 389158254439 11 39 [2, 3, 23, 131, 2381, 9041]
    ⟨p2, p3, p23, p131, p2381, p9041⟩ (by decide +kernel)

theorem p389175097859 : Nat.Prime 389175097859 :=
  certified 389175097859 2 39 [2, 523, 3049, 122027]
    ⟨p2, p523, p3049, p122027⟩ (by decide +kernel)

theorem p389190070123 : Nat.Prime 389190070123 :=
  certified 389190070123 2 39 [2, 3, 7, 211, 43916731]
    ⟨p2, p3, p7, p211, p43916731⟩ (by decide +kernel)

theorem p389212529159 : Nat.Prime 389212529159 :=
  certified 389212529159 11 39 [2, 194606264579]
    ⟨p2, p194606264579⟩ (by decide +kernel)

theorem p389227502159 : Nat.Prime 389227502159 :=
  certified 389227502159 11 39 [2, 11, 14593, 1212373]
    ⟨p2, p11, p14593, p1212373⟩ (by decide +kernel)

theorem p389242475423 : Nat.Prime 389242475423 :=
  certified 389242475423 5 39 [2, 167, 983, 1185551]
    ⟨p2, p167, p983, p1185551⟩ (by decide +kernel)

theorem p389354784277 : Nat.Prime 389354784277 :=
  certified 389354784277 2 39 [2, 2, 3, 29, 61, 18341567]
    ⟨p2, p2, p3, p29, p61, p18341567⟩ (by decide +kernel)

theorem p389362272113 : Nat.Prime 389362272113 :=
  certified 389362272113 3 39 [2, 2, 2, 2, 11, 113, 251, 77999]
    ⟨p2, p2, p2, p2, p11, p113, p251, p77999⟩ (by decide +kernel)

theorem p389414688941 : Nat.Prime 389414688941 :=
  certified 389414688941 2 39 [2, 2, 5, 79, 541, 455573]
    ⟨p2, p2, p5, p79, p541, p455573⟩ (by decide +kernel)

theorem p389434657987 : Nat.Prime 389434657987 :=
  certified 389434657987 3 39 [2, 3, 3, 11, 17, 2767, 41813]
    ⟨p2, p3, p3, p11, p17, p2767, p41813⟩ (by decide +kernel)

theorem p389524526137 : Nat.Prime 389524526137 :=
  certified 389524526137 7 39 [2, 2, 2, 3, 3, 337, 463, 34673]
    ⟨p2, p2, p2, p3, p3, p337, p463, p34673⟩ (by decide +kernel)

theorem p389549491319 : Nat.Prime 389549491319 :=
  certified 389549491319 7 39 [2, 13, 74567, 200929]
    ⟨p2, p13, p74567, p200929⟩ (by decide +kernel)

theorem p389579450347 : Nat.Prime 389579450347 :=
  certified 389579450347 5 39 [2, 3, 3, 701, 30874897]
    ⟨p2, p3, p3, p701, p30874897⟩ (by decide +kernel)

theorem p389614404097 : Nat.Prime 389614404097 :=
  certified 389614404097 5 39 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2179, 38803]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p2179, p38803⟩ (by decide +kernel)

theorem p389636875673 : Nat.Prime 389636875673 :=
  certified 389636875673 3 39 [2, 2, 2, 11, 17, 113, 1381, 1669]
    ⟨p2, p2, p2, p11, p17, p113, p1381, p1669⟩ (by decide +kernel)

theorem p389661844417 : Nat.Prime 389661844417 :=
  certified 389661844417 5 39 [2, 2, 2, 2, 2, 2, 3, 13, 53, 151, 19507]
    ⟨p2, p2, p2, p2, p2, p2, p3, p13, p53, p151, p19507⟩ (by decide +kernel)

theorem p389714281433 : Nat.Prime 389714281433 :=
  certified 389714281433 5 39 [2, 2, 2, 7, 17, 43, 61, 239, 653]
    ⟨p2, p2, p2, p7, p17, p43, p61, p239, p653⟩ (by decide +kernel)

theorem p389766721907 : Nat.Prime 389766721907 :=
  certified 389766721907 2 39 [2, 194883360953]
    ⟨p2, p194883360953⟩ (by decide +kernel)

theorem p389853746251 : Nat.Prime 389853746251 :=
  certified 389853746251 2 39 [2, 3, 5, 5, 5, 5, 103960999]
    ⟨p2, p3, p5, p5, p5, p5, p103960999⟩ (by decide +kernel)

theorem p389864120869 : Nat.Prime 389864120869 :=
  certified 389864120869 2 39 [2, 2, 3, 3, 3, 563, 1277, 5021]
    ⟨p2, p2, p3, p3, p3, p563, p1277, p5021⟩ (by decide +kernel)

theorem p389899087559 : Nat.Prime 389899087559 :=
  certified 389899087559 7 39 [2, 1667, 116946337]
    ⟨p2, p1667, p116946337⟩ (by decide +kernel)

theorem p389939051389 : Nat.Prime 389939051389 :=
  certified 389939051389 2 39 [2, 2, 3, 173, 1171, 160403]
    ⟨p2, p2, p3, p173, p1171, p160403⟩ (by decide +kernel)

theorem p389959034063 : Nat.Prime 389959034063 :=
  certified 389959034063 7 39 [2, 13, 229, 65495303]
    ⟨p2, p13, p229, p65495303⟩ (by decide +kernel)

theorem p389984013143 : Nat.Prime 389984013143 :=
  certified 389984013143 5 39 [2, 157, 7823, 158761]
    ⟨p2, p157, p7823, p158761⟩ (by decide +kernel)

theorem p390011490901 : Nat.Prime 390011490901 :=
  certified 390011490901 2 39 [2, 2, 3, 3, 5, 5, 29, 14942969]
    ⟨p2, p2, p3, p3, p5, p5, p29, p14942969⟩ (by decide +kernel)

theorem p390021482761 : Nat.Prime 390021482761 :=
  certified 390021482761 17 39 [2, 2, 2, 3, 5, 7, 13, 1487, 24019]
    ⟨p2, p2, p2, p3, p5, p7, p13, p1487, p24019⟩ (by decide +kernel)

theorem p390088309469 : Nat.Prime 390088309469 :=
  certified 390088309469 2 39 [2, 2, 11, 13, 12011, 56779]
    ⟨p2, p2, p11, p13, p12011, p56779⟩ (by decide +kernel)

theorem p390096428741 : Nat.Prime 390096428741 :=
  certified 390096428741 2 39 [2, 2, 5, 4133, 4719289]
    ⟨p2, p2, p5, p4133, p4719289⟩ (by decide +kernel)

theorem p390178877279 : Nat.Prime 390178877279 :=
  certified 390178877279 7 39 [2, 563, 4889, 70877]
    ⟨p2, p563, p4889, p70877⟩ (by decide +kernel)

theorem p390248215897 : Nat.Prime 390248215897 :=
  certified 390248215897 5 39 [2, 2, 2, 3, 7, 7, 11, 19, 61, 26029]
    ⟨p2, p2, p2, p3, p7, p7, p11, p19, p61, p26029⟩ (by decide +kernel)

theorem p390328010287 : Nat.Prime 390328010287 :=
  certified 390328010287 3 39 [2, 3, 607, 1553, 69011]
    ⟨p2, p3, p607, p1553, p69011⟩ (by decide +kernel)

theorem p390328806001 : Nat.Prime 390328806001 :=
  certified 390328806001 23 39 [2, 2, 2, 2, 3, 5, 5, 5, 7, 7, 17, 29, 2693]
    ⟨p2, p2, p2, p2, p3, p5, p5, p5, p7, p7, p17, p29, p2693⟩ (by decide +kernel)

theorem p390363793669 : Nat.Prime 390363793669 :=
  certified 390363793669 2 39 [2, 2, 3, 3, 3, 3449, 1047979]
    ⟨p2, p2, p3, p3, p3, p3449, p1047979⟩ (by decide +kernel)

theorem p390371289589 : Nat.Prime 390371289589 :=
  certified 390371289589 2 39 [2, 2, 3, 3, 7, 7, 7, 967, 32693]
    ⟨p2, p2, p3, p3, p7, p7, p7, p967, p32693⟩ (by decide +kernel)

theorem p390378788797 : Nat.Prime 390378788797 :=
  certified 390378788797 6 39 [2, 2, 3, 32531565733]
    ⟨p2, p2, p3, p32531565733⟩ (by decide +kernel)

theorem p390386286473 : Nat.Prime 390386286473 :=
  certified 390386286473 3 39 [2, 2, 2, 7, 13, 181, 863, 3433]
    ⟨p2, p2, p2, p7, p13, p181, p863, p3433⟩ (by decide +kernel)

theorem p390398337533 : Nat.Prime 390398337533 :=
  certified 390398337533 2 39 [2, 2, 7, 79, 167, 1056833]
    ⟨p2, p2, p7, p79, p167, p1056833⟩ (by decide +kernel)

theorem p390411279019 : Nat.Prime 390411279019 :=
  certified 390411279019 3 39 [2, 3, 3, 17, 1275853853]
    ⟨p2, p3, p3, p17, p1275853853⟩ (by decide +kernel)

theorem p390423775699 : Nat.Prime 390423775699 :=
  certified 390423775699 2 39 [2, 3, 3, 11, 1971837251]
    ⟨p2, p3, p3, p11, p1971837251⟩ (by decide +kernel)

theorem p390438772177 : Nat.Prime 390438772177 :=
  certified 390438772177 7 39 [2, 2, 2, 2, 3, 37, 223, 467, 2111]
    ⟨p2, p2, p2, p2, p3, p37, p223, p467, p2111⟩ (by decide +kernel)

theorem p390603750263 : Nat.Prime 390603750263 :=
  certified 390603750263 10 39 [2, 11, 17754715921]
    ⟨p2, p11, p17754715921⟩ (by decide +kernel)

theorem p390633749953 : Nat.Prime 390633749953 :=
  certified 390633749953 7 39 [2, 2, 2, 2, 2, 2, 3, 2034550781]
    ⟨p2, p2, p2, p2, p2, p2, p3, p2034550781⟩ (by decide +kernel)

theorem p390703753799 : Nat.Prime 390703753799 :=
  certified 390703753799 7 39 [2, 59, 101, 32782661]
    ⟨p2, p59, p101, p32782661⟩ (by decide +kernel)

theorem p390763762313 : Nat.Prime 390763762313 :=
  certified 390763762313 3 39 [2, 2, 2, 7, 11, 14207, 44651]
    ⟨p2, p2, p2, p7, p11, p14207, p44651⟩ (by decide +kernel)

theorem p390791267627 : Nat.Prime 390791267627 :=
  certified 390791267627 2 39 [2, 19, 113, 1229, 74051]
    ⟨p2, p19, p113, p1229, p74051⟩ (by decide +kernel)

theorem p390838779073 : Nat.Prime 390838779073 :=
  certified 390838779073 5 39 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 17, 227, 2791]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p7, p17, p227, p2791⟩ (by decide +kernel)

theorem p390879416407 : Nat.Prime 390879416407 :=
  certified 390879416407 3 39 [2, 3, 79, 107, 1319, 5843]
    ⟨p2, p3, p79, p107, p1319, p5843⟩ (by decide +kernel)

theorem p390913803121 : Nat.Prime 390913803121 :=
  certified 390913803121 33 39 [2, 2, 2, 2, 3, 5, 47, 59, 587381]
    ⟨p2, p2, p2, p2, p3, p5, p47, p59, p587381⟩ (by decide +kernel)

theorem p390973827653 : Nat.Prime 390973827653 :=
  certified 390973827653 2 39 [2, 2, 83, 127, 251, 36943]
    ⟨p2, p2, p83, p127, p251, p36943⟩ (by decide +kernel)

theorem p391008844241 : Nat.Prime 391008844241 :=
  certified 391008844241 3 39 [2, 2, 2, 2, 5, 7, 8933, 78163]
    ⟨p2, p2, p2, p2, p5, p7, p8933, p78163⟩ (by decide +kernel)

theorem p391023851717 : Nat.Prime 391023851717 :=
  certified 391023851717 2 39 [2, 2, 31, 21211, 148669]
    ⟨p2, p2, p31, p21211, p148669⟩ (by decide +kernel)

theorem p391048239577 : Nat.Prime 391048239577 :=
  certified 391048239577 10 39 [2, 2, 2, 3, 59, 3533, 78167]
    ⟨p2, p2, p2, p3, p59, p3533, p78167⟩ (by decide +kernel)

theorem p391063870177 : Nat.Prime 391063870177 :=
  certified 391063870177 10 39 [2, 2, 2, 2, 2, 3, 7, 1861, 312703]
    ⟨p2, p2, p2, p2, p2, p3, p7, p1861, p312703⟩ (by decide +kernel)

theorem p391136417279 : Nat.Prime 391136417279 :=
  certified 391136417279 11 39 [2, 23, 8502965593]
    ⟨p2, p23, p8502965593⟩ (by decide +kernel)

theorem p391271517211 : Nat.Prime 391271517211 :=
  certified 391271517211 2 39 [2, 3, 5, 7, 433, 857, 5021]
    ⟨p2, p3, p5, p7, p433, p857, p5021⟩ (by decide +kernel)

theorem p391386620879 : Nat.Prime 391386620879 :=
  certified 391386620879 13 39 [2, 11, 71, 1511, 165829]
    ⟨p2, p11, p71, p1511, p165829⟩ (by decide +kernel)

theorem p391409143127 : Nat.Prime 391409143127 :=
  certified 391409143127 5 39 [2, 195704571563]
    ⟨p2, p195704571563⟩ (by decide +kernel)

theorem p391414148159 : Nat.Prime 391414148159 :=
  certified 391414148159 11 39 [2, 11, 73, 243719893]
    ⟨p2, p11, p73, p243719893⟩ (by decide +kernel)

theorem p391451686867 : Nat.Prime 391451686867 :=
  certified 391451686867 2 39 [2, 3, 3, 115901, 187637]
    ⟨p2, p3, p3, p115901, p187637⟩ (by decide +kernel)

theorem p391569136169 : Nat.Prime 391569136169 :=
  certified 391569136169 6 39 [2, 2, 2, 7, 19919, 351037]
    ⟨p2, p2, p2, p7, p19919, p351037⟩ (by decide +kernel)

theorem p391579332149 : Nat.Prime 391579332149 :=
  certified 391579332149 3 39 [2, 2, 67, 461, 3169451]
    ⟨p2, p2, p67, p461, p3169451⟩ (by decide +kernel)

theorem p391596853717 : Nat.Prime 391596853717 :=
  certified 391596853717 2 39 [2, 2, 3, 3, 337, 503, 64171]
    ⟨p2, p2, p3, p3, p337, p503, p64171⟩ (by decide +kernel)

theorem p391639407713 : Nat.Prime 391639407713 :=
  certified 391639407713 3 39 [2, 2, 2, 2, 2, 7, 39113, 44701]
    ⟨p2, p2, p2, p2, p2, p7, p39113, p44701⟩ (by decide +kernel)

theorem p391649420717 : Nat.Prime 391649420717 :=
  certified 391649420717 2 39 [2, 2, 79, 1239396901]
    ⟨p2, p2, p79, p1239396901⟩ (by decide +kernel)

theorem p391671950567 : Nat.Prime 391671950567 :=
  certified 391671950567 5 39 [2, 13, 23, 71, 9224927]
    ⟨p2, p13, p23, p71, p9224927⟩ (by decide +kernel)

theorem p391696358587 : Nat.Prime 391696358587 :=
  certified 391696358587 2 39 [2, 3, 13, 31, 1553, 104309]
    ⟨p2, p3, p13, p31, p1553, p104309⟩ (by decide +kernel)

theorem p391701990793 : Nat.Prime 391701990793 :=
  certified 391701990793 5 39 [2, 2, 2, 3, 7, 17, 79, 233, 7451]
    ⟨p2, p2, p2, p3, p7, p17, p79, p233, p7451⟩ (by decide +kernel)

theorem p391762071661 : Nat.Prime 391762071661 :=
  certified 391762071661 2 39 [2, 2, 3, 5, 6529367861]
    ⟨p2, p2, p3, p5, p6529367861⟩ (by decide +kernel)

theorem p391804639241 : Nat.Prime 391804639241 :=
  certified 391804639241 6 39 [2, 2, 2, 5, 7, 17, 47, 263, 6659]
    ⟨p2, p2, p2, p5, p7, p17, p47, p263, p6659⟩ (by decide +kernel)

theorem p391837188793 : Nat.Prime 391837188793 :=
  certified 391837188793 5 39 [2, 2, 2, 3, 7, 61, 733, 52163]
    ⟨p2, p2, p2, p3, p7, p61, p733, p52163⟩ (by decide +kernel)

theorem p391849708429 : Nat.Prime 391849708429 :=
  certified 391849708429 2 39 [2, 2, 3, 3, 3, 3628238041]
    ⟨p2, p2, p3, p3, p3, p3628238041⟩ (by decide +kernel)

theorem p391887267841 : Nat.Prime 391887267841 :=
  certified 391887267841 37 39 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 61, 69709]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p61, p69709⟩ (by decide +kernel)

theorem p391889772067 : Nat.Prime 391889772067 :=
  certified 391889772067 5 39 [2, 3, 13, 23, 73, 2992393]
    ⟨p2, p3, p13, p23, p73, p2992393⟩ (by decide +kernel)

theorem p391939854547 : Nat.Prime 391939854547 :=
  certified 391939854547 2 39 [2, 3, 271, 241045421]
    ⟨p2, p3, p271, p241045421⟩ (by decide +kernel)

theorem p392022497509 : Nat.Prime 392022497509 :=
  certified 392022497509 2 39 [2, 2, 3, 137, 2749, 86743]
    ⟨p2, p2, p3, p137, p2749, p86743⟩ (by decide +kernel)

theorem p392038150759 : Nat.Prime 392038150759 :=
  certified 392038150759 3 39 [2, 3, 19, 113, 1847, 16477]
    ⟨p2, p3, p19, p113, p1847, p16477⟩ (by decide +kernel)

theorem p392060065601 : Nat.Prime 392060065601 :=
  certified 392060065601 3 39 [2, 2, 2, 2, 2, 2, 5, 5, 7, 17, 1151, 1789]
    ⟨p2, p2, p2, p2, p2, p2, p5, p5, p7, p17, p1151, p1789⟩ (by decide +kernel)

theorem p392115168457 : Nat.Prime 392115168457 :=
  certified 392115168457 10 39 [2, 2, 2, 3, 11, 28463, 52183]
    ⟨p2, p2, p2, p3, p11, p28463, p52183⟩ (by decide +kernel)

theorem p392127692233 : Nat.Prime 392127692233 :=
  certified 392127692233 5 39 [2, 2, 2, 3, 37, 4231, 104369]
    ⟨p2, p2, p2, p3, p37, p4231, p104369⟩ (by decide +kernel)

theorem p392135206847 : Nat.Prime 392135206847 :=
  certified 392135206847 5 39 [2, 431, 18313, 24841]
    ⟨p2, p431, p18313, p24841⟩ (by decide +kernel)

theorem p392175285113 : Nat.Prime 392175285113 :=
  certified 392175285113 5 39 [2, 2, 2, 13, 521, 601, 12043]
    ⟨p2, p2, p2, p13, p521, p601, p12043⟩ (by decide +kernel)

theorem p392238537763 : Nat.Prime 392238537763 :=
  certified 392238537763 3 39 [2, 3, 2081, 31414267]
    ⟨p2, p3, p2081, p31414267⟩ (by decide +kernel)

theorem p392293026877 : Nat.Prime 392293026877 :=
  certified 392293026877 2 39 [2, 2, 3, 1303, 2447, 10253]
    ⟨p2, p2, p3, p1303, p2447, p10253⟩ (by decide +kernel)

theorem p392303048237 : Nat.Prime 392303048237 :=
  certified 392303048237 2 39 [2, 2, 11, 149, 181, 269, 1229]
    ⟨p2, p2, p11, p149, p181, p269, p1229⟩ (by decide +kernel)

theorem p392310564383 : Nat.Prime 392310564383 :=
  certified 392310564383 5 39 [2, 11, 17832298381]
    ⟨p2, p11, p17832298381⟩ (by decide +kernel)

theorem p392368189777 : Nat.Prime 392368189777 :=
  certified 392368189777 13 39 [2, 2, 2, 2, 3, 23, 53, 6705773]
    ⟨p2, p2, p2, p2, p3, p23, p53, p6705773⟩ (by decide +kernel)

theorem p392430832223 : Nat.Prime 392430832223 :=
  certified 392430832223 5 39 [2, 11, 13, 179, 227, 33769]
    ⟨p2, p11, p13, p179, p227, p33769⟩ (by decide +kernel)

theorem p392526055741 : Nat.Prime 392526055741 :=
  certified 392526055741 6 39 [2, 2, 3, 5, 7, 13, 103, 697973]
    ⟨p2, p2, p3, p5, p7, p13, p103, p697973⟩ (by decide +kernel)

theorem p392603749381 : Nat.Prime 392603749381 :=
  certified 392603749381 10 39 [2, 2, 3, 3, 5, 2181131941]
    ⟨p2, p2, p3, p3, p5, p2181131941⟩ (by decide +kernel)

theorem p392623800389 : Nat.Prime 392623800389 :=
  certified 392623800389 2 39 [2, 2, 647, 823, 184337]
    ⟨p2, p2, p647, p823, p184337⟩ (by decide +kernel)

theorem p392638838873 : Nat.Prime 392638838873 :=
  certified 392638838873 3 39 [2, 2, 2, 7, 7, 23, 139, 173, 1811]
    ⟨p2, p2, p2, p7, p7, p23, p139, p173, p1811⟩ (by decide +kernel)

theorem p392653877633 : Nat.Prime 392653877633 :=
  certified 392653877633 3 39 [2, 2, 2, 2, 2, 2, 2, 127, 2467, 9791]
    ⟨p2, p2, p2, p2, p2, p2, p2, p127, p2467, p9791⟩ (by decide +kernel)

theorem p392663903587 : Nat.Prime 392663903587 :=
  certified 392663903587 2 39 [2, 3, 1217, 53774843]
    ⟨p2, p3, p1217, p53774843⟩ (by decide +kernel)

theorem p392754143389 : Nat.Prime 392754143389 :=
  certified 392754143389 2 39 [2, 2, 3, 32729511949]
    ⟨p2, p2, p3, p32729511949⟩ (by decide +kernel)

theorem p392766677477 : Nat.Prime 392766677477 :=
  certified 392766677477 2 39 [2, 2, 98191669369]
    ⟨p2, p2, p98191669369⟩ (by decide +kernel)

theorem p392781717719 : Nat.Prime 392781717719 :=
  certified 392781717719 17 39 [2, 13, 53, 285037531]
    ⟨p2, p13, p53, p285037531⟩ (by decide +kernel)

theorem p392789193571 : Nat.Prime 392789193571 :=
  certified 392789193571 2 39 [2, 3, 3, 3, 5, 659, 2207549]
    ⟨p2, p3, p3, p3, p5, p659, p2207549⟩ (by decide +kernel)

theorem p392829351067 : Nat.Prime 392829351067 :=
  certified 392829351067 2 39 [2, 3, 3, 383, 5717, 9967]
    ⟨p2, p3, p3, p383, p5717, p9967⟩ (by decide +kernel)

theorem p392841886439 : Nat.Prime 392841886439 :=
  certified 392841886439 7 39 [2, 373, 526597703]
    ⟨p2, p373, p526597703⟩ (by decide +kernel)

theorem p392856928901 : Nat.Prime 392856928901 :=
  certified 392856928901 2 39 [2, 2, 5, 5, 167, 173, 135979]
    ⟨p2, p2, p5, p5, p167, p173, p135979⟩ (by decide +kernel)

theorem p392889522041 : Nat.Prime 392889522041 :=
  certified 392889522041 3 39 [2, 2, 2, 5, 71, 2207, 62683]
    ⟨p2, p2, p2, p5, p71, p2207, p62683⟩ (by decide +kernel)

theorem p392919609869 : Nat.Prime 392919609869 :=
  certified 392919609869 2 39 [2, 2, 1801, 54541867]
    ⟨p2, p2, p1801, p54541867⟩ (by decide +kernel)

theorem p393024924863 : Nat.Prime 393024924863 :=
  certified 393024924863 5 39 [2, 71, 37273, 74257]
    ⟨p2, p71, p37273, p74257⟩ (by decide +kernel)

theorem p393029940221 : Nat.Prime 393029940221 :=
  certified 393029940221 2 39 [2, 2, 5, 1823, 10779757]
    ⟨p2, p2, p5, p1823, p10779757⟩ (by decide +kernel)

theorem p393070059589 : Nat.Prime 393070059589 :=
  certified 393070059589 2 39 [2, 2, 3, 37, 1481, 597767]
    ⟨p2, p2, p3, p37, p1481, p597767⟩ (by decide +kernel)

theorem p393077587657 : Nat.Prime 393077587657 :=
  certified 393077587657 5 39 [2, 2, 2, 3, 13, 4019, 313477]
    ⟨p2, p2, p2, p3, p13, p4019, p313477⟩ (by decide +kernel)

theorem p393112698157 : Nat.Prime 393112698157 :=
  certified 393112698157 2 39 [2, 2, 3, 3, 25169, 433859]
    ⟨p2, p2, p3, p3, p25169, p433859⟩ (by decide +kernel)

theorem p393150318263 : Nat.Prime 393150318263 :=
  certified 393150318263 5 39 [2, 13, 19979, 756853]
    ⟨p2, p13, p19979, p756853⟩ (by decide +kernel)

theorem p393180415679 : Nat.Prime 393180415679 :=
  certified 393180415679 7 39 [2, 59, 3332037421]
    ⟨p2, p59, p3332037421⟩ (by decide +kernel)

theorem p393218038987 : Nat.Prime 393218038987 :=
  certified 393218038987 2 39 [2, 3, 23203, 2824477]
    ⟨p2, p3, p23203, p2824477⟩ (by decide +kernel)

theorem p393255664181 : Nat.Prime 393255664181 :=
  certified 393255664181 2 39 [2, 2, 5, 3779, 5203171]
    ⟨p2, p2, p5, p3779, p5203171⟩ (by decide +kernel)

theorem p393278239973 : Nat.Prime 393278239973 :=
  certified 393278239973 2 39 [2, 2, 17, 1949, 2967421]
    ⟨p2, p2, p17, p1949, p2967421⟩ (by decide +kernel)

theorem p393303325277 : Nat.Prime 393303325277 :=
  certified 393303325277 2 39 [2, 2, 98325831319]
    ⟨p2, p2, p98325831319⟩ (by decide +kernel)

theorem p393340954483 : Nat.Prime 393340954483 :=
  certified 393340954483 2 39 [2, 3, 3, 7, 7, 445964801]
    ⟨p2, p3, p3, p7, p7, p445964801⟩ (by decide +kernel)

theorem p393368550241 : Nat.Prime 393368550241 :=
  certified 393368550241 11 39 [2, 2, 2, 2, 2, 3, 5, 3389, 241817]
    ⟨p2, p2, p2, p2, p2, p3, p5, p3389, p241817⟩ (by decide +kernel)

theorem p393376045129 : Nat.Prime 393376045129 :=
  certified 393376045129 13 39 [2, 2, 2, 3, 11, 101, 491, 30047]
    ⟨p2, p2, p2, p3, p11, p101, p491, p30047⟩ (by decide +kernel)

theorem p393400537867 : Nat.Prime 393400537867 :=
  certified 393400537867 7 39 [2, 3, 3, 7, 71, 631, 69691]
    ⟨p2, p3, p3, p7, p71, p631, p69691⟩ (by decide +kernel)

theorem p393413709527 : Nat.Prime 393413709527 :=
  certified 393413709527 5 39 [2, 47, 11161, 374989]
    ⟨p2, p47, p11161, p374989⟩ (by decide +kernel)

theorem p393443816473 : Nat.Prime 393443816473 :=
  certified 393443816473 13 39 [2, 2, 2, 3, 3, 7, 19, 131, 313637]
    ⟨p2, p2, p2, p3, p3, p7, p19, p131, p313637⟩ (by decide +kernel)

theorem p393506544523 : Nat.Prime 393506544523 :=
  certified 393506544523 3 39 [2, 3, 7, 13, 281, 503, 5099]
    ⟨p2, p3, p7, p13, p281, p503, p5099⟩ (by decide +kernel)

theorem p393566767793 : Nat.Prime 393566767793 :=
  certified 393566767793 3 39 [2, 2, 2, 2, 11, 181, 1733, 7129]
    ⟨p2, p2, p2, p2, p11, p181, p1733, p7129⟩ (by decide +kernel)

theorem p393601900127 : Nat.Prime 393601900127 :=
  certified 393601900127 5 39 [2, 61, 9059, 356137]
    ⟨p2, p61, p9059, p356137⟩ (by decide +kernel)

theorem p393604409587 : Nat.Prime 393604409587 :=
  certified 393604409587 2 39 [2, 3, 1097, 59800123]
    ⟨p2, p3, p1097, p59800123⟩ (by decide +kernel)

theorem p393609428677 : Nat.Prime 393609428677 :=
  certified 393609428677 2 39 [2, 2, 3, 3, 3, 3644531747]
    ⟨p2, p2, p3, p3, p3, p3644531747⟩ (by decide +kernel)

theorem p393671053151 : Nat.Prime 393671053151 :=
  certified 393671053151 17 39 [2, 5, 5, 139, 56643317]
    ⟨p2, p5, p5, p139, p56643317⟩ (by decide +kernel)

theorem p393692247433 : Nat.Prime 393692247433 :=
  certified 393692247433 10 39 [2, 2, 2, 3, 3, 11, 17, 3169, 9227]
    ⟨p2, p2, p2, p3, p3, p11, p17, p3169, p9227⟩ (by decide +kernel)

theorem p393729895379 : Nat.Prime 393729895379 :=
  certified 393729895379 2 39 [2, 2857, 68906177]
    ⟨p2, p2857, p68906177⟩ (by decide +kernel)

theorem p393744955061 : Nat.Prime 393744955061 :=
  certified 393744955061 2 39 [2, 2, 5, 43, 457842971]
    ⟨p2, p2, p5, p43, p457842971⟩ (by decide +kernel)

theorem p393807706661 : Nat.Prime 393807706661 :=
  certified 393807706661 3 39 [2, 2, 5, 109, 167, 1081711]
    ⟨p2, p2, p5, p109, p167, p1081711⟩ (by decide +kernel)

theorem p393815237113 : Nat.Prime 393815237113 :=
  certified 393815237113 5 39 [2, 2, 2, 3, 3, 11, 103, 4827587]
    ⟨p2, p2, p2, p3, p3, p11, p103, p4827587⟩ (by decide +kernel)

theorem p393830298457 : Nat.Prime 393830298457 :=
  certified 393830298457 5 39 [2, 2, 2, 3, 7, 31, 241, 313777]
    ⟨p2, p2, p2, p3, p7, p31, p241, p313777⟩ (by decide +kernel)

theorem p393873601237 : Nat.Prime 393873601237 :=
  certified 393873601237 6 39 [2, 2, 3, 47, 4451, 156899]
    ⟨p2, p2, p3, p47, p4451, p156899⟩ (by decide +kernel)

theorem p393895567099 : Nat.Prime 393895567099 :=
  certified 393895567099 3 39 [2, 3, 3, 11, 29, 68599019]
    ⟨p2, p3, p3, p11, p29, p68599019⟩ (by decide +kernel)

theorem p393935735447 : Nat.Prime 393935735447 :=
  certified 393935735447 5 39 [2, 11, 2579, 6943067]
    ⟨p2, p11, p2579, p6943067⟩ (by decide +kernel)

theorem p393958330901 : Nat.Prime 393958330901 :=
  certified 393958330901 2 39 [2, 2, 5, 5, 89, 44264981]
    ⟨p2, p2, p5, p5, p89, p44264981⟩ (by decide +kernel)

theorem p393965862217 : Nat.Prime 393965862217 :=
  certified 393965862217 5 39 [2, 2, 2, 3, 421, 479, 81401]
    ⟨p2, p2, p2, p3, p421, p479, p81401⟩ (by decide +kernel)

theorem p393967745887 : Nat.Prime 393967745887 :=
  certified 393967745887 5 39 [2, 3, 11, 13, 13, 43, 619, 1327]
    ⟨p2, p3, p11, p13, p13, p43, p619, p1327⟩ (by decide +kernel)

theorem p394018588637 : Nat.Prime 394018588637 :=
  certified 394018588637 2 39 [2, 2, 29, 29, 211, 555109]
    ⟨p2, p2, p29, p29, p211, p555109⟩ (by decide +kernel)

theorem p394033653829 : Nat.Prime 394033653829 :=
  certified 394033653829 2 39 [2, 2, 3, 3, 563, 2551, 7621]
    ⟨p2, p2, p3, p3, p563, p2551, p7621⟩ (by decide +kernel)

theorem p394121539619 : Nat.Prime 394121539619 :=
  certified 394121539619 2 39 [2, 58549, 3365741]
    ⟨p2, p58549, p3365741⟩ (by decide +kernel)

theorem p394131584179 : Nat.Prime 394131584179 :=
  certified 394131584179 2 39 [2, 3, 3, 17, 29, 59, 631, 1193]
    ⟨p2, p3, p3, p17, p29, p59, p631, p1193⟩ (by decide +kernel)

theorem p394272223909 : Nat.Prime 394272223909 :=
  certified 394272223909 10 39 [2, 2, 3, 173, 1933, 98251]
    ⟨p2, p2, p3, p173, p1933, p98251⟩ (by decide +kernel)

theorem p394282270559 : Nat.Prime 394282270559 :=
  certified 394282270559 7 39 [2, 11, 17921921389]
    ⟨p2, p11, p17921921389⟩ (by decide +kernel)

theorem p394335017513 : Nat.Prime 394335017513 :=
  certified 394335017513 3 39 [2, 2, 2, 37, 4243, 313979]
    ⟨p2, p2, p2, p37, p4243, p313979⟩ (by decide +kernel)

theorem p394350088721 : Nat.Prime 394350088721 :=
  certified 394350088721 3 39 [2, 2, 2, 2, 5, 7, 8971, 78497]
    ⟨p2, p2, p2, p2, p5, p7, p8971, p78497⟩ (by decide +kernel)

theorem p394400328107 : Nat.Prime 394400328107 :=
  certified 394400328107 2 39 [2, 29, 83, 109, 751631]
    ⟨p2, p29, p83, p109, p751631⟩ (by decide +kernel)

theorem p394410376417 : Nat.Prime 394410376417 :=
  certified 394410376417 5 39 [2, 2, 2, 2, 2, 3, 7, 19, 787, 39251]
    ⟨p2, p2, p2, p2, p2, p3, p7, p19, p787, p39251⟩ (by decide +kernel)

theorem p394423564879 : Nat.Prime 394423564879 :=
  certified 394423564879 6 39 [2, 3, 3, 7, 29, 1061, 101737]
    ⟨p2, p3, p3, p7, p29, p1061, p101737⟩ (by decide +kernel)

theorem p394448058523 : Nat.Prime 394448058523 :=
  certified 394448058523 2 39 [2, 3, 3, 7, 7, 101, 4427921]
    ⟨p2, p3, p3, p7, p7, p101, p4427921⟩ (by decide +kernel)

theorem p394500816629 : Nat.Prime 394500816629 :=
  certified 394500816629 2 39 [2, 2, 43, 1721, 1332719]
    ⟨p2, p2, p43, p1721, p1332719⟩ (by decide +kernel)

theorem p394543528117 : Nat.Prime 394543528117 :=
  certified 394543528117 6 39 [2, 2, 3, 32878627343]
    ⟨p2, p2, p3, p32878627343⟩ (by decide +kernel)

theorem p394613881481 : Nat.Prime 394613881481 :=
  certified 394613881481 11 39 [2, 2, 2, 5, 7, 7, 13, 37, 641, 653]
    ⟨p2, p2, p2, p5, p7, p7, p13, p37, p641, p653⟩ (by decide +kernel)

theorem p394621419659 : Nat.Prime 394621419659 :=
  certified 394621419659 2 39 [2, 691, 285543719]
    ⟨p2, p691, p285543719⟩ (by decide +kernel)

theorem p394656598909 : Nat.Prime 394656598909 :=
  certified 394656598909 10 39 [2, 2, 3, 3, 11, 13, 76662121]
    ⟨p2, p2, p3, p3, p11, p13, p76662121⟩ (by decide +kernel)

theorem p394659111577 : Nat.Prime 394659111577 :=
  certified 394659111577 5 39 [2, 2, 2, 3, 139, 3547, 33353]
    ⟨p2, p2, p2, p3, p139, p3547, p33353⟩ (by decide +kernel)

theorem p394674189191 : Nat.Prime 394674189191 :=
  certified 394674189191 14 39 [2, 5, 457, 5827, 14821]
    ⟨p2, p5, p457, p5827, p14821⟩ (by decide +kernel)

theorem p394719422837 : Nat.Prime 394719422837 :=
  certified 394719422837 2 39 [2, 2, 41, 683, 3523903]
    ⟨p2, p2, p41, p683, p3523903⟩ (by decide +kernel)

theorem p394784765741 : Nat.Prime 394784765741 :=
  certified 394784765741 2 39 [2, 2, 5, 128221, 153947]
    ⟨p2, p2, p5, p128221, p153947⟩ (by decide +kernel)

theorem p394811783929 : Nat.Prime 394811783929 :=
  certified 394811783929 7 39 [2, 2, 2, 3, 3, 3, 17, 23, 1607, 2909]
    ⟨p2, p2, p2, p3, p3, p3, p17, p23, p1607, p2909⟩ (by decide +kernel)

theorem p394920494107 : Nat.Prime 394920494107 :=
  certified 394920494107 2 39 [2, 3, 191, 509, 677029]
    ⟨p2, p3, p191, p509, p677029⟩ (by decide +kernel)

theorem p394995908183 : Nat.Prime 394995908183 :=
  certified 394995908183 5 39 [2, 29, 37, 953, 193139]
    ⟨p2, p29, p37, p953, p193139⟩ (by decide +kernel)

theorem p395003448023 : Nat.Prime 395003448023 :=
  certified 395003448023 5 39 [2, 11743, 16818677]
    ⟨p2, p11743, p16818677⟩ (by decide +kernel)

theorem p395088930193 : Nat.Prime 395088930193 :=
  certified 395088930193 5 39 [2, 2, 2, 2, 3, 11, 131, 2381, 2399]
    ⟨p2, p2, p2, p2, p3, p11, p131, p2381, p2399⟩ (by decide +kernel)

theorem p395126645279 : Nat.Prime 395126645279 :=
  certified 395126645279 7 39 [2, 71, 2593, 1073113]
    ⟨p2, p71, p2593, p1073113⟩ (by decide +kernel)

theorem p395237285033 : Nat.Prime 395237285033 :=
  certified 395237285033 3 39 [2, 2, 2, 23, 73, 79, 173, 2153]
    ⟨p2, p2, p2, p23, p73, p79, p173, p2153⟩ (by decide +kernel)

theorem p395262432361 : Nat.Prime 395262432361 :=
  certified 395262432361 7 39 [2, 2, 2, 3, 3, 5, 3617, 303553]
    ⟨p2, p2, p2, p3, p3, p5, p3617, p303553⟩ (by decide +kernel)

theorem p395275006657 : Nat.Prime 395275006657 :=
  certified 395275006657 7 39 [2, 2, 2, 2, 2, 2, 3, 3, 37, 59, 314357]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p37, p59, p314357⟩ (by decide +kernel)

theorem p395365545907 : Nat.Prime 395365545907 :=
  certified 395365545907 2 39 [2, 3, 17, 1741, 2226383]
    ⟨p2, p3, p17, p1741, p2226383⟩ (by decide +kernel)

theorem p395403273719 : Nat.Prime 395403273719 :=
  certified 395403273719 11 39 [2, 59, 829, 4042069]
    ⟨p2, p59, p829, p4042069⟩ (by decide +kernel)

theorem p395413334573 : Nat.Prime 395413334573 :=
  certified 395413334573 2 39 [2, 2, 17, 9949, 584471]
    ⟨p2, p2, p17, p9949, p584471⟩ (by decide +kernel)

theorem p395486281109 : Nat.Prime 395486281109 :=
  certified 395486281109 2 39 [2, 2, 167, 8737, 67763]
    ⟨p2, p2, p167, p8737, p67763⟩ (by decide +kernel)

theorem p395526529897 : Nat.Prime 395526529897 :=
  certified 395526529897 10 39 [2, 2, 2, 3, 19, 867382741]
    ⟨p2, p2, p2, p3, p19, p867382741⟩ (by decide +kernel)

theorem p395561749801 : Nat.Prime 395561749801 :=
  certified 395561749801 17 39 [2, 2, 2, 3, 5, 5, 7, 599, 157231]
    ⟨p2, p2, p2, p3, p5, p5, p7, p599, p157231⟩ (by decide +kernel)

theorem p395588224679 : Nat.Prime 395588224679 :=
  certified 395588224679 7 39 [2, 79, 179, 479, 29201]
    ⟨p2, p79, p179, p479, p29201⟩ (by decide +kernel)

theorem p395637225947 : Nat.Prime 395637225947 :=
  certified 395637225947 2 39 [2, 47, 59, 71337401]
    ⟨p2, p47, p59, p71337401⟩ (by decide +kernel)

theorem p395654838101 : Nat.Prime 395654838101 :=
  certified 395654838101 3 39 [2, 2, 5, 5, 109, 36298609]
    ⟨p2, p2, p5, p5, p109, p36298609⟩ (by decide +kernel)

theorem p395669934521 : Nat.Prime 395669934521 :=
  certified 395669934521 6 39 [2, 2, 2, 5, 7, 4493, 314513]
    ⟨p2, p2, p2, p5, p7, p4493, p314513⟩ (by decide +kernel)

theorem p395742904517 : Nat.Prime 395742904517 :=
  certified 395742904517 2 39 [2, 2, 631, 156791959]
    ⟨p2, p2, p631, p156791959⟩ (by decide +kernel)

theorem p395813364601 : Nat.Prime 395813364601 :=
  certified 395813364601 11 39 [2, 2, 2, 3, 5, 5, 103, 509, 12583]
    ⟨p2, p2, p2, p3, p5, p5, p103, p509, p12583⟩ (by decide +kernel)

theorem p395820914371 : Nat.Prime 395820914371 :=
  certified 395820914371 2 39 [2, 3, 5, 7, 1884861497]
    ⟨p2, p3, p5, p7, p1884861497⟩ (by decide +kernel)

theorem p395844436649 : Nat.Prime 395844436649 :=
  certified 395844436649 3 39 [2, 2, 2, 101, 489906481]
    ⟨p2, p2, p2, p101, p489906481⟩ (by decide +kernel)

theorem p395863697149 : Nat.Prime 395863697149 :=
  certified 395863697149 6 39 [2, 2, 3, 32988641429]
    ⟨p2, p2, p3, p32988641429⟩ (by decide +kernel)

theorem p395898965767 : Nat.Prime 395898965767 :=
  certified 395898965767 3 39 [2, 3, 3, 3, 461, 15903389]
    ⟨p2, p3, p3, p3, p461, p15903389⟩ (by decide +kernel)

theorem p395946752987 : Nat.Prime 395946752987 :=
  certified 395946752987 2 39 [2, 285767, 692779]
    ⟨p2, p285767, p692779⟩ (by decide +kernel)

theorem p395954303947 : Nat.Prime 395954303947 :=
  certified 395954303947 3 39 [2, 3, 173, 5737, 66491]
    ⟨p2, p3, p173, p5737, p66491⟩ (by decide +kernel)

theorem p395994576953 : Nat.Prime 395994576953 :=
  certified 395994576953 5 39 [2, 2, 2, 13, 24203, 157321]
    ⟨p2, p2, p2, p13, p24203, p157321⟩ (by decide +kernel)

theorem p396067576909 : Nat.Prime 396067576909 :=
  certified 396067576909 2 39 [2, 2, 3, 29, 1733, 656737]
    ⟨p2, p2, p3, p29, p1733, p656737⟩ (by decide +kernel)

theorem p396082681177 : Nat.Prime 396082681177 :=
  certified 396082681177 5 39 [2, 2, 2, 3, 7, 7, 13, 13, 19, 104891]
    ⟨p2, p2, p2, p3, p7, p7, p13, p13, p19, p104891⟩ (by decide +kernel)

theorem p396107855639 : Nat.Prime 396107855639 :=
  certified 396107855639 11 39 [2, 11, 18004902529]
    ⟨p2, p11, p18004902529⟩ (by decide +kernel)

theorem p396120442709 : Nat.Prime 396120442709 :=
  certified 396120442709 2 39 [2, 2, 127, 779764651]
    ⟨p2, p2, p127, p779764651⟩ (by decide +kernel)

theorem p396145618777 : Nat.Prime 396145618777 :=
  certified 396145618777 5 39 [2, 2, 2, 3, 3, 73, 479, 157349]
    ⟨p2, p2, p2, p3, p3, p73, p479, p157349⟩ (by decide +kernel)

theorem p396158205767 : Nat.Prime 396158205767 :=
  certified 396158205767 5 39 [2, 107, 1851206569]
    ⟨p2, p107, p1851206569⟩ (by decide +kernel)

theorem p396193302929 : Nat.Prime 396193302929 :=
  certified 396193302929 3 39 [2, 2, 2, 2, 29, 1499, 569623]
    ⟨p2, p2, p2, p2, p29, p1499, p569623⟩ (by decide +kernel)

theorem p396286617149 : Nat.Prime 396286617149 :=
  certified 396286617149 2 39 [2, 2, 83, 25237, 47297]
    ⟨p2, p2, p83, p25237, p47297⟩ (by decide +kernel)

theorem p396325502887 : Nat.Prime 396325502887 :=
  certified 396325502887 3 39 [2, 3, 19, 37, 4751, 19777]
    ⟨p2, p3, p19, p37, p4751, p19777⟩ (by decide +kernel)

theorem p396384827269 : Nat.Prime 396384827269 :=
  certified 396384827269 2 39 [2, 2, 3, 33032068939]
    ⟨p2, p2, p3, p33032068939⟩ (by decide +kernel)

theorem p396387345481 : Nat.Prime 396387345481 :=
  certified 396387345481 17 39 [2, 2, 2, 3, 5, 7, 43, 1499, 7321]
    ⟨p2, p2, p2, p3, p5, p7, p43, p1499, p7321⟩ (by decide +kernel)

theorem p396407492857 : Nat.Prime 396407492857 :=
  certified 396407492857 7 39 [2, 2, 2, 3, 3, 17489, 314807]
    ⟨p2, p2, p2, p3, p3, p17489, p314807⟩ (by decide +kernel)

theorem p396417566669 : Nat.Prime 396417566669 :=
  certified 396417566669 2 39 [2, 2, 145799, 679733]
    ⟨p2, p2, p145799, p679733⟩ (by decide +kernel)

theorem p396425121949 : Nat.Prime 396425121949 :=
  certified 396425121949 6 39 [2, 2, 3, 3, 3, 3, 367, 659, 5059]
    ⟨p2, p2, p3, p3, p3, p3, p367, p659, p5059⟩ (by decide +kernel)

theorem p396500676479 : Nat.Prime 396500676479 :=
  certified 396500676479 13 39 [2, 9733, 20368883]
    ⟨p2, p9733, p20368883⟩ (by decide +kernel)

theorem p396508236541 : Nat.Prime 396508236541 :=
  certified 396508236541 2 39 [2, 2, 3, 5, 13, 43, 281, 42071]
    ⟨p2, p2, p3, p5, p13, p43, p281, p42071⟩ (by decide +kernel)

theorem p396568689157 : Nat.Prime 396568689157 :=
  certified 396568689157 2 39 [2, 2, 3, 3, 3, 6977, 526291]
    ⟨p2, p2, p3, p3, p3, p6977, p526291⟩ (by decide +kernel)

theorem p396576246037 : Nat.Prime 396576246037 :=
  certified 396576246037 2 39 [2, 2, 3, 33048020503]
    ⟨p2, p2, p3, p33048020503⟩ (by decide +kernel)

theorem p396612142207 : Nat.Prime 396612142207 :=
  certified 396612142207 5 39 [2, 3, 7, 19, 16573, 29989]
    ⟨p2, p3, p7, p19, p16573, p29989⟩ (by decide +kernel)

theorem p396702204637 : Nat.Prime 396702204637 :=
  certified 396702204637 2 39 [2, 2, 3, 33058517053]
    ⟨p2, p2, p3, p33058517053⟩ (by decide +kernel)

theorem p396724879297 : Nat.Prime 396724879297 :=
  certified 396724879297 5 39 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 314933]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p3, p3, p3, p3, p3, p3, p314933⟩ (by decide +kernel)

theorem p396770230589 : Nat.Prime 396770230589 :=
  certified 396770230589 2 39 [2, 2, 127, 781043761]
    ⟨p2, p2, p127, p781043761⟩ (by decide +kernel)

theorem p396806135549 : Nat.Prime 396806135549 :=
  certified 396806135549 2 39 [2, 2, 23, 41, 167, 629927]
    ⟨p2, p2, p23, p41, p167, p629927⟩ (by decide +kernel)

theorem p396823143659 : Nat.Prime 396823143659 :=
  certified 396823143659 2 39 [2, 1091, 181862119]
    ⟨p2, p1091, p181862119⟩ (by decide +kernel)

theorem p396853381307 : Nat.Prime 396853381307 :=
  certified 396853381307 2 39 [2, 3677, 53964289]
    ⟨p2, p3677, p53964289⟩ (by decide +kernel)

theorem p396919530193 : Nat.Prime 396919530193 :=
  certified 396919530193 5 39 [2, 2, 2, 2, 3, 1423, 5811073]
    ⟨p2, p2, p2, p2, p3, p1423, p5811073⟩ (by decide +kernel)

theorem p396921420101 : Nat.Prime 396921420101 :=
  certified 396921420101 2 39 [2, 2, 5, 5, 43, 67, 67, 20563]
    ⟨p2, p2, p5, p5, p43, p67, p67, p20563⟩ (by decide +kernel)

theorem p396928980521 : Nat.Prime 396928980521 :=
  certified 396928980521 3 39 [2, 2, 2, 5, 17, 17, 109, 315013]
    ⟨p2, p2, p2, p5, p17, p17, p109, p315013⟩ (by decide +kernel)

theorem p396942211117 : Nat.Prime 396942211117 :=
  certified 396942211117 2 39 [2, 2, 3, 3, 11, 37, 43, 89, 7079]
    ⟨p2, p2, p3, p3, p11, p37, p43, p89, p7079⟩ (by decide +kernel)

theorem p396954181829 : Nat.Prime 396954181829 :=
  certified 396954181829 2 39 [2, 2, 887, 111881111]
    ⟨p2, p2, p887, p111881111⟩ (by decide +kernel)

theorem p397034831447 : Nat.Prime 397034831447 :=
  certified 397034831447 5 39 [2, 11, 2543, 7096751]
    ⟨p2, p11, p2543, p7096751⟩ (by decide +kernel)

theorem p397110447869 : Nat.Prime 397110447869 :=
  certified 397110447869 2 39 [2, 2, 202393, 490519]
    ⟨p2, p2, p202393, p490519⟩ (by decide +kernel)

theorem p397112968517 : Nat.Prime 397112968517 :=
  certified 397112968517 2 39 [2, 2, 11, 179, 50420641]
    ⟨p2, p2, p11, p179, p50420641⟩ (by decide +kernel)

theorem p397148258629 : Nat.Prime 397148258629 :=
  certified 397148258629 2 39 [2, 2, 3, 3, 3, 11, 709, 471509]
    ⟨p2, p2, p3, p3, p3, p11, p709, p471509⟩ (by decide +kernel)

theorem p397211281001 : Nat.Prime 397211281001 :=
  certified 397211281001 3 39 [2, 2, 2, 5, 5, 5, 2521, 157561]
    ⟨p2, p2, p2, p5, p5, p5, p2521, p157561⟩ (by decide +kernel)

theorem p397231449157 : Nat.Prime 397231449157 :=
  certified 397231449157 5 39 [2, 2, 3, 3, 23, 479748127]
    ⟨p2, p2, p3, p3, p23, p479748127⟩ (by decide +kernel)

theorem p397286914237 : Nat.Prime 397286914237 :=
  certified 397286914237 5 39 [2, 2, 3, 11287, 2933219]
    ⟨p2, p2, p3, p11287, p2933219⟩ (by decide +kernel)

theorem p397339861739 : Nat.Prime 397339861739 :=
  certified 397339861739 2 39 [2, 19, 71399, 146449]
    ⟨p2, p19, p71399, p146449⟩ (by decide +kernel)

theorem p397445767321 : Nat.Prime 397445767321 :=
  certified 397445767321 17 39 [2, 2, 2, 3, 5, 7, 19, 79, 315223]
    ⟨p2, p2, p2, p3, p5, p7, p19, p79, p315223⟩ (by decide +kernel)

theorem p397488637921 : Nat.Prime 397488637921 :=
  certified 397488637921 26 39 [2, 2, 2, 2, 2, 3, 5, 11, 37, 71, 28657]
    ⟨p2, p2, p2, p2, p2, p3, p5, p11, p37, p71, p28657⟩ (by decide +kernel)

theorem p397506291337 : Nat.Prime 397506291337 :=
  certified 397506291337 10 39 [2, 2, 2, 3, 3, 7, 11, 23, 89, 35027]
    ⟨p2, p2, p2, p3, p3, p7, p11, p23, p89, p35027⟩ (by decide +kernel)

theorem p397521422953 : Nat.Prime 397521422953 :=
  certified 397521422953 5 39 [2, 2, 2, 3, 47, 352412609]
    ⟨p2, p2, p2, p3, p47, p352412609⟩ (by decide +kernel)

theorem p397639964549 : Nat.Prime 397639964549 :=
  certified 397639964549 2 39 [2, 2, 43, 67, 34505377]
    ⟨p2, p2, p43, p67, p34505377⟩ (by decide +kernel)

theorem p397652728199 : Nat.Prime 397652728199 :=
  certified 397652728199 11 39 [2, 11, 89, 6329, 32089]
    ⟨p2, p11, p89, p6329, p32089⟩ (by decide +kernel)

theorem p397672755749 : Nat.Prime 397672755749 :=
  certified 397672755749 2 39 [2, 2, 17, 353, 2179, 7603]
    ⟨p2, p2, p17, p353, p2179, p7603⟩ (by decide +kernel)

theorem p397783751389 : Nat.Prime 397783751389 :=
  certified 397783751389 6 39 [2, 2, 3, 43, 770898743]
    ⟨p2, p2, p3, p43, p770898743⟩ (by decide +kernel)

theorem p397806456793 : Nat.Prime 397806456793 :=
  certified 397806456793 10 39 [2, 2, 2, 3, 23, 13711, 52561]
    ⟨p2, p2, p2, p3, p23, p13711, p52561⟩ (by decide +kernel)

theorem p397824117269 : Nat.Prime 397824117269 :=
  certified 397824117269 2 39 [2, 2, 3823, 26015179]
    ⟨p2, p2, p3823, p26015179⟩ (by decide +kernel)

theorem p397982762279 : Nat.Prime 397982762279 :=
  certified 397982762279 7 39 [2, 71, 2802695509]
    ⟨p2, p71, p2802695509⟩ (by decide +kernel)

theorem p398036071799 : Nat.Prime 398036071799 :=
  certified 398036071799 7 39 [2, 27073, 7351163]
    ⟨p2, p27073, p7351163⟩ (by decide +kernel)

theorem p398043642553 : Nat.Prime 398043642553 :=
  certified 398043642553 5 39 [2, 2, 2, 3, 103, 3299, 48809]
    ⟨p2, p2, p2, p3, p103, p3299, p48809⟩ (by decide +kernel)

theorem p398058784549 : Nat.Prime 398058784549 :=
  certified 398058784549 2 39 [2, 2, 3, 23, 43, 829, 40459]
    ⟨p2, p2, p3, p23, p43, p829, p40459⟩ (by decide +kernel)

theorem p398164785841 : Nat.Prime 398164785841 :=
  certified 398164785841 17 39 [2, 2, 2, 2, 3, 3, 3, 3, 5, 19, 41, 78877]
    ⟨p2, p2, p2, p2, p3, p3, p3, p3, p5, p19, p41, p78877⟩ (by decide +kernel)

theorem p398177406073 : Nat.Prime 398177406073 :=
  certified 398177406073 5 39 [2, 2, 2, 3, 3, 3, 5407, 340931]
    ⟨p2, p2, p2, p3, p3, p3, p5407, p340931⟩ (by decide +kernel)

theorem p398354109221 : Nat.Prime 398354109221 :=
  certified 398354109221 2 39 [2, 2, 5, 17, 1171629733]
    ⟨p2, p2, p5, p17, p1171629733⟩ (by decide +kernel)

theorem p398376831071 : Nat.Prime 398376831071 :=
  certified 398376831071 7 39 [2, 5, 3727, 10688941]
    ⟨p2, p5, p3727, p10688941⟩ (by decide +kernel)

theorem p398389454759 : Nat.Prime 398389454759 :=
  certified 398389454759 7 39 [2, 17783, 11201413]
    ⟨p2, p17783, p11201413⟩ (by decide +kernel)

theorem p398450050417 : Nat.Prime 398450050417 :=
  certified 398450050417 5 39 [2, 2, 2, 2, 3, 3, 11, 797, 315617]
    ⟨p2, p2, p2, p2, p3, p3, p11, p797, p315617⟩ (by decide +kernel)

theorem p398529753487 : Nat.Prime 398529753487 :=
  certified 398529753487 3 39 [2, 3, 43, 5743, 268969]
    ⟨p2, p3, p43, p5743, p268969⟩ (by decide +kernel)

theorem p398611661353 : Nat.Prime 398611661353 :=
  certified 398611661353 5 39 [2, 2, 2, 3, 16608819223]
    ⟨p2, p2, p2, p3, p16608819223⟩ (by decide +kernel)

theorem p398616712267 : Nat.Prime 398616712267 :=
  certified 398616712267 2 39 [2, 3, 17, 269, 593, 24499]
    ⟨p2, p3, p17, p269, p593, p24499⟩ (by decide +kernel)

theorem p398649543673 : Nat.Prime 398649543673 :=
  certified 398649543673 5 39 [2, 2, 2, 3, 167, 1237, 80407]
    ⟨p2, p2, p2, p3, p167, p1237, p80407⟩ (by decide +kernel)

theorem p398664697181 : Nat.Prime 398664697181 :=
  certified 398664697181 10 39 [2, 2, 5, 17, 17, 17, 89, 45587]
    ⟨p2, p2, p5, p17, p17, p17, p89, p45587⟩ (by decide +kernel)

theorem p398737942753 : Nat.Prime 398737942753 :=
  certified 398737942753 5 39 [2, 2, 2, 2, 2, 3, 47, 2417, 36563]
    ⟨p2, p2, p2, p2, p2, p3, p47, p2417, p36563⟩ (by decide +kernel)

theorem p398740468661 : Nat.Prime 398740468661 :=
  certified 398740468661 3 39 [2, 2, 5, 467, 42691699]
    ⟨p2, p2, p5, p467, p42691699⟩ (by decide +kernel)

theorem p398755623829 : Nat.Prime 398755623829 :=
  certified 398755623829 2 39 [2, 2, 3, 23, 1444766753]
    ⟨p2, p2, p3, p23, p1444766753⟩ (by decide +kernel)

theorem p398838982357 : Nat.Prime 398838982357 :=
  certified 398838982357 5 39 [2, 2, 3, 3, 127, 5209, 16747]
    ⟨p2, p2, p3, p3, p127, p5209, p16747⟩ (by decide +kernel)

theorem p398866770479 : Nat.Prime 398866770479 :=
  certified 398866770479 7 39 [2, 11, 2089, 8678941]
    ⟨p2, p11, p2089, p8678941⟩ (by decide +kernel)

theorem p398897081269 : Nat.Prime 398897081269 :=
  certified 398897081269 10 39 [2, 2, 3, 7, 97, 48956441]
    ⟨p2, p2, p3, p7, p97, p48956441⟩ (by decide +kernel)

theorem p399018359029 : Nat.Prime 399018359029 :=
  certified 399018359029 2 39 [2, 2, 3, 33251529919]
    ⟨p2, p2, p3, p33251529919⟩ (by decide +kernel)

theorem p399046784989 : Nat.Prime 399046784989 :=
  certified 399046784989 7 39 [2, 2, 3, 67, 7573, 65539]
    ⟨p2, p2, p3, p67, p7573, p65539⟩ (by decide +kernel)

theorem p399058787497 : Nat.Prime 399058787497 :=
  certified 399058787497 5 39 [2, 2, 2, 3, 61, 257, 863, 1229]
    ⟨p2, p2, p2, p3, p61, p257, p863, p1229⟩ (by decide +kernel)

theorem p399094164113 : Nat.Prime 399094164113 :=
  certified 399094164113 3 39 [2, 2, 2, 2, 7, 29, 73, 389, 4327]
    ⟨p2, p2, p2, p2, p7, p29, p73, p389, p4327⟩ (by decide +kernel)

theorem p399111852947 : Nat.Prime 399111852947 :=
  certified 399111852947 2 39 [2, 131, 1523327683]
    ⟨p2, p131, p1523327683⟩ (by decide +kernel)

theorem p399157340509 : Nat.Prime 399157340509 :=
  certified 399157340509 6 39 [2, 2, 3, 3, 3, 29221, 126481]
    ⟨p2, p2, p3, p3, p3, p29221, p126481⟩ (by decide +kernel)

theorem p399192720961 : Nat.Prime 399192720961 :=
  certified 399192720961 17 39 [2, 2, 2, 2, 2, 2, 3, 5, 11, 29, 359, 3631]
    ⟨p2, p2, p2, p2, p2, p2, p3, p5, p11, p29, p359, p3631⟩ (by decide +kernel)

theorem p399225576647 : Nat.Prime 399225576647 :=
  certified 399225576647 5 39 [2, 13, 251, 61174621]
    ⟨p2, p13, p251, p61174621⟩ (by decide +kernel)

theorem p399238213607 : Nat.Prime 399238213607 :=
  certified 399238213607 5 39 [2, 107, 157, 661, 17977]
    ⟨p2, p107, p157, p661, p17977⟩ (by decide +kernel)

theorem p399248323277 : Nat.Prime 399248323277 :=
  certified 399248323277 3 39 [2, 2, 11, 79, 114858551]
    ⟨p2, p2, p11, p79, p114858551⟩ (by decide +kernel)

theorem p399266647489 : Nat.Prime 399266647489 :=
  certified 399266647489 11 39 [2, 2, 2, 2, 2, 2, 3, 3, 23, 83, 331, 1097]
    ⟨p2, p2, p2, p2, p2, p2, p3, p3, p23, p83, p331, p1097⟩ (by decide +kernel)

theorem p399283708301 : Nat.Prime 399283708301 :=
  certified 399283708301 2 39 [2, 2, 5, 5, 3992837083]
    ⟨p2, p2, p5, p5, p3992837083⟩ (by decide +kernel)

theorem p399298872197 : Nat.Prime 399298872197 :=
  certified 399298872197 2 39 [2, 2, 7, 137, 977, 106543]
    ⟨p2, p2, p7, p137, p977, p106543⟩ (by decide +kernel)

theorem p399311416793 : Nat.Prime 399311416793 :=
  certified 399311416793 3 39 [2, 2, 2, 49913927099]
    ⟨p2, p2, p2, p49913927099⟩ (by decide +kernel)

theorem p399336788749 : Nat.Prime 399336788749 :=
  certified 399336788749 7 39 [2, 2, 3, 23, 4397, 329059]
    ⟨p2, p2, p3, p23, p4397, p329059⟩ (by decide +kernel)

theorem p399407568149 : Nat.Prime 399407568149 :=
  certified 399407568149 2 39 [2, 2, 99851892037]
    ⟨p2, p2, p99851892037⟩ (by decide +kernel)

theorem p399441064177 : Nat.Prime 399441064177 :=
  certified 399441064177 5 39 [2, 2, 2, 2, 3, 3, 3, 7, 11, 19, 67, 9433]
    ⟨p2, p2, p2, p2, p3, p3, p3, p7, p11, p19, p67, p9433⟩ (by decide +kernel)

theorem p399504469979 : Nat.Prime 399504469979 :=
  certified 399504469979 2 39 [2, 1609, 2719, 45659]
    ⟨p2, p1609, p2719, p45659⟩ (by decide +kernel)

theorem p399536503469 : Nat.Prime 399536503469 :=
  certified 399536503469 2 39 [2, 2, 809, 123466163]
    ⟨p2, p2, p809, p123466163⟩ (by decide +kernel)

theorem p399551674013 : Nat.Prime 399551674013 :=
  certified 399551674013 2 39 [2, 2, 337, 296403319]
    ⟨p2, p2, p337, p296403319⟩ (by decide +kernel)

theorem p399662931719 : Nat.Prime 399662931719 :=
  certified 399662931719 7 39 [2, 5101, 5231, 7489]
    ⟨p2, p5101, p5231, p7489⟩ (by decide +kernel)

theorem p399703392779 : Nat.Prime 399703392779 :=
  certified 399703392779 2 39 [2, 1789, 111711401]
    ⟨p2, p1789, p111711401⟩ (by decide +kernel)

theorem p399716037317 : Nat.Prime 399716037317 :=
  certified 399716037317 2 39 [2, 2, 1259, 79371731]
    ⟨p2, p2, p1259, p79371731⟩ (by decide +kernel)

theorem p399741326993 : Nat.Prime 399741326993 :=
  certified 399741326993 3 39 [2, 2, 2, 2, 7, 45161, 79031]
    ⟨p2, p2, p2, p2, p7, p45161, p79031⟩ (by decide +kernel)

theorem p399761558473 : Nat.Prime 399761558473 :=
  certified 399761558473 5 39 [2, 2, 2, 3, 541, 839, 36697]
    ⟨p2, p2, p2, p3, p541, p839, p36697⟩ (by decide +kernel)

theorem p399769146521 : Nat.Prime 399769146521 :=
  certified 399769146521 7 39 [2, 2, 2, 5, 23, 31, 2749, 5099]
    ⟨p2, p2, p2, p5, p23, p31, p2749, p5099⟩ (by decide +kernel)

theorem p399802025377 : Nat.Prime 399802025377 :=
  certified 399802025377 14 39 [2, 2, 2, 2, 2, 3, 3, 13, 83, 293, 4391]
    ⟨p2, p2, p2, p2, p2, p3, p3, p13, p83, p293, p4391⟩ (by decide +kernel)

theorem p399829847033 : Nat.Prime 399829847033 :=
  certified 399829847033 3 39 [2, 2, 2, 7, 11, 467, 677, 2053]
    ⟨p2, p2, p2, p7, p11, p467, p677, p2053⟩ (by decide +kernel)

theorem p399832375801 : Nat.Prime 399832375801 :=
  certified 399832375801 7 39 [2, 2, 2, 3, 5, 5, 11, 11, 13, 67, 6323]
    ⟨p2, p2, p2, p3, p5, p5, p11, p11, p13, p67, p6323⟩ (by decide +kernel)

theorem p399839964197 : Nat.Prime 399839964197 :=
  certified 399839964197 2 39 [2, 2, 9901, 10095949]
    ⟨p2, p2, p9901, p10095949⟩ (by decide +kernel)

theorem p399849579539 : Nat.Prime 399849579539 :=
  certified 399849579539 2 39 [2, 22349, 8945581]
    ⟨p2, p22349, p8945581⟩ (by decide +kernel)

theorem p399887390321 : Nat.Prime 399887390321 :=
  certified 399887390321 6 39 [2, 2, 2, 2, 5, 11, 3593, 126473]
    ⟨p2, p2, p2, p2, p5, p11, p3593, p126473⟩ (by decide +kernel)

theorem p399905729159 : Nat.Prime 399905729159 :=
  certified 399905729159 29 39 [2, 13, 181, 6121, 13883]
    ⟨p2, p13, p181, p6121, p13883⟩ (by decide +kernel)

theorem p399915847313 : Nat.Prime 399915847313 :=
  certified 399915847313 3 39 [2, 2, 2, 2, 137, 577, 316193]
    ⟨p2, p2, p2, p2, p137, p577, p316193⟩ (by decide +kernel)

theorem p400060044913 : Nat.Prime 400060044913 :=
  certified 400060044913 15 39 [2, 2, 2, 2, 3, 11, 61, 3001, 4139]
    ⟨p2, p2, p2, p2, p3, p11, p61, p3001, p4139⟩ (by decide +kernel)

theorem p400082815421 : Nat.Prime 400082815421 :=
  certified 400082815421 2 39 [2, 2, 5, 17, 2731, 430873]
    ⟨p2, p2, p5, p17, p2731, p430873⟩ (by decide +kernel)

theorem p400101800309 : Nat.Prime 400101800309 :=
  certified 400101800309 2 39 [2, 2, 7, 809, 2293, 7703]
    ⟨p2, p2, p7, p809, p2293, p7703⟩ (by decide +kernel)

theorem p400133418667 : Nat.Prime 400133418667 :=
  certified 400133418667 2 39 [2, 3, 19, 57793, 60733]
    ⟨p2, p3, p19, p57793, p60733⟩ (by decide +kernel)

theorem p400171373219 : Nat.Prime 400171373219 :=
  certified 400171373219 2 39 [2, 19, 83, 109, 113, 10301]
    ⟨p2, p19, p83, p109, p113, p10301⟩ (by decide +kernel)

theorem p400287778481 : Nat.Prime 400287778481 :=
  certified 400287778481 6 39 [2, 2, 2, 2, 5, 15817, 316343]
    ⟨p2, p2, p2, p2, p5, p15817, p316343⟩ (by decide +kernel)

theorem p400308024593 : Nat.Prime 400308024593 :=
  certified 400308024593 3 39 [2, 2, 2, 2, 7, 43, 1051, 79087]
    ⟨p2, p2, p2, p2, p7, p43, p1051, p79087⟩ (by decide +kernel)

theorem p400314729389 : Nat.Prime 400314729389 :=
  certified 400314729389 2 39 [2, 2, 7, 137, 859, 121487]
    ⟨p2, p2, p7, p137, p859, p121487⟩ (by decide +kernel)

theorem p400406731721 : Nat.Prime 400406731721 :=
  certified 400406731721 3 39 [2, 2, 2, 5, 17, 29, 37, 503, 1091]
    ⟨p2, p2, p2, p5, p17, p29, p37, p503, p1091⟩ (by decide +kernel)

theorem p400485199913 : Nat.Prime 400485199913 :=
  certified 400485199913 5 39 [2, 2, 2, 7, 17, 2659, 158209]
    ⟨p2, p2, p2, p7, p17, p2659, p158209⟩ (by decide +kernel)

theorem p400490262647 : Nat.Prime 400490262647 :=
  certified 400490262647 5 39 [2, 47, 3457, 1232437]
    ⟨p2, p47, p3457, p1232437⟩ (by decide +kernel)

theorem p400500387979 : Nat.Prime 400500387979 :=
  certified 400500387979 14 39 [2, 3, 311, 1117, 192149]
    ⟨p2, p3, p311, p1117, p192149⟩ (by decide +kernel)

theorem p400558612429 : Nat.Prime 400558612429 :=
  certified 400558612429 6 39 [2, 2, 3, 3, 3, 13, 37, 7710761]
    ⟨p2, p2, p3, p3, p3, p13, p37, p7710761⟩ (by decide +kernel)

theorem p400576333877 : Nat.Prime 400576333877 :=
  certified 400576333877 2 39 [2, 2, 89, 401, 2806021]
    ⟨p2, p2, p89, p401, p2806021⟩ (by decide +kernel)

theorem p400611777659 : Nat.Prime 400611777659 :=
  certified 400611777659 2 39 [2, 53, 503, 1877, 4003]
    ⟨p2, p53, p503, p1877, p4003⟩ (by decide +kernel)

theorem p400652286821 : Nat.Prime 400652286821 :=
  certified 400652286821 2 39 [2, 2, 5, 1171, 17107271]
    ⟨p2, p2, p5, p1171, p17107271⟩ (by decide +kernel)

theorem p400672542161 : Nat.Prime 400672542161 :=
  certified 400672542161 3 39 [2, 2, 2, 2, 5, 11, 7193, 63299]
    ⟨p2, p2, p2, p2, p5, p11, p7193, p63299⟩ (by decide +kernel)

theorem p400690265813 : Nat.Prime 400690265813 :=
  certified 400690265813 2 39 [2, 2, 17, 17, 83, 227, 18397]
    ⟨p2, p2, p17, p17, p83, p227, p18397⟩ (by decide +kernel)

theorem p400705458161 : Nat.Prime 400705458161 :=
  certified 400705458161 6 39 [2, 2, 2, 2, 5, 7, 67, 1181, 9043]
    ⟨p2, p2, p2, p2, p5, p7, p67, p1181, p9043⟩ (by decide +kernel)

theorem p400773826487 : Nat.Prime 400773826487 :=
  certified 400773826487 5 39 [2, 11, 54011, 337283]
    ⟨p2, p11, p54011, p337283⟩ (by decide +kernel)

theorem p400789020001 : Nat.Prime 400789020001 :=
  certified 400789020001 7 39 [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 2437, 2741]
    ⟨p2, p2, p2, p2, p2, p3, p5, p5, p5, p5, p2437, p2741⟩ (by decide +kernel)

theorem p400852963759 : Nat.Prime 400852963759 :=
  certified 400852963759 3 39 [2, 3, 13, 8117, 633133]
    ⟨p2, p3, p13, p8117, p633133⟩ (by decide +kernel)

theorem p400857395509 : Nat.Prime 400857395509 :=
  certified 400857395509 2 39 [2, 2, 3, 3, 3, 223, 16644137]
    ⟨p2, p2, p3, p3, p3, p223, p16644137⟩ (by decide +kernel)

theorem p400938440641 : Nat.Prime 400938440641 :=
  certified 400938440641 11 39 [2, 2, 2, 2, 2, 2, 3, 5, 47, 421, 21107]
    ⟨p2, p2, p2, p2, p2, p2, p3, p5, p47, p421, p21107⟩ (by decide +kernel)

theorem p400958833391 : Nat.Prime 400958833391 :=
  certified 400958833391 7 39 [2, 5, 40095883339]
    ⟨p2, p5, p40095883339⟩ (by decide +kernel)

theorem p401014427809 : Nat.Prime 401014427809 :=
  certified 401014427809 22 39 [2, 2, 2, 2, 2, 3, 1031, 4051633]
    ⟨p2, p2, p2, p2, p2, p3, p1031, p4051633⟩ (by decide +kernel)

theorem p401032159397 : Nat.Prime 401032159397 :=
  certified 401032159397 2 39 [2, 2, 11, 59, 154480801]
    ⟨p2, p2, p11, p59, p154480801⟩ (by decide +kernel)

theorem p401115755567 : Nat.Prime 401115755567 :=
  certified 401115755567 5 39 [2, 47, 937, 4554097]
    ⟨p2, p47, p937, p4554097⟩ (by decide +kernel)

theorem p401144256193 : Nat.Prime 401144256193 :=
  certified 401144256193 5 39 [2, 2, 2, 2, 2, 2, 3, 773, 2702837]
    ⟨p2, p2, p2, p2, p2, p2, p3, p773, p2702837⟩ (by decide +kernel)

theorem p401147306093 : Nat.Prime 401147306093 :=
  certified 401147306093 2 39 [2, 2, 13, 2719, 2837209]
    ⟨p2, p2, p13, p2719, p2837209⟩ (by decide +kernel)

theorem p401204427647 : Nat.Prime 401204427647 :=
  certified 401204427647 5 39 [2, 11, 47, 4801, 80819]
    ⟨p2, p11, p47, p4801, p80819⟩ (by decide +kernel)

theorem p401283465629 : Nat.Prime 401283465629 :=
  certified 401283465629 2 39 [2, 2, 3449, 29086943]
    ⟨p2, p2, p3449, p29086943⟩ (by decide +kernel)

theorem p401288038703 : Nat.Prime 401288038703 :=
  certified 401288038703 5 39 [2, 31, 6472387721]
    ⟨p2, p31, p6472387721⟩ (by decide +kernel)

theorem p401409677699 : Nat.Prime 401409677699 :=
  certified 401409677699 2 39 [2, 19, 50177, 210523]
    ⟨p2, p19, p50177, p210523⟩ (by decide +kernel)

theorem p401447692777 : Nat.Prime 401447692777 :=
  certified 401447692777 5 39 [2, 2, 2, 3, 13, 23, 71, 97, 8123]
    ⟨p2, p2, p2, p3, p13, p23, p71, p97, p8123⟩ (by decide +kernel)

theorem p401450113073 : Nat.Prime 401450113073 :=
  certified 401450113073 3 39 [2, 2, 2, 2, 37, 10993, 61687]
    ⟨p2, p2, p2, p2, p37, p10993, p61687⟩ (by decide +kernel)

theorem p401485709629 : Nat.Prime 401485709629 :=
  certified 401485709629 2 39 [2, 2, 3, 3, 38567, 289169]
    ⟨p2, p2, p3, p3, p38567, p289169⟩ (by decide +kernel)

theorem p401507462159 : Nat.Prime 401507462159 :=
  certified 401507462159 11 39 [2, 11, 29, 31, 20300711]
    ⟨p2, p11, p29, p31, p20300711⟩ (by decide +kernel)

theorem p401625120097 : Nat.Prime 401625120097 :=
  certified 401625120097 5 39 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 43, 163, 7369]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p3, p43, p163, p7369⟩ (by decide +kernel)

theorem p401640329977 : Nat.Prime 401640329977 :=
  certified 401640329977 10 39 [2, 2, 2, 3, 71, 4463, 52813]
    ⟨p2, p2, p2, p3, p71, p4463, p52813⟩ (by decide +kernel)

theorem p401647935047 : Nat.Prime 401647935047 :=
  certified 401647935047 5 39 [2, 1259, 159510697]
    ⟨p2, p1259, p159510697⟩ (by decide +kernel)

theorem p401670116803 : Nat.Prime 401670116803 :=
  certified 401670116803 2 39 [2, 3, 3, 31, 199, 3617281]
    ⟨p2, p3, p3, p31, p199, p3617281⟩ (by decide +kernel)

theorem p401678355937 : Nat.Prime 401678355937 :=
  certified 401678355937 15 39 [2, 2, 2, 2, 2, 3, 11, 13, 73, 277, 1447]
    ⟨p2, p2, p2, p2, p2, p3, p11, p13, p73, p277, p1447⟩ (by decide +kernel)

theorem p401691031513 : Nat.Prime 401691031513 :=
  certified 401691031513 5 39 [2, 2, 2, 3, 41, 59, 131, 52817]
    ⟨p2, p2, p2, p3, p41, p59, p131, p52817⟩ (by decide +kernel)

theorem p401701172399 : Nat.Prime 401701172399 :=
  certified 401701172399 7 39 [2, 1559, 128832961]
    ⟨p2, p1559, p128832961⟩ (by decide +kernel)

theorem p401810404799 : Nat.Prime 401810404799 :=
  certified 401810404799 11 39 [2, 11, 19, 14149, 67939]
    ⟨p2, p11, p19, p14149, p67939⟩ (by decide +kernel)

theorem p401858369917 : Nat.Prime 401858369917 :=
  certified 401858369917 2 39 [2, 2, 3, 103, 9421, 34511]
    ⟨p2, p2, p3, p103, p9421, p34511⟩ (by decide +kernel)

theorem p401876119891 : Nat.Prime 401876119891 :=
  certified 401876119891 10 39 [2, 3, 3, 5, 7, 4651, 137153]
    ⟨p2, p3, p3, p5, p7, p4651, p137153⟩ (by decide +kernel)

theorem p401906549353 : Nat.Prime 401906549353 :=
  certified 401906549353 5 39 [2, 2, 2, 3, 7, 11, 7547, 28817]
    ⟨p2, p2, p2, p3, p7, p11, p7547, p28817⟩ (by decide +kernel)

theorem p401944588079 : Nat.Prime 401944588079 :=
  certified 401944588079 11 39 [2, 11, 193, 94664293]
    ⟨p2, p11, p193, p94664293⟩ (by decide +kernel)

theorem p401972484161 : Nat.Prime 401972484161 :=
  certified 401972484161 6 39 [2, 2, 2, 2, 2, 2, 5, 13, 4877, 19813]
    ⟨p2, p2, p2, p2, p2, p2, p5, p13, p4877, p19813⟩ (by decide +kernel)

theorem p402033351697 : Nat.Prime 402033351697 :=
  certified 402033351697 5 39 [2, 2, 2, 2, 3, 17, 17, 29, 911, 1097]
    ⟨p2, p2, p2, p2, p3, p17, p17, p29, p911, p1097⟩ (by decide +kernel)

theorem p402086614441 : Nat.Prime 402086614441 :=
  certified 402086614441 13 39 [2, 2, 2, 3, 5, 7, 7549, 63409]
    ⟨p2, p2, p2, p3, p5, p7, p7549, p63409⟩ (by decide +kernel)

theorem p402134807693 : Nat.Prime 402134807693 :=
  certified 402134807693 2 39 [2, 2, 37, 37, 373, 196879]
    ⟨p2, p2, p37, p37, p373, p196879⟩ (by decide +kernel)

theorem p402155100427 : Nat.Prime 402155100427 :=
  certified 402155100427 3 39 [2, 3, 17, 41, 89, 191, 5657]
    ⟨p2, p3, p17, p41, p89, p191, p5657⟩ (by decide +kernel)

theorem p402180467321 : Nat.Prime 402180467321 :=
  certified 402180467321 3 39 [2, 2, 2, 5, 37, 857, 317087]
    ⟨p2, p2, p2, p5, p37, p857, p317087⟩ (by decide +kernel)

theorem p402193150943 : Nat.Prime 402193150943 :=
  certified 402193150943 5 39 [2, 11, 5171, 3535391]
    ⟨p2, p11, p5171, p3535391⟩ (by decide +kernel)

theorem p402208371577 : Nat.Prime 402208371577 :=
  certified 402208371577 5 39 [2, 2, 2, 3, 3, 11, 3203, 158551]
    ⟨p2, p2, p2, p3, p3, p11, p3203, p158551⟩ (by decide +kernel)

theorem p402256564247 : Nat.Prime 402256564247 :=
  certified 402256564247 5 39 [2, 17, 313, 37798963]
    ⟨p2, p17, p313, p37798963⟩ (by decide +kernel)

theorem p402269256989 : Nat.Prime 402269256989 :=
  certified 402269256989 2 39 [2, 2, 89, 4657, 242639]
    ⟨p2, p2, p89, p4657, p242639⟩ (by decide +kernel)

theorem p402287016101 : Nat.Prime 402287016101 :=
  certified 402287016101 2 39 [2, 2, 5, 5, 127, 467, 67829]
    ⟨p2, p2, p5, p5, p127, p467, p67829⟩ (by decide +kernel)

theorem p402294627193 : Nat.Prime 402294627193 :=
  certified 402294627193 5 39 [2, 2, 2, 3, 53, 73, 241, 17977]
    ⟨p2, p2, p2, p3, p53, p73, p241, p17977⟩ (by decide +kernel)

theorem p402302238517 : Nat.Prime 402302238517 :=
  certified 402302238517 2 39 [2, 2, 3, 3, 3, 43, 86628389]
    ⟨p2, p2, p3, p3, p3, p43, p86628389⟩ (by decide +kernel)

theorem p402309849797 : Nat.Prime 402309849797 :=
  certified 402309849797 2 39 [2, 2, 4219, 23839171]
    ⟨p2, p2, p4219, p23839171⟩ (by decide +kernel)

theorem p402331132891 : Nat.Prime 402331132891 :=
  certified 402331132891 2 39 [2, 3, 3, 3, 5, 47, 919, 34499]
    ⟨p2, p3, p3, p3, p5, p47, p919, p34499⟩ (by decide +kernel)

theorem p402337758379 : Nat.Prime 402337758379 :=
  certified 402337758379 3 39 [2, 3, 41, 163, 167, 60083]
    ⟨p2, p3, p41, p163, p167, p60083⟩ (by decide +kernel)

theorem p402391041623 : Nat.Prime 402391041623 :=
  certified 402391041623 5 39 [2, 1571, 128068441]
    ⟨p2, p1571, p128068441⟩ (by decide +kernel)

theorem p402421489069 : Nat.Prime 402421489069 :=
  certified 402421489069 2 39 [2, 2, 3, 19, 17387, 101513]
    ⟨p2, p2, p3, p19, p17387, p101513⟩ (by decide +kernel)

theorem p402429103051 : Nat.Prime 402429103051 :=
  certified 402429103051 14 39 [2, 3, 5, 5, 13, 43, 4799393]
    ⟨p2, p3, p5, p5, p13, p43, p4799393⟩ (by decide +kernel)

theorem p402568677211 : Nat.Prime 402568677211 :=
  certified 402568677211 2 39 [2, 3, 5, 7, 7, 5813, 47111]
    ⟨p2, p3, p5, p7, p7, p5813, p47111⟩ (by decide +kernel)

theorem p402581367037 : Nat.Prime 402581367037 :=
  certified 402581367037 2 39 [2, 2, 3, 3, 11182815751]
    ⟨p2, p2, p3, p3, p11182815751⟩ (by decide +kernel)

theorem p402687968927 : Nat.Prime 402687968927 :=
  certified 402687968927 5 39 [2, 23, 23, 10271, 37057]
    ⟨p2, p23, p23, p10271, p37057⟩ (by decide +kernel)

theorem p402713352241 : Nat.Prime 402713352241 :=
  certified 402713352241 11 39 [2, 2, 2, 2, 3, 5, 17, 137, 193, 3733]
    ⟨p2, p2, p2, p2, p3, p5, p17, p137, p193, p3733⟩ (by decide +kernel)

theorem p402781891747 : Nat.Prime 402781891747 :=
  certified 402781891747 2 39 [2, 3, 13, 19, 2351, 115603]
    ⟨p2, p3, p13, p19, p2351, p115603⟩ (by decide +kernel)

theorem p402800693903 : Nat.Prime 402800693903 :=
  certified 402800693903 5 39 [2, 9629, 20916019]
    ⟨p2, p9629, p20916019⟩ (by decide +kernel)

theorem p402819971753 : Nat.Prime 402819971753 :=
  certified 402819971753 5 39 [2, 2, 2, 11, 17, 101, 1571, 1697]
    ⟨p2, p2, p2, p11, p17, p101, p1571, p1697⟩ (by decide +kernel)

theorem p402847898197 : Nat.Prime 402847898197 :=
  certified 402847898197 5 39 [2, 2, 3, 17, 17, 43, 107, 25247]
    ⟨p2, p2, p3, p17, p17, p43, p107, p25247⟩ (by decide +kernel)

theorem p402896137079 : Nat.Prime 402896137079 :=
  certified 402896137079 7 39 [2, 9649, 20877611]
    ⟨p2, p9649, p20877611⟩ (by decide +kernel)

theorem p402903753841 : Nat.Prime 402903753841 :=
  certified 402903753841 23 39 [2, 2, 2, 2, 3, 3, 5, 7, 179, 197, 2267]
    ⟨p2, p2, p2, p2, p3, p3, p5, p7, p179, p197, p2267⟩ (by decide +kernel)

theorem p402916446013 : Nat.Prime 402916446013 :=
  certified 402916446013 2 39 [2, 2, 3, 37, 907469473]
    ⟨p2, p2, p3, p37, p907469473⟩ (by decide +kernel)

theorem p402979927247 : Nat.Prime 402979927247 :=
  certified 402979927247 7 39 [2, 13, 23, 11437, 58921]
    ⟨p2, p13, p23, p11437, p58921⟩ (by decide +kernel)

theorem p402992623477 : Nat.Prime 402992623477 :=
  certified 402992623477 5 39 [2, 2, 3, 3, 23, 486706067]
    ⟨p2, p2, p3, p3, p23, p486706067⟩ (by decide +kernel)

theorem p403045949869 : Nat.Prime 403045949869 :=
  certified 403045949869 2 39 [2, 2, 3, 199, 168779711]
    ⟨p2, p2, p3, p199, p168779711⟩ (by decide +kernel)

theorem p403048489313 : Nat.Prime 403048489313 :=
  certified 403048489313 3 39 [2, 2, 2, 2, 2, 7, 137, 331, 39679]
    ⟨p2, p2, p2, p2, p2, p7, p137, p331, p39679⟩ (by decide +kernel)

theorem p403061186621 : Nat.Prime 403061186621 :=
  certified 403061186621 2 39 [2, 2, 5, 337, 59801363]
    ⟨p2, p2, p5, p337, p59801363⟩ (by decide +kernel)

theorem p403086581873 : Nat.Prime 403086581873 :=
  certified 403086581873 3 39 [2, 2, 2, 2, 13, 61, 1301, 24419]
    ⟨p2, p2, p2, p2, p13, p61, p1301, p24419⟩ (by decide +kernel)

theorem p403099279777 : Nat.Prime 403099279777 :=
  certified 403099279777 5 39 [2, 2, 2, 2, 2, 3, 3, 4409, 317453]
    ⟨p2, p2, p2, p2, p2, p3, p3, p4409, p317453⟩ (by decide +kernel)

theorem p403101819401 : Nat.Prime 403101819401 :=
  certified 403101819401 6 39 [2, 2, 2, 5, 5, 7, 907, 317453]
    ⟨p2, p2, p2, p5, p5, p7, p907, p317453⟩ (by decide +kernel)

theorem p403132295141 : Nat.Prime 403132295141 :=
  certified 403132295141 3 39 [2, 2, 5, 17, 1185683221]
    ⟨p2, p2, p5, p17, p1185683221⟩ (by decide +kernel)

theorem p403274531519 : Nat.Prime 403274531519 :=
  certified 403274531519 13 39 [2, 167, 1207408777]
    ⟨p2, p167, p1207408777⟩ (by decide +kernel)

theorem p403297393061 : Nat.Prime 403297393061 :=
  certified 403297393061 2 39 [2, 2, 5, 8929, 2258357]
    ⟨p2, p2, p5, p8929, p2258357⟩ (by decide +kernel)

theorem p403335497491 : Nat.Prime 403335497491 :=
  certified 403335497491 2 39 [2, 3, 5, 2239, 2399, 2503]
    ⟨p2, p3, p5, p2239, p2399, p2503⟩ (by decide +kernel)

theorem p403411711601 : Nat.Prime 403411711601 :=
  certified 403411711601 3 39 [2, 2, 2, 2, 5, 5, 12703, 79393]
    ⟨p2, p2, p2, p2, p5, p5, p12703, p79393⟩ (by decide +kernel)

theorem p403487932847 : Nat.Prime 403487932847 :=
  certified 403487932847 5 39 [2, 23, 45503, 192767]
    ⟨p2, p23, p45503, p192767⟩ (by decide +kernel)

theorem p403533429833 : Nat.Prime 403533429833 :=
  certified 403533429833 3 39 [2, 2, 2, 13, 47, 727, 113557]
    ⟨p2, p2, p2, p13, p47, p727, p113557⟩ (by decide +kernel)

theorem p403559079167 : Nat.Prime 403559079167 :=
  certified 403559079167 5 39 [2, 97, 3767, 552217]
    ⟨p2, p97, p3767, p552217⟩ (by decide +kernel)

theorem p403579406687 : Nat.Prime 403579406687 :=
  certified 403579406687 5 39 [2, 283, 713037821]
    ⟨p2, p283, p713037821⟩ (by decide +kernel)

theorem p403594654669 : Nat.Prime 403594654669 :=
  certified 403594654669 2 39 [2, 2, 3, 263, 127881703]
    ⟨p2, p2, p3, p263, p127881703⟩ (by decide +kernel)

theorem p403617525461 : Nat.Prime 403617525461 :=
  certified 403617525461 2 39 [2, 2, 5, 17, 277, 4285597]
    ⟨p2, p2, p5, p17, p277, p4285597⟩ (by decide +kernel)

theorem p403673434441 : Nat.Prime 403673434441 :=
  certified 403673434441 11 39 [2, 2, 2, 3, 5, 107, 2969, 10589]
    ⟨p2, p2, p2, p3, p5, p107, p2969, p10589⟩ (by decide +kernel)

theorem p403681058713 : Nat.Prime 403681058713 :=
  certified 403681058713 5 39 [2, 2, 2, 3, 3, 47, 751, 158843]
    ⟨p2, p2, p2, p3, p3, p47, p751, p158843⟩ (by decide +kernel)

theorem p403719181319 : Nat.Prime 403719181319 :=
  certified 403719181319 11 39 [2, 201859590659]
    ⟨p2, p201859590659⟩ (by decide +kernel)

theorem p403838643277 : Nat.Prime 403838643277 :=
  certified 403838643277 5 39 [2, 2, 3, 3, 3, 521, 1381, 5197]
    ⟨p2, p2, p3, p3, p3, p521, p1381, p5197⟩ (by decide +kernel)

theorem p403869147047 : Nat.Prime 403869147047 :=
  certified 403869147047 5 39 [2, 11353, 17786891]
    ⟨p2, p11353, p17786891⟩ (by decide +kernel)

theorem p403884399283 : Nat.Prime 403884399283 :=
  certified 403884399283 3 39 [2, 3, 7, 13, 739715017]
    ⟨p2, p3, p7, p13, p739715017⟩ (by decide +kernel)

theorem p403945411049 : Nat.Prime 403945411049 :=
  certified 403945411049 3 39 [2, 2, 2, 19, 8363, 317773]
    ⟨p2, p2, p2, p19, p8363, p317773⟩ (by decide +kernel)

theorem p404036938259 : Nat.Prime 404036938259 :=
  certified 404036938259 2 39 [2, 317, 637282237]
    ⟨p2, p317, p637282237⟩ (by decide +kernel)

theorem p404062364113 : Nat.Prime 404062364113 :=
  certified 404062364113 10 39 [2, 2, 2, 2, 3, 11, 181, 439, 9631]
    ⟨p2, p2, p2, p2, p3, p11, p181, p439, p9631⟩ (by decide +kernel)

theorem p404100504659 : Nat.Prime 404100504659 :=
  certified 404100504659 2 39 [2, 1709, 118227181]
    ⟨p2, p1709, p118227181⟩ (by decide +kernel)

theorem p404151361417 : Nat.Prime 404151361417 :=
  certified 404151361417 5 39 [2, 2, 2, 3, 3, 11, 11, 37, 71, 17659]
    ⟨p2, p2, p2, p3, p3, p11, p11, p37, p71, p17659⟩ (by decide +kernel)

theorem p404153904317 : Nat.Prime 404153904317 :=
  certified 404153904317 2 39 [2, 2, 4831, 20914609]
    ⟨p2, p2, p4831, p20914609⟩ (by decide +kernel)

theorem p404161533073 : Nat.Prime 404161533073 :=
  certified 404161533073 5 39 [2, 2, 2, 2, 3, 3, 11, 787, 324209]
    ⟨p2, p2, p2, p2, p3, p3, p11, p787, p324209⟩ (by decide +kernel)

theorem p404212393561 : Nat.Prime 404212393561 :=
  certified 404212393561 23 39 [2, 2, 2, 3, 5, 21193, 158941]
    ⟨p2, p2, p2, p3, p5, p21193, p158941⟩ (by decide +kernel)

theorem p404253084461 : Nat.Prime 404253084461 :=
  certified 404253084461 2 39 [2, 2, 5, 1193, 1297, 13063]
    ⟨p2, p2, p5, p1193, p1297, p13063⟩ (by decide +kernel)

theorem p404288690567 : Nat.Prime 404288690567 :=
  certified 404288690567 5 39 [2, 58549, 3452567]
    ⟨p2, p58549, p3452567⟩ (by decide +kernel)

theorem p404303950781 : Nat.Prime 404303950781 :=
  certified 404303950781 2 39 [2, 2, 5, 17, 43, 89, 310721]
    ⟨p2, p2, p5, p17, p43, p89, p310721⟩ (by decide +kernel)

theorem p404357363803 : Nat.Prime 404357363803 :=
  certified 404357363803 2 39 [2, 3, 3, 7, 7, 47, 9754363]
    ⟨p2, p3, p3, p7, p7, p47, p9754363⟩ (by decide +kernel)

theorem p404380256219 : Nat.Prime 404380256219 :=
  certified 404380256219 2 39 [2, 37, 251, 21771307]
    ⟨p2, p37, p251, p21771307⟩ (by decide +kernel)

theorem p404390430449 : Nat.Prime 404390430449 :=
  certified 404390430449 3 39 [2, 2, 2, 2, 101, 787, 317969]
    ⟨p2, p2, p2, p2, p101, p787, p317969⟩ (by decide +kernel)

theorem p404398061909 : Nat.Prime 404398061909 :=
  certified 404398061909 2 39 [2, 2, 2411, 2683, 15629]
    ⟨p2, p2, p2411, p2683, p15629⟩ (by decide +kernel)

theorem p404456568953 : Nat.Prime 404456568953 :=
  certified 404456568953 3 39 [2, 2, 2, 158993, 317983]
    ⟨p2, p2, p2, p158993, p317983⟩ (by decide +kernel)

theorem p404466744307 : Nat.Prime 404466744307 :=
  certified 404466744307 2 39 [2, 3, 23, 29, 5189, 19477]
    ⟨p2, p3, p23, p29, p5189, p19477⟩ (by decide +kernel)

theorem p404471832299 : Nat.Prime 404471832299 :=
  certified 404471832299 2 39 [2, 29, 83, 113, 457, 1627]
    ⟨p2, p29, p83, p113, p457, p1627⟩ (by decide +kernel)

theorem p404525256503 : Nat.Prime 404525256503 :=
  certified 404525256503 5 39 [2, 61, 467, 7100173]
    ⟨p2, p61, p467, p7100173⟩ (by decide +kernel)

theorem p404571051473 : Nat.Prime 404571051473 :=
  certified 404571051473 3 39 [2, 2, 2, 2, 7, 43, 43, 43, 45433]
    ⟨p2, p2, p2, p2, p7, p43, p43, p43, p45433⟩ (by decide +kernel)

theorem p404632115281 : Nat.Prime 404632115281 :=
  certified 404632115281 17 39 [2, 2, 2, 2, 3, 3, 3, 5, 19, 31, 557, 571]
    ⟨p2, p2, p2, p2, p3, p3, p3, p5, p19, p31, p557, p571⟩ (by decide +kernel)

theorem p404634659873 : Nat.Prime 404634659873 :=
  certified 404634659873 3 39 [2, 2, 2, 2, 2, 17, 53, 83, 353, 479]
    ⟨p2, p2, p2, p2, p2, p17, p53, p83, p353, p479⟩ (by decide +kernel)

theorem p404665193627 : Nat.Prime 404665193627 :=
  certified 404665193627 2 39 [2, 29, 6976986097]
    ⟨p2, p29, p6976986097⟩ (by decide +kernel)

theorem p404670282767 : Nat.Prime 404670282767 :=
  certified 404670282767 5 39 [2, 17761, 11392103]
    ⟨p2, p17761, p11392103⟩ (by decide +kernel)

theorem p404741533171 : Nat.Prime 404741533171 :=
  certified 404741533171 3 39 [2, 3, 5, 13, 4421, 234743]
    ⟨p2, p3, p5, p13, p4421, p234743⟩ (by decide +kernel)

theorem p404764436519 : Nat.Prime 404764436519 :=
  certified 404764436519 7 39 [2, 13, 337, 2903, 15913]
    ⟨p2, p13, p337, p2903, p15913⟩ (by decide +kernel)

theorem p404856055993 : Nat.Prime 404856055993 :=
  certified 404856055993 10 39 [2, 2, 2, 3, 16869002333]
    ⟨p2, p2, p2, p3, p16869002333⟩ (by decide +kernel)

theorem p404861145929 : Nat.Prime 404861145929 :=
  certified 404861145929 3 39 [2, 2, 2, 79, 271, 587, 4027]
    ⟨p2, p2, p2, p79, p271, p587, p4027⟩ (by decide +kernel)

theorem p404932413469 : Nat.Prime 404932413469 :=
  certified 404932413469 2 39 [2, 2, 3, 11, 16189, 189491]
    ⟨p2, p2, p3, p11, p16189, p189491⟩ (by decide +kernel)

theorem p404945140441 : Nat.Prime 404945140441 :=
  certified 404945140441 11 39 [2, 2, 2, 3, 5, 67, 1583, 31817]
    ⟨p2, p2, p2, p3, p5, p67, p1583, p31817⟩ (by decide +kernel)

theorem p405008778401 : Nat.Prime 405008778401 :=
  certified 405008778401 3 39 [2, 2, 2, 2, 2, 5, 5, 37, 43, 318203]
    ⟨p2, p2, p2, p2, p2, p5, p5, p37, p43, p318203⟩ (by decide +kernel)

theorem p405013869553 : Nat.Prime 405013869553 :=
  certified 405013869553 7 39 [2, 2, 2, 2, 3, 61, 138324409]
    ⟨p2, p2, p2, p2, p3, p61, p138324409⟩ (by decide +kernel)

theorem p405031689229 : Nat.Prime 405031689229 :=
  certified 405031689229 7 39 [2, 2, 3, 17, 269, 313, 23581]
    ⟨p2, p2, p3, p17, p269, p313, p23581⟩ (by decide +kernel)

theorem p405130976947 : Nat.Prime 405130976947 :=
  certified 405130976947 2 39 [2, 3, 3, 3, 17, 23, 491, 39079]
    ⟨p2, p3, p3, p3, p17, p23, p491, p39079⟩ (by decide +kernel)

theorem p405134111099 : Nat.Prime 405134111099 :=
  certified 405134111099 2 39 [2, 29, 6985070881]
    ⟨p2, p29, p6985070881⟩ (by decide +kernel)

theorem p405174259103 : Nat.Prime 405174259103 :=
  certified 405174259103 5 39 [2, 209959, 964889]
    ⟨p2, p209959, p964889⟩ (by decide +kernel)

theorem p405181898519 : Nat.Prime 405181898519 :=
  certified 405181898519 13 39 [2, 73, 2775218483]
    ⟨p2, p73, p2775218483⟩ (by decide +kernel)

theorem p405184444627 : Nat.Prime 405184444627 :=
  certified 405184444627 5 39 [2, 3, 13, 5194672367]
    ⟨p2, p3, p13, p5194672367⟩ (by decide +kernel)

theorem p405199721369 : Nat.Prime 405199721369 :=
  certified 405199721369 3 39 [2, 2, 2, 13, 12241, 318287]
    ⟨p2, p2, p2, p13, p12241, p318287⟩ (by decide +kernel)

theorem p405212452961 : Nat.Prime 405212452961 :=
  certified 405212452961 3 39 [2, 2, 2, 2, 2, 5, 7, 41, 73, 109, 1109]
    ⟨p2, p2, p2, p2, p2, p5, p7, p41, p73, p109, p1109⟩ (by decide +kernel)

theorem p405220091741 : Nat.Prime 405220091741 :=
  certified 405220091741 2 39 [2, 2, 5, 83, 244108489]
    ⟨p2, p2, p5, p83, p244108489⟩ (by decide +kernel)

theorem p405299030137 : Nat.Prime 405299030137 :=
  certified 405299030137 17 39 [2, 2, 2, 3, 7, 11, 13, 53, 318313]
    ⟨p2, p2, p2, p3, p7, p11, p13, p53, p318313⟩ (by decide +kernel)

theorem p405352508257 : Nat.Prime 405352508257 :=
  certified 405352508257 5 39 [2, 2, 2, 2, 2, 3, 3, 347, 4056121]
    ⟨p2, p2, p2, p2, p2, p3, p3, p347, p4056121⟩ (by decide +kernel)

theorem p405681098737 : Nat.Prime 405681098737 :=
  certified 405681098737 10 39 [2, 2, 2, 2, 3, 31, 10273, 26539]
    ⟨p2, p2, p2, p2, p3, p31, p10273, p26539⟩ (by decide +kernel)

theorem p405701480797 : Nat.Prime 405701480797 :=
  certified 405701480797 14 39 [2, 2, 3, 17, 7669, 259321]
    ⟨p2, p2, p3, p17, p7669, p259321⟩ (by decide +kernel)

theorem p405709124039 : Nat.Prime 405709124039 :=
  certified 405709124039 7 39 [2, 31, 8467, 772847]
    ⟨p2, p31, p8467, p772847⟩ (by decide +kernel)

theorem p405717617603 : Nat.Prime 405717617603 :=
  certified 405717617603 5 39 [2, 11, 11, 109, 199, 77291]
    ⟨p2, p11, p11, p109, p199, p77291⟩ (by decide +kernel)

theorem p405747342277 : Nat.Prime 405747342277 :=
  certified 405747342277 11 39 [2, 2, 3, 251, 7933, 16981]
    ⟨p2, p2, p3, p251, p7933, p16981⟩ (by decide +kernel)

theorem p405777070379 : Nat.Prime 405777070379 :=
  certified 405777070379 2 39 [2, 17, 83, 3229, 44531]
    ⟨p2, p17, p83, p3229, p44531⟩ (by decide +kernel)

theorem p405869652061 : Nat.Prime 405869652061 :=
  certified 405869652061 2 39 [2, 2, 3, 5, 6764494201]
    ⟨p2, p2, p3, p5, p6764494201⟩ (by decide +kernel)

theorem p405933362621 : Nat.Prime 405933362621 :=
  certified 405933362621 2 39 [2, 2, 5, 1697, 3109, 3847]
    ⟨p2, p2, p5, p1697, p3109, p3847⟩ (by decide +kernel)

theorem p405946105297 : Nat.Prime 405946105297 :=
  certified 405946105297 5 39 [2, 2, 2, 2, 3, 73, 1091, 106189]
    ⟨p2, p2, p2, p2, p3, p73, p1091, p106189⟩ (by decide +kernel)

theorem p405976688561 : Nat.Prime 405976688561 :=
  certified 405976688561 3 39 [2, 2, 2, 2, 5, 17, 53, 937, 6011]
    ⟨p2, p2, p2, p2, p5, p17, p53, p937, p6011⟩ (by decide +kernel)

theorem p406025113873 : Nat.Prime 406025113873 :=
  certified 406025113873 5 39 [2, 2, 2, 2, 3, 7, 3793, 318589]
    ⟨p2, p2, p2, p2, p3, p7, p3793, p318589⟩ (by decide +kernel)

theorem p406060798001 : Nat.Prime 406060798001 :=
  certified 406060798001 3 39 [2, 2, 2, 2, 5, 5, 5, 11, 13, 557, 2549]
    ⟨p2, p2, p2, p2, p5, p5, p5, p11, p13, p557, p2549⟩ (by decide +kernel)

theorem p406139818459 : Nat.Prime 406139818459 :=
  certified 406139818459 7 39 [2, 3, 11, 6153633613]
    ⟨p2, p3, p11, p6153633613⟩ (by decide +kernel)

theorem p406147466183 : Nat.Prime 406147466183 :=
  certified 406147466183 5 39 [2, 179, 28163, 40283]
    ⟨p2, p179, p28163, p40283⟩ (by decide +kernel)

theorem p406175506141 : Nat.Prime 406175506141 :=
  certified 406175506141 6 39 [2, 2, 3, 5, 677, 9999397]
    ⟨p2, p2, p3, p5, p677, p9999397⟩ (by decide +kernel)

theorem p406178057017 : Nat.Prime 406178057017 :=
  certified 406178057017 10 39 [2, 2, 2, 3, 3, 283, 563, 35407]
    ⟨p2, p2, p2, p3, p3, p283, p563, p35407⟩ (by decide +kernel)

theorem p406198451041 : Nat.Prime 406198451041 :=
  certified 406198451041 17 39 [2, 2, 2, 2, 2, 3, 5, 31, 257, 106219]
    ⟨p2, p2, p2, p2, p2, p3, p5, p31, p257, p106219⟩ (by decide +kernel)

theorem p406201000753 : Nat.Prime 406201000753 :=
  certified 406201000753 10 39 [2, 2, 2, 2, 3, 3, 35407, 79669]
    ⟨p2, p2, p2, p2, p3, p3, p35407, p79669⟩ (by decide +kernel)

theorem p406213747781 : Nat.Prime 406213747781 :=
  certified 406213747781 3 39 [2, 2, 5, 17, 37, 4793, 6737]
    ⟨p2, p2, p5, p17, p37, p4793, p6737⟩ (by decide +kernel)

theorem p406239241939 : Nat.Prime 406239241939 :=
  certified 406239241939 3 39 [2, 3, 29, 2334708287]
    ⟨p2, p3, p29, p2334708287⟩ (by decide +kernel)

theorem p406290233257 : Nat.Prime 406290233257 :=
  certified 406290233257 5 39 [2, 2, 2, 3, 47, 6781, 53117]
    ⟨p2, p2, p2, p3, p47, p6781, p53117⟩ (by decide +kernel)

theorem p406305531197 : Nat.Prime 406305531197 :=
  certified 406305531197 2 39 [2, 2, 269, 1531, 246641]
    ⟨p2, p2, p269, p1531, p246641⟩ (by decide +kernel)

theorem p406338677807 : Nat.Prime 406338677807 :=
  certified 406338677807 5 39 [2, 59, 577, 5968021]
    ⟨p2, p59, p577, p5968021⟩ (by decide +kernel)

theorem p406359076129 : Nat.Prime 406359076129 :=
  certified 406359076129 7 39 [2, 2, 2, 2, 2, 3, 4232907043]
    ⟨p2, p2, p2, p2, p2, p3, p4232907043⟩ (by decide +kernel)

theorem p406404974957 : Nat.Prime 406404974957 :=
  certified 406404974957 2 39 [2, 2, 19, 359, 2309, 6451]
    ⟨p2, p2, p19, p359, p2309, p6451⟩ (by decide +kernel)

theorem p406445775793 : Nat.Prime 406445775793 :=
  certified 406445775793 10 39 [2, 2, 2, 2, 3, 7, 43, 353, 79693]
    ⟨p2, p2, p2, p2, p3, p7, p43, p353, p79693⟩ (by decide +kernel)

theorem p406499330309 : Nat.Prime 406499330309 :=
  certified 406499330309 2 39 [2, 2, 463, 219492079]
    ⟨p2, p2, p463, p219492079⟩ (by decide +kernel)

theorem p406535035157 : Nat.Prime 406535035157 :=
  certified 406535035157 2 39 [2, 2, 3491, 29113079]
    ⟨p2, p2, p3491, p29113079⟩ (by decide +kernel)

theorem p406542686447 : Nat.Prime 406542686447 :=
  certified 406542686447 5 39 [2, 13, 229, 3659, 18661]
    ⟨p2, p13, p229, p3659, p18661⟩ (by decide +kernel)

theorem p406606449629 : Nat.Prime 406606449629 :=
  certified 406606449629 2 39 [2, 2, 224993, 451799]
    ⟨p2, p2, p224993, p451799⟩ (by decide +kernel)

theorem p406621753553 : Nat.Prime 406621753553 :=
  certified 406621753553 3 39 [2, 2, 2, 2, 7, 59, 193, 318833]
    ⟨p2, p2, p2, p2, p7, p59, p193, p318833⟩ (by decide +kernel)

theorem p406675319509 : Nat.Prime 406675319509 :=
  certified 406675319509 2 39 [2, 2, 3, 3, 53, 937, 227473]
    ⟨p2, p2, p3, p3, p53, p937, p227473⟩ (by decide +kernel)

theorem p406682972077 : Nat.Prime 406682972077 :=
  certified 406682972077 2 39 [2, 2, 3, 7757, 4368989]
    ⟨p2, p2, p3, p7757, p4368989⟩ (by decide +kernel)

theorem p406695726517 : Nat.Prime 406695726517 :=
  certified 406695726517 5 39 [2, 2, 3, 23, 523, 2817467]
    ⟨p2, p2, p3, p23, p523, p2817467⟩ (by decide +kernel)

theorem p406739730877 : Nat.Prime 406739730877 :=
  certified 406739730877 2 39 [2, 2, 3, 109, 5851, 53147]
    ⟨p2, p2, p3, p109, p5851, p53147⟩ (by decide +kernel)

theorem p406751848397 : Nat.Prime 406751848397 :=
  certified 406751848397 2 39 [2, 2, 6221, 16345919]
    ⟨p2, p2, p6221, p16345919⟩ (by decide +kernel)

theorem p406764603953 : Nat.Prime 406764603953 :=
  certified 406764603953 3 39 [2, 2, 2, 2, 7, 7, 1627, 318889]
    ⟨p2, p2, p2, p2, p7, p7, p1627, p318889⟩ (by decide +kernel)

theorem p406767155077 : Nat.Prime 406767155077 :=
  certified 406767155077 2 39 [2, 2, 3, 3, 3, 887, 4246181]
    ⟨p2, p2, p3, p3, p3, p887, p4246181⟩ (by decide +kernel)

theorem p406772257361 : Nat.Prime 406772257361 :=
  certified 406772257361 3 39 [2, 2, 2, 2, 5, 7, 7, 23, 47, 59, 1627]
    ⟨p2, p2, p2, p2, p5, p7, p7, p23, p47, p59, p1627⟩ (by decide +kernel)

theorem p406817334113 : Nat.Prime 406817334113 :=
  certified 406817334113 3 39 [2, 2, 2, 2, 2, 7, 83, 773, 28307]
    ⟨p2, p2, p2, p2, p2, p7, p83, p773, p28307⟩ (by decide +kernel)

theorem p406825833233 : Nat.Prime 406825833233 :=
  certified 406825833233 3 39 [2, 2, 2, 2, 7, 13, 29, 1571, 6133]
    ⟨p2, p2, p2, p2, p7, p13, p29, p1571, p6133⟩ (by decide +kernel)

theorem p406828384549 : Nat.Prime 406828384549 :=
  certified 406828384549 2 39 [2, 2, 3, 17, 3407, 585341]
    ⟨p2, p2, p3, p17, p3407, p585341⟩ (by decide +kernel)

theorem p406841141261 : Nat.Prime 406841141261 :=
  certified 406841141261 3 39 [2, 2, 5, 20342057063]
    ⟨p2, p2, p5, p20342057063⟩ (by decide +kernel)

theorem p406881964121 : Nat.Prime 406881964121 :=
  certified 406881964121 3 39 [2, 2, 2, 5, 227, 281, 159469]
    ⟨p2, p2, p2, p5, p227, p281, p159469⟩ (by decide +kernel)

theorem p406882281959 : Nat.Prime 406882281959 :=
  certified 406882281959 19 39 [2, 131, 4019, 386411]
    ⟨p2, p131, p4019, p386411⟩ (by decide +kernel)

theorem p406966167719 : Nat.Prime 406966167719 :=
  certified 406966167719 11 39 [2, 11, 11, 37, 887, 51241]
    ⟨p2, p11, p11, p37, p887, p51241⟩ (by decide +kernel)

theorem p407073348361 : Nat.Prime 407073348361 :=
  certified 407073348361 19 39 [2, 2, 2, 3, 3, 3, 5, 7, 17, 139, 22787]
    ⟨p2, p2, p2, p3, p3, p3, p5, p7, p17, p139, p22787⟩ (by decide +kernel)

theorem p407103974201 : Nat.Prime 407103974201 :=
  certified 407103974201 6 39 [2, 2, 2, 5, 5, 7, 11, 17, 853, 1823]
    ⟨p2, p2, p2, p5, p5, p7, p11, p17, p853, p1823⟩ (by decide +kernel)

theorem p407119287473 : Nat.Prime 407119287473 :=
  certified 407119287473 3 39 [2, 2, 2, 2, 79757, 319031]
    ⟨p2, p2, p2, p2, p79757, p319031⟩ (by decide +kernel)

theorem p407249461877 : Nat.Prime 407249461877 :=
  certified 407249461877 2 39 [2, 2, 19, 569, 9417479]
    ⟨p2, p2, p19, p569, p9417479⟩ (by decide +kernel)

theorem p407262224857 : Nat.Prime 407262224857 :=
  certified 407262224857 5 39 [2, 2, 2, 3, 101, 168012469]
    ⟨p2, p2, p2, p3, p101, p168012469⟩ (by decide +kernel)

theorem p407300516347 : Nat.Prime 407300516347 :=
  certified 407300516347 3 39 [2, 3, 23, 521, 5664977]
    ⟨p2, p3, p23, p521, p5664977⟩ (by decide +kernel)

theorem p407381571959 : Nat.Prime 407381571959 :=
  certified 407381571959 13 39 [2, 319133, 638263]
    ⟨p2, p319133, p638263⟩ (by decide +kernel)

theorem p407387315689 : Nat.Prime 407387315689 :=
  certified 407387315689 11 39 [2, 2, 2, 3, 29, 585326603]
    ⟨p2, p2, p2, p3, p29, p585326603⟩ (by decide +kernel)

theorem p407391219173 : Nat.Prime 407391219173 :=
  certified 407391219173 3 39 [2, 2, 7, 97, 2909, 51563]
    ⟨p2, p2, p7, p97, p2909, p51563⟩ (by decide +kernel)

theorem p407461358921 : Nat.Prime 407461358921 :=
  certified 407461358921 6 39 [2, 2, 2, 5, 7, 11, 19, 37, 227, 829]
    ⟨p2, p2, p2, p5, p7, p11, p19, p37, p227, p829⟩ (by decide +kernel)

theorem p407486892347 : Nat.Prime 407486892347 :=
  certified 407486892347 2 39 [2, 1117, 1129, 161561]
    ⟨p2, p1117, p1129, p161561⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
