import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S003
import SquareAdjacentStripPrimesD01S004
import SquareAdjacentStripPrimesD01S005
import SquareAdjacentStripPrimesD01S008
import SquareAdjacentStripPrimesD01S010
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S004
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S006
import SquareAdjacentStripPrimesD02S007
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S014
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S028
import SquareAdjacentStripPrimesD02S037
import SquareAdjacentStripPrimesD02S038
import SquareAdjacentStripPrimesD02S043
import SquareAdjacentStripPrimesD02S060
import SquareAdjacentStripPrimesD02S065
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S002
import SquareAdjacentStripPrimesD03S005
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S007
import SquareAdjacentStripPrimesD03S009
import SquareAdjacentStripPrimesD03S012
import SquareAdjacentStripPrimesD03S013
import SquareAdjacentStripPrimesD03S016
import SquareAdjacentStripPrimesD03S020
import SquareAdjacentStripPrimesD03S027
import SquareAdjacentStripPrimesD03S033
import SquareAdjacentStripPrimesD03S035
import SquareAdjacentStripPrimesD03S038
import SquareAdjacentStripPrimesD03S045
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
import SquareAdjacentStripPrimesD04S049
import SquareAdjacentStripPrimesD04S050
import SquareAdjacentStripPrimesD04S051
import SquareAdjacentStripPrimesD04S052
import SquareAdjacentStripPrimesD04S054
import SquareAdjacentStripPrimesD04S055
import SquareAdjacentStripPrimesD04S056
import SquareAdjacentStripPrimesD04S057
import SquareAdjacentStripPrimesD04S058
import SquareAdjacentStripPrimesD04S059
import SquareAdjacentStripPrimesD04S060
import SquareAdjacentStripPrimesD04S065
import SquareAdjacentStripPrimesD04S068
import SquareAdjacentStripPrimesD04S077
import SquareAdjacentStripPrimesD04S085
import SquareAdjacentStripPrimesD04S086
import SquareAdjacentStripPrimesD04S104
import SquareAdjacentStripPrimesD04S105
import SquareAdjacentStripPrimesD04S106

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p3273461550769 : Nat.Prime 3273461550769 :=
  certified 3273461550769 23 42 [2, 2, 2, 2, 3, 68197115641]
    ⟨p2, p2, p2, p2, p3, p68197115641⟩ (by decide +kernel)

theorem p3273635243717 : Nat.Prime 3273635243717 :=
  certified 3273635243717 2 42 [2, 2, 818408810929]
    ⟨p2, p2, p818408810929⟩ (by decide +kernel)

theorem p3273895790857 : Nat.Prime 3273895790857 :=
  certified 3273895790857 5 42 [2, 2, 2, 3, 3, 50261, 904693]
    ⟨p2, p2, p2, p3, p3, p50261, p904693⟩ (by decide +kernel)

theorem p3273975404507 : Nat.Prime 3273975404507 :=
  certified 3273975404507 2 42 [2, 19, 19, 4534591973]
    ⟨p2, p19, p19, p4534591973⟩ (by decide +kernel)

theorem p3274004355179 : Nat.Prime 3274004355179 :=
  certified 3274004355179 2 42 [2, 37, 44243302097]
    ⟨p2, p37, p44243302097⟩ (by decide +kernel)

theorem p3274351773269 : Nat.Prime 3274351773269 :=
  certified 3274351773269 2 42 [2, 2, 8269, 98994793]
    ⟨p2, p2, p8269, p98994793⟩ (by decide +kernel)

theorem p3274474821557 : Nat.Prime 3274474821557 :=
  certified 3274474821557 2 42 [2, 2, 1481, 552747269]
    ⟨p2, p2, p1481, p552747269⟩ (by decide +kernel)

theorem p3274909128053 : Nat.Prime 3274909128053 :=
  certified 3274909128053 2 42 [2, 2, 101, 6421, 1262453]
    ⟨p2, p2, p101, p6421, p1262453⟩ (by decide +kernel)

theorem p3275372420399 : Nat.Prime 3275372420399 :=
  certified 3275372420399 7 42 [2, 13, 709, 177681047]
    ⟨p2, p13, p709, p177681047⟩ (by decide +kernel)

theorem p3275459291327 : Nat.Prime 3275459291327 :=
  certified 3275459291327 5 42 [2, 1637729645663]
    ⟨p2, p1637729645663⟩ (by decide +kernel)

theorem p3275560642177 : Nat.Prime 3275560642177 :=
  certified 3275560642177 5 42 [2, 2, 2, 2, 2, 2, 2, 3, 3, 28279, 100547]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p28279, p100547⟩ (by decide +kernel)

theorem p3275589599869 : Nat.Prime 3275589599869 :=
  certified 3275589599869 2 42 [2, 2, 3, 53, 79, 65193647]
    ⟨p2, p2, p3, p53, p79, p65193647⟩ (by decide +kernel)

theorem p3275799545903 : Nat.Prime 3275799545903 :=
  certified 3275799545903 5 42 [2, 13, 125992290227]
    ⟨p2, p13, p125992290227⟩ (by decide +kernel)

theorem p3275871943943 : Nat.Prime 3275871943943 :=
  certified 3275871943943 5 42 [2, 13, 23, 37, 83, 1783799]
    ⟨p2, p13, p23, p37, p83, p1783799⟩ (by decide +kernel)

theorem p3276103619993 : Nat.Prime 3276103619993 :=
  certified 3276103619993 3 42 [2, 2, 2, 7, 127, 509, 904999]
    ⟨p2, p2, p2, p7, p127, p509, p904999⟩ (by decide +kernel)

theorem p3276820419581 : Nat.Prime 3276820419581 :=
  certified 3276820419581 2 42 [2, 2, 5, 163841020979]
    ⟨p2, p2, p5, p163841020979⟩ (by decide +kernel)

theorem p3276871104917 : Nat.Prime 3276871104917 :=
  certified 3276871104917 2 42 [2, 2, 103, 1009, 7882627]
    ⟨p2, p2, p103, p1009, p7882627⟩ (by decide +kernel)

theorem p3276972478061 : Nat.Prime 3276972478061 :=
  certified 3276972478061 2 42 [2, 2, 5, 101, 1622263603]
    ⟨p2, p2, p5, p101, p1622263603⟩ (by decide +kernel)

theorem p3277015923787 : Nat.Prime 3277015923787 :=
  certified 3277015923787 3 42 [2, 3, 11, 431, 115201291]
    ⟨p2, p3, p11, p431, p115201291⟩ (by decide +kernel)

theorem p3277392466463 : Nat.Prime 3277392466463 :=
  certified 3277392466463 5 42 [2, 311, 887, 5940383]
    ⟨p2, p311, p887, p5940383⟩ (by decide +kernel)

theorem p3277624197229 : Nat.Prime 3277624197229 :=
  certified 3277624197229 2 42 [2, 2, 3, 273135349769]
    ⟨p2, p2, p3, p273135349769⟩ (by decide +kernel)

theorem p3277631438833 : Nat.Prime 3277631438833 :=
  certified 3277631438833 15 42 [2, 2, 2, 2, 3, 68283988309]
    ⟨p2, p2, p2, p2, p3, p68283988309⟩ (by decide +kernel)

theorem p3277826967433 : Nat.Prime 3277826967433 :=
  certified 3277826967433 5 42 [2, 2, 2, 3, 89, 89, 17242283]
    ⟨p2, p2, p2, p3, p89, p89, p17242283⟩ (by decide +kernel)

theorem p3278189072489 : Nat.Prime 3278189072489 :=
  certified 3278189072489 3 42 [2, 2, 2, 11, 41149, 905299]
    ⟨p2, p2, p2, p11, p41149, p905299⟩ (by decide +kernel)

theorem p3278297708447 : Nat.Prime 3278297708447 :=
  certified 3278297708447 5 42 [2, 1639148854223]
    ⟨p2, p1639148854223⟩ (by decide +kernel)

theorem p3278514984793 : Nat.Prime 3278514984793 :=
  certified 3278514984793 5 42 [2, 2, 2, 3, 5659, 24139387]
    ⟨p2, p2, p2, p3, p5659, p24139387⟩ (by decide +kernel)

theorem p3278717782709 : Nat.Prime 3278717782709 :=
  certified 3278717782709 2 42 [2, 2, 17, 48216437981]
    ⟨p2, p2, p17, p48216437981⟩ (by decide +kernel)

theorem p3279065450741 : Nat.Prime 3279065450741 :=
  certified 3279065450741 2 42 [2, 2, 5, 163953272537]
    ⟨p2, p2, p5, p163953272537⟩ (by decide +kernel)

theorem p3279239291677 : Nat.Prime 3279239291677 :=
  certified 3279239291677 2 42 [2, 2, 3, 1301, 210046073]
    ⟨p2, p2, p3, p1301, p210046073⟩ (by decide +kernel)

theorem p3280514265781 : Nat.Prime 3280514265781 :=
  certified 3280514265781 2 42 [2, 2, 3, 5, 54675237763]
    ⟨p2, p2, p3, p5, p54675237763⟩ (by decide +kernel)

theorem p3281086636127 : Nat.Prime 3281086636127 :=
  certified 3281086636127 5 42 [2, 13, 126195639851]
    ⟨p2, p13, p126195639851⟩ (by decide +kernel)

theorem p3281434429201 : Nat.Prime 3281434429201 :=
  certified 3281434429201 7 42 [2, 2, 2, 2, 3, 5, 5, 36229, 75479]
    ⟨p2, p2, p2, p2, p3, p5, p5, p36229, p75479⟩ (by decide +kernel)

theorem p3281905429601 : Nat.Prime 3281905429601 :=
  certified 3281905429601 6 42 [2, 2, 2, 2, 2, 5, 5, 7, 647, 905803]
    ⟨p2, p2, p2, p2, p2, p5, p5, p7, p647, p905803⟩ (by decide +kernel)

theorem p3282977986181 : Nat.Prime 3282977986181 :=
  certified 3282977986181 2 42 [2, 2, 5, 43, 6997, 545579]
    ⟨p2, p2, p5, p43, p6997, p545579⟩ (by decide +kernel)

theorem p3282992481347 : Nat.Prime 3282992481347 :=
  certified 3282992481347 2 42 [2, 1641496240673]
    ⟨p2, p1641496240673⟩ (by decide +kernel)

theorem p3283282392277 : Nat.Prime 3283282392277 :=
  certified 3283282392277 2 42 [2, 2, 3, 273606866023]
    ⟨p2, p2, p3, p273606866023⟩ (by decide +kernel)

theorem p3283557819427 : Nat.Prime 3283557819427 :=
  certified 3283557819427 3 42 [2, 3, 3, 385877, 472741]
    ⟨p2, p3, p3, p385877, p472741⟩ (by decide +kernel)

theorem p3283717282607 : Nat.Prime 3283717282607 :=
  certified 3283717282607 5 42 [2, 733, 2239916291]
    ⟨p2, p733, p2239916291⟩ (by decide +kernel)

theorem p3283912992629 : Nat.Prime 3283912992629 :=
  certified 3283912992629 2 42 [2, 2, 43, 19092517399]
    ⟨p2, p2, p43, p19092517399⟩ (by decide +kernel)

theorem p3284166699349 : Nat.Prime 3284166699349 :=
  certified 3284166699349 2 42 [2, 2, 3, 183283, 1493213]
    ⟨p2, p2, p3, p183283, p1493213⟩ (by decide +kernel)

theorem p3284188445617 : Nat.Prime 3284188445617 :=
  certified 3284188445617 11 42 [2, 2, 2, 2, 3, 13, 5263122509]
    ⟨p2, p2, p2, p2, p3, p13, p5263122509⟩ (by decide +kernel)

theorem p3284318928353 : Nat.Prime 3284318928353 :=
  certified 3284318928353 3 42 [2, 2, 2, 2, 2, 7, 11, 1471, 906133]
    ⟨p2, p2, p2, p2, p2, p7, p11, p1471, p906133⟩ (by decide +kernel)

theorem p3284645144861 : Nat.Prime 3284645144861 :=
  certified 3284645144861 2 42 [2, 2, 5, 131, 1253681353]
    ⟨p2, p2, p5, p131, p1253681353⟩ (by decide +kernel)

theorem p3284652394301 : Nat.Prime 3284652394301 :=
  certified 3284652394301 2 42 [2, 2, 5, 5, 32846523943]
    ⟨p2, p2, p5, p5, p32846523943⟩ (by decide +kernel)

theorem p3284797384361 : Nat.Prime 3284797384361 :=
  certified 3284797384361 3 42 [2, 2, 2, 5, 90619, 906211]
    ⟨p2, p2, p2, p5, p90619, p906211⟩ (by decide +kernel)

theorem p3284826383227 : Nat.Prime 3284826383227 :=
  certified 3284826383227 7 42 [2, 3, 2791, 196155881]
    ⟨p2, p3, p2791, p196155881⟩ (by decide +kernel)

theorem p3284906129591 : Nat.Prime 3284906129591 :=
  certified 3284906129591 7 42 [2, 5, 328490612959]
    ⟨p2, p5, p328490612959⟩ (by decide +kernel)

theorem p3284935128677 : Nat.Prime 3284935128677 :=
  certified 3284935128677 2 42 [2, 2, 151, 5438634319]
    ⟨p2, p2, p151, p5438634319⟩ (by decide +kernel)

theorem p3284971377577 : Nat.Prime 3284971377577 :=
  certified 3284971377577 11 42 [2, 2, 2, 3, 7, 73, 2069, 129461]
    ⟨p2, p2, p2, p3, p7, p73, p2069, p129461⟩ (by decide +kernel)

theorem p3285000376841 : Nat.Prime 3285000376841 :=
  certified 3285000376841 6 42 [2, 2, 2, 5, 7, 13, 6971, 129461]
    ⟨p2, p2, p2, p5, p7, p13, p6971, p129461⟩ (by decide +kernel)

theorem p3285196125109 : Nat.Prime 3285196125109 :=
  certified 3285196125109 6 42 [2, 2, 3, 101, 2710557859]
    ⟨p2, p2, p3, p101, p2710557859⟩ (by decide +kernel)

theorem p3285783404707 : Nat.Prime 3285783404707 :=
  certified 3285783404707 2 42 [2, 3, 11, 29179, 1706179]
    ⟨p2, p3, p11, p29179, p1706179⟩ (by decide +kernel)

theorem p3286305475469 : Nat.Prime 3286305475469 :=
  certified 3286305475469 2 42 [2, 2, 277, 5501, 539171]
    ⟨p2, p2, p277, p5501, p539171⟩ (by decide +kernel)

theorem p3286327229303 : Nat.Prime 3286327229303 :=
  certified 3286327229303 5 42 [2, 13, 37, 3416140571]
    ⟨p2, p13, p37, p3416140571⟩ (by decide +kernel)

theorem p3286428748181 : Nat.Prime 3286428748181 :=
  certified 3286428748181 2 42 [2, 2, 5, 164321437409]
    ⟨p2, p2, p5, p164321437409⟩ (by decide +kernel)

theorem p3286631790587 : Nat.Prime 3286631790587 :=
  certified 3286631790587 2 42 [2, 1643315895293]
    ⟨p2, p1643315895293⟩ (by decide +kernel)

theorem p3286668048649 : Nat.Prime 3286668048649 :=
  certified 3286668048649 11 42 [2, 2, 2, 3, 2383, 57467269]
    ⟨p2, p2, p2, p3, p2383, p57467269⟩ (by decide +kernel)

theorem p3286907358269 : Nat.Prime 3286907358269 :=
  certified 3286907358269 2 42 [2, 2, 821726839567]
    ⟨p2, p2, p821726839567⟩ (by decide +kernel)

theorem p3287538306629 : Nat.Prime 3287538306629 :=
  certified 3287538306629 2 42 [2, 2, 11587, 70931611]
    ⟨p2, p2, p11587, p70931611⟩ (by decide +kernel)

theorem p3287734130501 : Nat.Prime 3287734130501 :=
  certified 3287734130501 10 42 [2, 2, 5, 5, 5, 6575468261]
    ⟨p2, p2, p5, p5, p5, p6575468261⟩ (by decide +kernel)

theorem p3288024250661 : Nat.Prime 3288024250661 :=
  certified 3288024250661 2 42 [2, 2, 5, 47, 373, 9377743]
    ⟨p2, p2, p5, p47, p373, p9377743⟩ (by decide +kernel)

theorem p3288154808927 : Nat.Prime 3288154808927 :=
  certified 3288154808927 5 42 [2, 13, 23, 347, 15846071]
    ⟨p2, p13, p23, p347, p15846071⟩ (by decide +kernel)

theorem p3289438769741 : Nat.Prime 3289438769741 :=
  certified 3289438769741 2 42 [2, 2, 5, 17, 9674819911]
    ⟨p2, p2, p5, p17, p9674819911⟩ (by decide +kernel)

theorem p3289975641229 : Nat.Prime 3289975641229 :=
  certified 3289975641229 2 42 [2, 2, 3, 367, 747042607]
    ⟨p2, p2, p3, p367, p747042607⟩ (by decide +kernel)

theorem p3290026428461 : Nat.Prime 3290026428461 :=
  certified 3290026428461 2 42 [2, 2, 5, 17, 9676548319]
    ⟨p2, p2, p5, p17, p9676548319⟩ (by decide +kernel)

theorem p3290483532899 : Nat.Prime 3290483532899 :=
  certified 3290483532899 2 42 [2, 47, 20029, 1747723]
    ⟨p2, p47, p20029, p1747723⟩ (by decide +kernel)

theorem p3290897130887 : Nat.Prime 3290897130887 :=
  certified 3290897130887 5 42 [2, 409, 4023101627]
    ⟨p2, p409, p4023101627⟩ (by decide +kernel)

theorem p3293110684027 : Nat.Prime 3293110684027 :=
  certified 3293110684027 3 42 [2, 3, 3, 17, 10761799621]
    ⟨p2, p3, p3, p17, p10761799621⟩ (by decide +kernel)

theorem p3293183272147 : Nat.Prime 3293183272147 :=
  certified 3293183272147 3 42 [2, 3, 548863878691]
    ⟨p2, p3, p548863878691⟩ (by decide +kernel)

theorem p3293205048781 : Nat.Prime 3293205048781 :=
  certified 3293205048781 2 42 [2, 2, 3, 5, 3623, 15149531]
    ⟨p2, p2, p3, p5, p3623, p15149531⟩ (by decide +kernel)

theorem p3293270379149 : Nat.Prime 3293270379149 :=
  certified 3293270379149 2 42 [2, 2, 43, 14843, 1289963]
    ⟨p2, p2, p43, p14843, p1289963⟩ (by decide +kernel)

theorem p3294700546667 : Nat.Prime 3294700546667 :=
  certified 3294700546667 2 42 [2, 2281, 722205293]
    ⟨p2, p2281, p722205293⟩ (by decide +kernel)

theorem p3295012757063 : Nat.Prime 3295012757063 :=
  certified 3295012757063 5 42 [2, 13, 337, 376057151]
    ⟨p2, p13, p337, p376057151⟩ (by decide +kernel)

theorem p3295506514607 : Nat.Prime 3295506514607 :=
  certified 3295506514607 5 42 [2, 37, 62627, 711097]
    ⟨p2, p37, p62627, p711097⟩ (by decide +kernel)

theorem p3295775192089 : Nat.Prime 3295775192089 :=
  certified 3295775192089 17 42 [2, 2, 2, 3, 8147, 16855771]
    ⟨p2, p2, p2, p3, p8147, p16855771⟩ (by decide +kernel)

theorem p3295920428069 : Nat.Prime 3295920428069 :=
  certified 3295920428069 2 42 [2, 2, 392599, 2098783]
    ⟨p2, p2, p392599, p2098783⟩ (by decide +kernel)

theorem p3296029356989 : Nat.Prime 3296029356989 :=
  certified 3296029356989 2 42 [2, 2, 193, 64403, 66293]
    ⟨p2, p2, p193, p64403, p66293⟩ (by decide +kernel)

theorem p3297126008389 : Nat.Prime 3297126008389 :=
  certified 3297126008389 2 42 [2, 2, 3, 50957, 5392007]
    ⟨p2, p2, p3, p50957, p5392007⟩ (by decide +kernel)

theorem p3297162324311 : Nat.Prime 3297162324311 :=
  certified 3297162324311 7 42 [2, 5, 329716232431]
    ⟨p2, p5, p329716232431⟩ (by decide +kernel)

theorem p3297278537261 : Nat.Prime 3297278537261 :=
  certified 3297278537261 2 42 [2, 2, 5, 2399, 68721937]
    ⟨p2, p2, p5, p2399, p68721937⟩ (by decide +kernel)

theorem p3297532759919 : Nat.Prime 3297532759919 :=
  certified 3297532759919 13 42 [2, 35879, 45953521]
    ⟨p2, p35879, p45953521⟩ (by decide +kernel)

theorem p3297648979237 : Nat.Prime 3297648979237 :=
  certified 3297648979237 2 42 [2, 2, 3, 274804081603]
    ⟨p2, p2, p3, p274804081603⟩ (by decide +kernel)

theorem p3297954064667 : Nat.Prime 3297954064667 :=
  certified 3297954064667 2 42 [2, 29, 56861276977]
    ⟨p2, p29, p56861276977⟩ (by decide +kernel)

theorem p3298753165007 : Nat.Prime 3298753165007 :=
  certified 3298753165007 5 42 [2, 13, 733, 173090207]
    ⟨p2, p13, p733, p173090207⟩ (by decide +kernel)

theorem p3299348920753 : Nat.Prime 3299348920753 :=
  certified 3299348920753 5 42 [2, 2, 2, 2, 3, 3, 3, 33637, 227053]
    ⟨p2, p2, p2, p2, p3, p3, p3, p33637, p227053⟩ (by decide +kernel)

theorem p3299385249239 : Nat.Prime 3299385249239 :=
  certified 3299385249239 7 42 [2, 13, 47, 71, 38027999]
    ⟨p2, p13, p47, p71, p38027999⟩ (by decide +kernel)

theorem p3299414312021 : Nat.Prime 3299414312021 :=
  certified 3299414312021 2 42 [2, 2, 5, 164970715601]
    ⟨p2, p2, p5, p164970715601⟩ (by decide +kernel)

theorem p3299886600457 : Nat.Prime 3299886600457 :=
  certified 3299886600457 5 42 [2, 2, 2, 3, 302759, 454141]
    ⟨p2, p2, p2, p3, p302759, p454141⟩ (by decide +kernel)

theorem p3299973795869 : Nat.Prime 3299973795869 :=
  certified 3299973795869 2 42 [2, 2, 59, 13982939813]
    ⟨p2, p2, p59, p13982939813⟩ (by decide +kernel)

theorem p3300322589029 : Nat.Prime 3300322589029 :=
  certified 3300322589029 2 42 [2, 2, 3, 3, 3, 17, 1797561323]
    ⟨p2, p2, p3, p3, p3, p17, p1797561323⟩ (by decide +kernel)

theorem p3300649599139 : Nat.Prime 3300649599139 :=
  certified 3300649599139 2 42 [2, 3, 550108266523]
    ⟨p2, p3, p550108266523⟩ (by decide +kernel)

theorem p3300678667541 : Nat.Prime 3300678667541 :=
  certified 3300678667541 3 42 [2, 2, 5, 165033933377]
    ⟨p2, p2, p5, p165033933377⟩ (by decide +kernel)

theorem p3301790628887 : Nat.Prime 3301790628887 :=
  certified 3301790628887 5 42 [2, 1650895314443]
    ⟨p2, p1650895314443⟩ (by decide +kernel)

theorem p3301805165543 : Nat.Prime 3301805165543 :=
  certified 3301805165543 5 42 [2, 13, 126992506367]
    ⟨p2, p13, p126992506367⟩ (by decide +kernel)

theorem p3301848775789 : Nat.Prime 3301848775789 :=
  certified 3301848775789 10 42 [2, 2, 3, 275154064649]
    ⟨p2, p2, p3, p275154064649⟩ (by decide +kernel)

theorem p3302459349263 : Nat.Prime 3302459349263 :=
  certified 3302459349263 5 42 [2, 1651229674631]
    ⟨p2, p1651229674631⟩ (by decide +kernel)

theorem p3303709747319 : Nat.Prime 3303709747319 :=
  certified 3303709747319 7 42 [2, 1651854873659]
    ⟨p2, p1651854873659⟩ (by decide +kernel)

theorem p3304516815073 : Nat.Prime 3304516815073 :=
  certified 3304516815073 5 42 [2, 2, 2, 2, 2, 3, 3, 11, 2753, 378893]
    ⟨p2, p2, p2, p2, p2, p3, p3, p11, p2753, p378893⟩ (by decide +kernel)

theorem p3305120363939 : Nat.Prime 3305120363939 :=
  certified 3305120363939 2 42 [2, 29, 383, 148785467]
    ⟨p2, p29, p383, p148785467⟩ (by decide +kernel)

theorem p3305883967511 : Nat.Prime 3305883967511 :=
  certified 3305883967511 11 42 [2, 5, 330588396751]
    ⟨p2, p5, p330588396751⟩ (by decide +kernel)

theorem p3305971241303 : Nat.Prime 3305971241303 :=
  certified 3305971241303 5 42 [2, 1652985620651]
    ⟨p2, p1652985620651⟩ (by decide +kernel)

theorem p3306000334073 : Nat.Prime 3306000334073 :=
  certified 3306000334073 3 42 [2, 2, 2, 251, 1811, 909119]
    ⟨p2, p2, p2, p251, p1811, p909119⟩ (by decide +kernel)

theorem p3306240346247 : Nat.Prime 3306240346247 :=
  certified 3306240346247 5 42 [2, 709, 2331622247]
    ⟨p2, p709, p2331622247⟩ (by decide +kernel)

theorem p3306480367117 : Nat.Prime 3306480367117 :=
  certified 3306480367117 6 42 [2, 2, 3, 275540030593]
    ⟨p2, p2, p3, p275540030593⟩ (by decide +kernel)

theorem p3308728257587 : Nat.Prime 3308728257587 :=
  certified 3308728257587 2 42 [2, 15823, 104554391]
    ⟨p2, p15823, p104554391⟩ (by decide +kernel)

theorem p3309004750487 : Nat.Prime 3309004750487 :=
  certified 3309004750487 5 42 [2, 421, 3929934383]
    ⟨p2, p421, p3929934383⟩ (by decide +kernel)

theorem p3309426787487 : Nat.Prime 3309426787487 :=
  certified 3309426787487 5 42 [2, 1654713393743]
    ⟨p2, p1654713393743⟩ (by decide +kernel)

theorem p3309448617677 : Nat.Prime 3309448617677 :=
  certified 3309448617677 2 42 [2, 2, 1061, 779794679]
    ⟨p2, p2, p1061, p779794679⟩ (by decide +kernel)

theorem p3309550493087 : Nat.Prime 3309550493087 :=
  certified 3309550493087 5 42 [2, 47, 59, 596745491]
    ⟨p2, p47, p59, p596745491⟩ (by decide +kernel)

theorem p3309710586059 : Nat.Prime 3309710586059 :=
  certified 3309710586059 6 42 [2, 103, 16066556243]
    ⟨p2, p103, p16066556243⟩ (by decide +kernel)

theorem p3309746971439 : Nat.Prime 3309746971439 :=
  certified 3309746971439 89 42 [2, 1654873485719]
    ⟨p2, p1654873485719⟩ (by decide +kernel)

theorem p3309754248527 : Nat.Prime 3309754248527 :=
  certified 3309754248527 5 42 [2, 11, 479, 314078027]
    ⟨p2, p11, p479, p314078027⟩ (by decide +kernel)

theorem p3310205443513 : Nat.Prime 3310205443513 :=
  certified 3310205443513 5 42 [2, 2, 2, 3, 11, 79, 158717177]
    ⟨p2, p2, p2, p3, p11, p79, p158717177⟩ (by decide +kernel)

theorem p3310300052909 : Nat.Prime 3310300052909 :=
  certified 3310300052909 2 42 [2, 2, 17, 48680883131]
    ⟨p2, p2, p17, p48680883131⟩ (by decide +kernel)

theorem p3310729450153 : Nat.Prime 3310729450153 :=
  certified 3310729450153 5 42 [2, 2, 2, 3, 29, 10457, 454891]
    ⟨p2, p2, p2, p3, p29, p10457, p454891⟩ (by decide +kernel)

theorem p3311340844661 : Nat.Prime 3311340844661 :=
  certified 3311340844661 2 42 [2, 2, 5, 43, 3850396331]
    ⟨p2, p2, p5, p43, p3850396331⟩ (by decide +kernel)

theorem p3311602887959 : Nat.Prime 3311602887959 :=
  certified 3311602887959 7 42 [2, 47, 35229817957]
    ⟨p2, p47, p35229817957⟩ (by decide +kernel)

theorem p3312243481823 : Nat.Prime 3312243481823 :=
  certified 3312243481823 10 42 [2, 11, 150556521901]
    ⟨p2, p11, p150556521901⟩ (by decide +kernel)

theorem p3312432760003 : Nat.Prime 3312432760003 :=
  certified 3312432760003 12 42 [2, 3, 47, 89, 131979949]
    ⟨p2, p3, p47, p89, p131979949⟩ (by decide +kernel)

theorem p3312585642599 : Nat.Prime 3312585642599 :=
  certified 3312585642599 7 42 [2, 2999, 552281701]
    ⟨p2, p2999, p552281701⟩ (by decide +kernel)

theorem p3312723967909 : Nat.Prime 3312723967909 :=
  certified 3312723967909 6 42 [2, 2, 3, 276060330659]
    ⟨p2, p2, p3, p276060330659⟩ (by decide +kernel)

theorem p3313262736167 : Nat.Prime 3313262736167 :=
  certified 3313262736167 5 42 [2, 37, 44773820759]
    ⟨p2, p37, p44773820759⟩ (by decide +kernel)

theorem p3313350107737 : Nat.Prime 3313350107737 :=
  certified 3313350107737 5 42 [2, 2, 2, 3, 223, 241, 2568823]
    ⟨p2, p2, p2, p3, p223, p241, p2568823⟩ (by decide +kernel)

theorem p3313969025573 : Nat.Prime 3313969025573 :=
  certified 3313969025573 2 42 [2, 2, 414539, 1998587]
    ⟨p2, p2, p414539, p1998587⟩ (by decide +kernel)

theorem p3314253019061 : Nat.Prime 3314253019061 :=
  certified 3314253019061 2 42 [2, 2, 5, 419, 395495587]
    ⟨p2, p2, p5, p419, p395495587⟩ (by decide +kernel)

theorem p3314646260687 : Nat.Prime 3314646260687 :=
  certified 3314646260687 5 42 [2, 2437, 680066939]
    ⟨p2, p2437, p680066939⟩ (by decide +kernel)

theorem p3314704520669 : Nat.Prime 3314704520669 :=
  certified 3314704520669 2 42 [2, 2, 7013, 118162859]
    ⟨p2, p2, p7013, p118162859⟩ (by decide +kernel)

theorem p3315119637983 : Nat.Prime 3315119637983 :=
  certified 3315119637983 5 42 [2, 23, 3301, 21832117]
    ⟨p2, p23, p3301, p21832117⟩ (by decide +kernel)

theorem p3315250733027 : Nat.Prime 3315250733027 :=
  certified 3315250733027 5 42 [2, 29, 587, 97375631]
    ⟨p2, p29, p587, p97375631⟩ (by decide +kernel)

theorem p3315389114039 : Nat.Prime 3315389114039 :=
  certified 3315389114039 7 42 [2, 3767, 440056957]
    ⟨p2, p3767, p440056957⟩ (by decide +kernel)

theorem p3315520214437 : Nat.Prime 3315520214437 :=
  certified 3315520214437 2 42 [2, 2, 3, 276293351203]
    ⟨p2, p2, p3, p276293351203⟩ (by decide +kernel)

theorem p3315847976789 : Nat.Prime 3315847976789 :=
  certified 3315847976789 2 42 [2, 2, 101, 8207544497]
    ⟨p2, p2, p101, p8207544497⟩ (by decide +kernel)

theorem p3315928098949 : Nat.Prime 3315928098949 :=
  certified 3315928098949 6 42 [2, 2, 3, 9421, 29330999]
    ⟨p2, p2, p3, p9421, p29330999⟩ (by decide +kernel)

theorem p3316175755181 : Nat.Prime 3316175755181 :=
  certified 3316175755181 2 42 [2, 2, 5, 337, 492014207]
    ⟨p2, p2, p5, p337, p492014207⟩ (by decide +kernel)

theorem p3316408852193 : Nat.Prime 3316408852193 :=
  certified 3316408852193 3 42 [2, 2, 2, 2, 2, 619, 1471, 113819]
    ⟨p2, p2, p2, p2, p2, p619, p1471, p113819⟩ (by decide +kernel)

theorem p3316649241869 : Nat.Prime 3316649241869 :=
  certified 3316649241869 2 42 [2, 2, 41, 20223470987]
    ⟨p2, p2, p41, p20223470987⟩ (by decide +kernel)

theorem p3317202899753 : Nat.Prime 3317202899753 :=
  certified 3317202899753 3 42 [2, 2, 2, 7, 29, 2243, 910661]
    ⟨p2, p2, p2, p7, p29, p2243, p910661⟩ (by decide +kernel)

theorem p3317851320193 : Nat.Prime 3317851320193 :=
  certified 3317851320193 13 42 [2, 2, 2, 2, 2, 2, 2, 3, 3, 2880079271]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p2880079271⟩ (by decide +kernel)

theorem p3318558099469 : Nat.Prime 3318558099469 :=
  certified 3318558099469 2 42 [2, 2, 3, 43481, 6360169]
    ⟨p2, p2, p3, p43481, p6360169⟩ (by decide +kernel)

theorem p3319673067769 : Nat.Prime 3319673067769 :=
  certified 3319673067769 13 42 [2, 2, 2, 3, 233, 739, 803311]
    ⟨p2, p2, p2, p3, p233, p739, p803311⟩ (by decide +kernel)

theorem p3319782388717 : Nat.Prime 3319782388717 :=
  certified 3319782388717 2 42 [2, 2, 3, 859, 322058827]
    ⟨p2, p2, p3, p859, p322058827⟩ (by decide +kernel)

theorem p3320853827033 : Nat.Prime 3320853827033 :=
  certified 3320853827033 5 42 [2, 2, 2, 7, 37, 1759, 911159]
    ⟨p2, p2, p2, p7, p37, p1759, p911159⟩ (by decide +kernel)

theorem p3321181852699 : Nat.Prime 3321181852699 :=
  certified 3321181852699 7 42 [2, 3, 17, 29, 1122779531]
    ⟨p2, p3, p17, p29, p1122779531⟩ (by decide +kernel)

theorem p3321283908659 : Nat.Prime 3321283908659 :=
  certified 3321283908659 2 42 [2, 1660641954329]
    ⟨p2, p1660641954329⟩ (by decide +kernel)

theorem p3321458865143 : Nat.Prime 3321458865143 :=
  certified 3321458865143 5 42 [2, 11, 150975402961]
    ⟨p2, p11, p150975402961⟩ (by decide +kernel)

theorem p3321480735037 : Nat.Prime 3321480735037 :=
  certified 3321480735037 6 42 [2, 2, 3, 3, 17, 17, 319250359]
    ⟨p2, p2, p3, p3, p17, p17, p319250359⟩ (by decide +kernel)

theorem p3321721308469 : Nat.Prime 3321721308469 :=
  certified 3321721308469 10 42 [2, 2, 3, 181, 1529337619]
    ⟨p2, p2, p3, p181, p1529337619⟩ (by decide +kernel)

theorem p3322530573959 : Nat.Prime 3322530573959 :=
  certified 3322530573959 7 42 [2, 1661265286979]
    ⟨p2, p1661265286979⟩ (by decide +kernel)

theorem p3322858682587 : Nat.Prime 3322858682587 :=
  certified 3322858682587 11 42 [2, 3, 553809780431]
    ⟨p2, p3, p553809780431⟩ (by decide +kernel)

theorem p3323208682993 : Nat.Prime 3323208682993 :=
  certified 3323208682993 5 42 [2, 2, 2, 2, 3, 11, 701, 8978539]
    ⟨p2, p2, p2, p2, p3, p11, p701, p8978539⟩ (by decide +kernel)

theorem p3323361814027 : Nat.Prime 3323361814027 :=
  certified 3323361814027 3 42 [2, 3, 81839, 6768089]
    ⟨p2, p3, p81839, p6768089⟩ (by decide +kernel)

theorem p3323405565287 : Nat.Prime 3323405565287 :=
  certified 3323405565287 5 42 [2, 268777, 6182459]
    ⟨p2, p268777, p6182459⟩ (by decide +kernel)

theorem p3323522240639 : Nat.Prime 3323522240639 :=
  certified 3323522240639 31 42 [2, 61, 27241985579]
    ⟨p2, p61, p27241985579⟩ (by decide +kernel)

theorem p3324018129667 : Nat.Prime 3324018129667 :=
  certified 3324018129667 7 42 [2, 3, 13, 19, 139, 16136167]
    ⟨p2, p3, p13, p19, p139, p16136167⟩ (by decide +kernel)

theorem p3324025422469 : Nat.Prime 3324025422469 :=
  certified 3324025422469 2 42 [2, 2, 3, 3, 3, 17, 29, 211, 295877]
    ⟨p2, p2, p3, p3, p3, p17, p29, p211, p295877⟩ (by decide +kernel)

theorem p3324083764829 : Nat.Prime 3324083764829 :=
  certified 3324083764829 2 42 [2, 2, 337, 2465937511]
    ⟨p2, p2, p337, p2465937511⟩ (by decide +kernel)

theorem p3324375483929 : Nat.Prime 3324375483929 :=
  certified 3324375483929 3 42 [2, 2, 2, 455827, 911633]
    ⟨p2, p2, p2, p455827, p911633⟩ (by decide +kernel)

theorem p3324397363823 : Nat.Prime 3324397363823 :=
  certified 3324397363823 5 42 [2, 71, 31019, 754739]
    ⟨p2, p71, p31019, p754739⟩ (by decide +kernel)

theorem p3324703684103 : Nat.Prime 3324703684103 :=
  certified 3324703684103 5 42 [2, 1031, 9479, 170099]
    ⟨p2, p1031, p9479, p170099⟩ (by decide +kernel)

theorem p3324834968491 : Nat.Prime 3324834968491 :=
  certified 3324834968491 10 42 [2, 3, 3, 3, 3, 3, 5, 7, 195463549]
    ⟨p2, p3, p3, p3, p3, p3, p5, p7, p195463549⟩ (by decide +kernel)

theorem p3324944373433 : Nat.Prime 3324944373433 :=
  certified 3324944373433 10 42 [2, 2, 2, 3, 11, 12594486263]
    ⟨p2, p2, p2, p3, p11, p12594486263⟩ (by decide +kernel)

theorem p3325447663381 : Nat.Prime 3325447663381 :=
  certified 3325447663381 11 42 [2, 2, 3, 3, 5, 79, 233857079]
    ⟨p2, p2, p3, p3, p5, p79, p233857079⟩ (by decide +kernel)

theorem p3325746737491 : Nat.Prime 3325746737491 :=
  certified 3325746737491 10 42 [2, 3, 5, 110858224583]
    ⟨p2, p3, p5, p110858224583⟩ (by decide +kernel)

theorem p3326293858957 : Nat.Prime 3326293858957 :=
  certified 3326293858957 2 42 [2, 2, 3, 127, 2182607519]
    ⟨p2, p2, p3, p127, p2182607519⟩ (by decide +kernel)

theorem p3326381402347 : Nat.Prime 3326381402347 :=
  certified 3326381402347 2 42 [2, 3, 3, 3, 3, 2777, 7394029]
    ⟨p2, p3, p3, p3, p3, p2777, p7394029⟩ (by decide +kernel)

theorem p3327242309141 : Nat.Prime 3327242309141 :=
  certified 3327242309141 2 42 [2, 2, 5, 166362115457]
    ⟨p2, p2, p5, p166362115457⟩ (by decide +kernel)

theorem p3328183597499 : Nat.Prime 3328183597499 :=
  certified 3328183597499 2 42 [2, 383, 5021, 865343]
    ⟨p2, p383, p5021, p865343⟩ (by decide +kernel)

theorem p3328336843067 : Nat.Prime 3328336843067 :=
  certified 3328336843067 2 42 [2, 1664168421533]
    ⟨p2, p1664168421533⟩ (by decide +kernel)

theorem p3328679834087 : Nat.Prime 3328679834087 :=
  certified 3328679834087 5 42 [2, 15277, 108944159]
    ⟨p2, p15277, p108944159⟩ (by decide +kernel)

theorem p3332424688861 : Nat.Prime 3332424688861 :=
  certified 3332424688861 2 42 [2, 2, 3, 5, 58199, 954319]
    ⟨p2, p2, p3, p5, p58199, p954319⟩ (by decide +kernel)

theorem p3332497713143 : Nat.Prime 3332497713143 :=
  certified 3332497713143 5 42 [2, 13, 128172988967]
    ⟨p2, p13, p128172988967⟩ (by decide +kernel)

theorem p3332819011199 : Nat.Prime 3332819011199 :=
  certified 3332819011199 13 42 [2, 193, 8634246143]
    ⟨p2, p193, p8634246143⟩ (by decide +kernel)

theorem p3333038086681 : Nat.Prime 3333038086681 :=
  certified 3333038086681 11 42 [2, 2, 2, 3, 5, 27775317389]
    ⟨p2, p2, p2, p3, p5, p27775317389⟩ (by decide +kernel)

theorem p3333133021961 : Nat.Prime 3333133021961 :=
  certified 3333133021961 3 42 [2, 2, 2, 5, 7, 79, 2311, 65203]
    ⟨p2, p2, p2, p5, p7, p79, p2311, p65203⟩ (by decide +kernel)

theorem p3334031320427 : Nat.Prime 3334031320427 :=
  certified 3334031320427 2 42 [2, 19, 87737666327]
    ⟨p2, p19, p87737666327⟩ (by decide +kernel)

theorem p3334162788941 : Nat.Prime 3334162788941 :=
  certified 3334162788941 2 42 [2, 2, 5, 166708139447]
    ⟨p2, p2, p5, p166708139447⟩ (by decide +kernel)

theorem p3334447646197 : Nat.Prime 3334447646197 :=
  certified 3334447646197 5 42 [2, 2, 3, 17, 53, 308402483]
    ⟨p2, p2, p3, p17, p53, p308402483⟩ (by decide +kernel)

theorem p3335148885077 : Nat.Prime 3335148885077 :=
  certified 3335148885077 2 42 [2, 2, 833787221269]
    ⟨p2, p2, p833787221269⟩ (by decide +kernel)

theorem p3335411868709 : Nat.Prime 3335411868709 :=
  certified 3335411868709 6 42 [2, 2, 3, 294347, 944297]
    ⟨p2, p2, p3, p294347, p944297⟩ (by decide +kernel)

theorem p3336332392873 : Nat.Prime 3336332392873 :=
  certified 3336332392873 5 42 [2, 2, 2, 3, 3, 73, 634766437]
    ⟨p2, p2, p2, p3, p3, p73, p634766437⟩ (by decide +kernel)

theorem p3336347005463 : Nat.Prime 3336347005463 :=
  certified 3336347005463 5 42 [2, 35111, 47511421]
    ⟨p2, p35111, p47511421⟩ (by decide +kernel)

theorem p3336916918703 : Nat.Prime 3336916918703 :=
  certified 3336916918703 5 42 [2, 1668458459351]
    ⟨p2, p1668458459351⟩ (by decide +kernel)

theorem p3337026522997 : Nat.Prime 3337026522997 :=
  certified 3337026522997 2 42 [2, 2, 3, 61, 4558779403]
    ⟨p2, p2, p3, p61, p4558779403⟩ (by decide +kernel)

theorem p3337735340801 : Nat.Prime 3337735340801 :=
  certified 3337735340801 15 42 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7, 61, 599, 2039]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p5, p5, p7, p61, p599, p2039⟩ (by decide +kernel)

theorem p3338188438987 : Nat.Prime 3338188438987 :=
  certified 3338188438987 2 42 [2, 3, 3, 23, 8063257099]
    ⟨p2, p3, p3, p23, p8063257099⟩ (by decide +kernel)

theorem p3338853525913 : Nat.Prime 3338853525913 :=
  certified 3338853525913 5 42 [2, 2, 2, 3, 647, 215021479]
    ⟨p2, p2, p2, p3, p647, p215021479⟩ (by decide +kernel)

theorem p3339314009453 : Nat.Prime 3339314009453 :=
  certified 3339314009453 2 42 [2, 2, 79, 10567449397]
    ⟨p2, p2, p79, p10567449397⟩ (by decide +kernel)

theorem p3339876865849 : Nat.Prime 3339876865849 :=
  certified 3339876865849 7 42 [2, 2, 2, 3, 59, 61, 38666723]
    ⟨p2, p2, p2, p3, p59, p61, p38666723⟩ (by decide +kernel)

theorem p3340622541143 : Nat.Prime 3340622541143 :=
  certified 3340622541143 5 42 [2, 1670311270571]
    ⟨p2, p1670311270571⟩ (by decide +kernel)

theorem p3340732206269 : Nat.Prime 3340732206269 :=
  certified 3340732206269 2 42 [2, 2, 47, 17769852161]
    ⟨p2, p2, p47, p17769852161⟩ (by decide +kernel)

theorem p3340754139509 : Nat.Prime 3340754139509 :=
  certified 3340754139509 2 42 [2, 2, 835188534877]
    ⟨p2, p2, p835188534877⟩ (by decide +kernel)

theorem p3341105080981 : Nat.Prime 3341105080981 :=
  certified 3341105080981 2 42 [2, 2, 3, 5, 55685084683]
    ⟨p2, p2, p3, p5, p55685084683⟩ (by decide +kernel)

theorem p3341594967769 : Nat.Prime 3341594967769 :=
  certified 3341594967769 26 42 [2, 2, 2, 3, 3, 3, 53, 291893341]
    ⟨p2, p2, p2, p3, p3, p3, p53, p291893341⟩ (by decide +kernel)

theorem p3342530971069 : Nat.Prime 3342530971069 :=
  certified 3342530971069 6 42 [2, 2, 3, 263, 1059103603]
    ⟨p2, p2, p3, p263, p1059103603⟩ (by decide +kernel)

theorem p3342582162349 : Nat.Prime 3342582162349 :=
  certified 3342582162349 2 42 [2, 2, 3, 11, 13, 79, 3191, 7727]
    ⟨p2, p2, p3, p11, p13, p79, p3191, p7727⟩ (by decide +kernel)

theorem p3342691859713 : Nat.Prime 3342691859713 :=
  certified 3342691859713 7 42 [2, 2, 2, 2, 2, 2, 2, 2, 3, 4352463359]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p4352463359⟩ (by decide +kernel)

theorem p3342977081141 : Nat.Prime 3342977081141 :=
  certified 3342977081141 2 42 [2, 2, 5, 126961, 1316537]
    ⟨p2, p2, p5, p126961, p1316537⟩ (by decide +kernel)

theorem p3343364709149 : Nat.Prime 3343364709149 :=
  certified 3343364709149 2 42 [2, 2, 100379, 8326853]
    ⟨p2, p2, p100379, p8326853⟩ (by decide +kernel)

theorem p3343415906821 : Nat.Prime 3343415906821 :=
  certified 3343415906821 2 42 [2, 2, 3, 5, 11, 11, 3917, 117571]
    ⟨p2, p2, p3, p5, p11, p11, p3917, p117571⟩ (by decide +kernel)

theorem p3343898648669 : Nat.Prime 3343898648669 :=
  certified 3343898648669 2 42 [2, 2, 163, 5128678909]
    ⟨p2, p2, p163, p5128678909⟩ (by decide +kernel)

theorem p3344176606679 : Nat.Prime 3344176606679 :=
  certified 3344176606679 19 42 [2, 1672088303339]
    ⟨p2, p1672088303339⟩ (by decide +kernel)

theorem p3344242440509 : Nat.Prime 3344242440509 :=
  certified 3344242440509 2 42 [2, 2, 836060610127]
    ⟨p2, p2, p836060610127⟩ (by decide +kernel)

theorem p3344483836847 : Nat.Prime 3344483836847 :=
  certified 3344483836847 5 42 [2, 1033, 1618820831]
    ⟨p2, p1033, p1618820831⟩ (by decide +kernel)

theorem p3344681349239 : Nat.Prime 3344681349239 :=
  certified 3344681349239 19 42 [2, 1672340674619]
    ⟨p2, p1672340674619⟩ (by decide +kernel)

theorem p3344995918469 : Nat.Prime 3344995918469 :=
  certified 3344995918469 2 42 [2, 2, 836248979617]
    ⟨p2, p2, p836248979617⟩ (by decide +kernel)

theorem p3345237341981 : Nat.Prime 3345237341981 :=
  certified 3345237341981 2 42 [2, 2, 5, 877, 190720487]
    ⟨p2, p2, p5, p877, p190720487⟩ (by decide +kernel)

theorem p3345339766709 : Nat.Prime 3345339766709 :=
  certified 3345339766709 2 42 [2, 2, 59, 101, 140348203]
    ⟨p2, p2, p59, p101, p140348203⟩ (by decide +kernel)

theorem p3346071417527 : Nat.Prime 3346071417527 :=
  certified 3346071417527 5 42 [2, 602411, 2777233]
    ⟨p2, p602411, p2777233⟩ (by decide +kernel)

theorem p3346151903813 : Nat.Prime 3346151903813 :=
  certified 3346151903813 2 42 [2, 2, 836537975953]
    ⟨p2, p2, p836537975953⟩ (by decide +kernel)

theorem p3346971457651 : Nat.Prime 3346971457651 :=
  certified 3346971457651 2 42 [2, 3, 5, 5, 139, 277, 579517]
    ⟨p2, p3, p5, p5, p139, p277, p579517⟩ (by decide +kernel)

theorem p3346993411429 : Nat.Prime 3346993411429 :=
  certified 3346993411429 6 42 [2, 2, 3, 101, 2761545719]
    ⟨p2, p2, p3, p101, p2761545719⟩ (by decide +kernel)

theorem p3347190998087 : Nat.Prime 3347190998087 :=
  certified 3347190998087 5 42 [2, 13, 13, 9902931947]
    ⟨p2, p13, p13, p9902931947⟩ (by decide +kernel)

theorem p3347205634307 : Nat.Prime 3347205634307 :=
  certified 3347205634307 2 42 [2, 3671, 455898343]
    ⟨p2, p3671, p455898343⟩ (by decide +kernel)

theorem p3347469092837 : Nat.Prime 3347469092837 :=
  certified 3347469092837 2 42 [2, 2, 11, 1741, 43698359]
    ⟨p2, p2, p11, p1741, p43698359⟩ (by decide +kernel)

theorem p3347608144597 : Nat.Prime 3347608144597 :=
  certified 3347608144597 2 42 [2, 2, 3, 1901, 146747683]
    ⟨p2, p2, p3, p1901, p146747683⟩ (by decide +kernel)

theorem p3347805749357 : Nat.Prime 3347805749357 :=
  certified 3347805749357 2 42 [2, 2, 29, 141619, 203789]
    ⟨p2, p2, p29, p141619, p203789⟩ (by decide +kernel)

theorem p3348017998069 : Nat.Prime 3348017998069 :=
  certified 3348017998069 6 42 [2, 2, 3, 23, 43, 11807, 23893]
    ⟨p2, p2, p3, p23, p43, p11807, p23893⟩ (by decide +kernel)

theorem p3348061912439 : Nat.Prime 3348061912439 :=
  certified 3348061912439 19 42 [2, 2689, 622547771]
    ⟨p2, p2689, p622547771⟩ (by decide +kernel)

theorem p3348325404647 : Nat.Prime 3348325404647 :=
  certified 3348325404647 5 42 [2, 109, 45013, 341219]
    ⟨p2, p109, p45013, p341219⟩ (by decide +kernel)

theorem p3349072022189 : Nat.Prime 3349072022189 :=
  certified 3349072022189 2 42 [2, 2, 41, 127, 5209, 30869]
    ⟨p2, p2, p41, p127, p5209, p30869⟩ (by decide +kernel)

theorem p3349181825909 : Nat.Prime 3349181825909 :=
  certified 3349181825909 2 42 [2, 2, 837295456477]
    ⟨p2, p2, p837295456477⟩ (by decide +kernel)

theorem p3349335554107 : Nat.Prime 3349335554107 :=
  certified 3349335554107 2 42 [2, 3, 47, 89, 173, 771389]
    ⟨p2, p3, p47, p89, p173, p771389⟩ (by decide +kernel)

theorem p3349496606557 : Nat.Prime 3349496606557 :=
  certified 3349496606557 5 42 [2, 2, 3, 127, 2197832419]
    ⟨p2, p2, p3, p127, p2197832419⟩ (by decide +kernel)

theorem p3349716229721 : Nat.Prime 3349716229721 :=
  certified 3349716229721 3 42 [2, 2, 2, 5, 7, 17, 769, 915113]
    ⟨p2, p2, p2, p5, p7, p17, p769, p915113⟩ (by decide +kernel)

theorem p3350155497461 : Nat.Prime 3350155497461 :=
  certified 3350155497461 2 42 [2, 2, 5, 167507774873]
    ⟨p2, p2, p5, p167507774873⟩ (by decide +kernel)

theorem p3350177461777 : Nat.Prime 3350177461777 :=
  certified 3350177461777 7 42 [2, 2, 2, 2, 3, 257, 1187, 228793]
    ⟨p2, p2, p2, p2, p3, p257, p1187, p228793⟩ (by decide +kernel)

theorem p3350287283587 : Nat.Prime 3350287283587 :=
  certified 3350287283587 3 42 [2, 3, 953, 585919427]
    ⟨p2, p3, p953, p585919427⟩ (by decide +kernel)

theorem p3350367820757 : Nat.Prime 3350367820757 :=
  certified 3350367820757 3 42 [2, 2, 11, 131, 2011, 289039]
    ⟨p2, p2, p11, p131, p2011, p289039⟩ (by decide +kernel)

theorem p3350616759773 : Nat.Prime 3350616759773 :=
  certified 3350616759773 2 42 [2, 2, 17, 503, 97959793]
    ⟨p2, p2, p17, p503, p97959793⟩ (by decide +kernel)

theorem p3351202534037 : Nat.Prime 3351202534037 :=
  certified 3351202534037 2 42 [2, 2, 7, 43, 2783390809]
    ⟨p2, p2, p7, p43, p2783390809⟩ (by decide +kernel)

theorem p3351641900813 : Nat.Prime 3351641900813 :=
  certified 3351641900813 2 42 [2, 2, 43, 419, 46506659]
    ⟨p2, p2, p43, p419, p46506659⟩ (by decide +kernel)

theorem p3351890887427 : Nat.Prime 3351890887427 :=
  certified 3351890887427 2 42 [2, 29, 57791222197]
    ⟨p2, p29, p57791222197⟩ (by decide +kernel)

theorem p3351949473869 : Nat.Prime 3351949473869 :=
  certified 3351949473869 2 42 [2, 2, 188159, 4453613]
    ⟨p2, p2, p188159, p4453613⟩ (by decide +kernel)

theorem p3351971443477 : Nat.Prime 3351971443477 :=
  certified 3351971443477 2 42 [2, 2, 3, 279330953623]
    ⟨p2, p2, p3, p279330953623⟩ (by decide +kernel)

theorem p3352235089843 : Nat.Prime 3352235089843 :=
  certified 3352235089843 5 42 [2, 3, 3, 186235282769]
    ⟨p2, p3, p3, p186235282769⟩ (by decide +kernel)

theorem p3352279031851 : Nat.Prime 3352279031851 :=
  certified 3352279031851 19 42 [2, 3, 5, 5, 7, 211, 15131027]
    ⟨p2, p3, p5, p5, p7, p211, p15131027⟩ (by decide +kernel)

theorem p3352440155063 : Nat.Prime 3352440155063 :=
  certified 3352440155063 5 42 [2, 1676220077531]
    ⟨p2, p1676220077531⟩ (by decide +kernel)

theorem p3352571986007 : Nat.Prime 3352571986007 :=
  certified 3352571986007 5 42 [2, 421, 3981676943]
    ⟨p2, p421, p3981676943⟩ (by decide +kernel)

theorem p3353121309331 : Nat.Prime 3353121309331 :=
  certified 3353121309331 2 42 [2, 3, 3, 5, 13, 33223, 86263]
    ⟨p2, p3, p3, p5, p13, p33223, p86263⟩ (by decide +kernel)

theorem p3353245828957 : Nat.Prime 3353245828957 :=
  certified 3353245828957 5 42 [2, 2, 3, 3, 93145717471]
    ⟨p2, p2, p3, p3, p93145717471⟩ (by decide +kernel)

theorem p3353333726081 : Nat.Prime 3353333726081 :=
  certified 3353333726081 3 42 [2, 2, 2, 2, 2, 2, 2, 5, 13, 31, 71, 183119]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p13, p31, p71, p183119⟩ (by decide +kernel)

theorem p3353538824617 : Nat.Prime 3353538824617 :=
  certified 3353538824617 5 42 [2, 2, 2, 3, 139730784359]
    ⟨p2, p2, p2, p3, p139730784359⟩ (by decide +kernel)

theorem p3353560800509 : Nat.Prime 3353560800509 :=
  certified 3353560800509 2 42 [2, 2, 838390200127]
    ⟨p2, p2, p838390200127⟩ (by decide +kernel)

theorem p3353619401459 : Nat.Prime 3353619401459 :=
  certified 3353619401459 2 42 [2, 6301, 266118029]
    ⟨p2, p6301, p266118029⟩ (by decide +kernel)

theorem p3353912414107 : Nat.Prime 3353912414107 :=
  certified 3353912414107 2 42 [2, 3, 47, 11893306433]
    ⟨p2, p3, p47, p11893306433⟩ (by decide +kernel)

theorem p3354454521263 : Nat.Prime 3354454521263 :=
  certified 3354454521263 5 42 [2, 13, 83, 1554427489]
    ⟨p2, p13, p83, p1554427489⟩ (by decide +kernel)

theorem p3355135880021 : Nat.Prime 3355135880021 :=
  certified 3355135880021 2 42 [2, 2, 5, 167756794001]
    ⟨p2, p2, p5, p167756794001⟩ (by decide +kernel)

theorem p3355275091061 : Nat.Prime 3355275091061 :=
  certified 3355275091061 2 42 [2, 2, 5, 59, 503, 5652989]
    ⟨p2, p2, p5, p59, p503, p5652989⟩ (by decide +kernel)

theorem p3355428959087 : Nat.Prime 3355428959087 :=
  certified 3355428959087 5 42 [2, 1677714479543]
    ⟨p2, p1677714479543⟩ (by decide +kernel)

theorem p3355487576381 : Nat.Prime 3355487576381 :=
  certified 3355487576381 2 42 [2, 2, 5, 17, 131, 75336497]
    ⟨p2, p2, p5, p17, p131, p75336497⟩ (by decide +kernel)

theorem p3356103088993 : Nat.Prime 3356103088993 :=
  certified 3356103088993 10 42 [2, 2, 2, 2, 2, 3, 463, 75506279]
    ⟨p2, p2, p2, p2, p2, p3, p463, p75506279⟩ (by decide +kernel)

theorem p3356484149021 : Nat.Prime 3356484149021 :=
  certified 3356484149021 2 42 [2, 2, 5, 17, 90023, 109661]
    ⟨p2, p2, p5, p17, p90023, p109661⟩ (by decide +kernel)

theorem p3356674687109 : Nat.Prime 3356674687109 :=
  certified 3356674687109 3 42 [2, 2, 47, 11483, 1554877]
    ⟨p2, p2, p47, p11483, p1554877⟩ (by decide +kernel)

theorem p3356894545427 : Nat.Prime 3356894545427 :=
  certified 3356894545427 2 42 [2, 1678447272713]
    ⟨p2, p1678447272713⟩ (by decide +kernel)

theorem p3357444222877 : Nat.Prime 3357444222877 :=
  certified 3357444222877 2 42 [2, 2, 3, 181, 1545784633]
    ⟨p2, p2, p3, p181, p1545784633⟩ (by decide +kernel)

theorem p3357620129141 : Nat.Prime 3357620129141 :=
  certified 3357620129141 2 42 [2, 2, 5, 17, 9875353321]
    ⟨p2, p2, p5, p17, p9875353321⟩ (by decide +kernel)

theorem p3358045254829 : Nat.Prime 3358045254829 :=
  certified 3358045254829 6 42 [2, 2, 3, 11, 353, 72067243]
    ⟨p2, p2, p3, p11, p353, p72067243⟩ (by decide +kernel)

theorem p3358631679629 : Nat.Prime 3358631679629 :=
  certified 3358631679629 2 42 [2, 2, 839657919907]
    ⟨p2, p2, p839657919907⟩ (by decide +kernel)

theorem p3359225486753 : Nat.Prime 3359225486753 :=
  certified 3359225486753 3 42 [2, 2, 2, 2, 2, 19, 6029, 916411]
    ⟨p2, p2, p2, p2, p2, p19, p6029, p916411⟩ (by decide +kernel)

theorem p3359276805811 : Nat.Prime 3359276805811 :=
  certified 3359276805811 3 42 [2, 3, 5, 111975893527]
    ⟨p2, p3, p5, p111975893527⟩ (by decide +kernel)

theorem p3359958654317 : Nat.Prime 3359958654317 :=
  certified 3359958654317 2 42 [2, 2, 11, 281, 271753369]
    ⟨p2, p2, p11, p281, p271753369⟩ (by decide +kernel)

theorem p3360391260673 : Nat.Prime 3360391260673 :=
  certified 3360391260673 5 42 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2187754727]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p2187754727⟩ (by decide +kernel)

theorem p3361564570829 : Nat.Prime 3361564570829 :=
  certified 3361564570829 2 42 [2, 2, 59, 20731, 687083]
    ⟨p2, p2, p59, p20731, p687083⟩ (by decide +kernel)

theorem p3361755253027 : Nat.Prime 3361755253027 :=
  certified 3361755253027 2 42 [2, 3, 2027, 276414673]
    ⟨p2, p3, p2027, p276414673⟩ (by decide +kernel)

theorem p3361806591349 : Nat.Prime 3361806591349 :=
  certified 3361806591349 6 42 [2, 2, 3, 37, 43, 176084569]
    ⟨p2, p2, p3, p37, p43, p176084569⟩ (by decide +kernel)

theorem p3362378674871 : Nat.Prime 3362378674871 :=
  certified 3362378674871 26 42 [2, 5, 336237867487]
    ⟨p2, p5, p336237867487⟩ (by decide +kernel)

theorem p3362635394947 : Nat.Prime 3362635394947 :=
  certified 3362635394947 5 42 [2, 3, 3, 103, 1813719199]
    ⟨p2, p3, p3, p103, p1813719199⟩ (by decide +kernel)

theorem p3362679405109 : Nat.Prime 3362679405109 :=
  certified 3362679405109 11 42 [2, 2, 3, 3, 23, 4061207011]
    ⟨p2, p2, p3, p3, p23, p4061207011⟩ (by decide +kernel)

theorem p3362833439783 : Nat.Prime 3362833439783 :=
  certified 3362833439783 5 42 [2, 10883, 154499377]
    ⟨p2, p10883, p154499377⟩ (by decide +kernel)

theorem p3363009490147 : Nat.Prime 3363009490147 :=
  certified 3363009490147 2 42 [2, 3, 560501581691]
    ⟨p2, p3, p560501581691⟩ (by decide +kernel)

theorem p3363053502317 : Nat.Prime 3363053502317 :=
  certified 3363053502317 2 42 [2, 2, 23, 36554929373]
    ⟨p2, p2, p23, p36554929373⟩ (by decide +kernel)

theorem p3363963160081 : Nat.Prime 3363963160081 :=
  certified 3363963160081 7 42 [2, 2, 2, 2, 3, 5, 14016513167]
    ⟨p2, p2, p2, p2, p3, p5, p14016513167⟩ (by decide +kernel)

theorem p3364315318829 : Nat.Prime 3364315318829 :=
  certified 3364315318829 2 42 [2, 2, 264559, 3179173]
    ⟨p2, p2, p264559, p3179173⟩ (by decide +kernel)

theorem p3364667495801 : Nat.Prime 3364667495801 :=
  certified 3364667495801 3 42 [2, 2, 2, 5, 5, 13, 17, 83, 917153]
    ⟨p2, p2, p2, p5, p5, p13, p17, p83, p917153⟩ (by decide +kernel)

theorem p3364689507461 : Nat.Prime 3364689507461 :=
  certified 3364689507461 2 42 [2, 2, 5, 67, 2510962319]
    ⟨p2, p2, p5, p67, p2510962319⟩ (by decide +kernel)

theorem p3364733531039 : Nat.Prime 3364733531039 :=
  certified 3364733531039 11 42 [2, 11, 59, 2592244631]
    ⟨p2, p11, p59, p2592244631⟩ (by decide +kernel)

theorem p3365437947143 : Nat.Prime 3365437947143 :=
  certified 3365437947143 5 42 [2, 59, 28520660569]
    ⟨p2, p59, p28520660569⟩ (by decide +kernel)

theorem p3365914936463 : Nat.Prime 3365914936463 :=
  certified 3365914936463 5 42 [2, 13, 129458266787]
    ⟨p2, p13, p129458266787⟩ (by decide +kernel)

theorem p3366223164509 : Nat.Prime 3366223164509 :=
  certified 3366223164509 2 42 [2, 2, 17, 49503281831]
    ⟨p2, p2, p17, p49503281831⟩ (by decide +kernel)

theorem p3366333249029 : Nat.Prime 3366333249029 :=
  certified 3366333249029 2 42 [2, 2, 17, 83, 596444587]
    ⟨p2, p2, p17, p83, p596444587⟩ (by decide +kernel)

theorem p3367103890849 : Nat.Prime 3367103890849 :=
  certified 3367103890849 7 42 [2, 2, 2, 2, 2, 3, 59, 594474557]
    ⟨p2, p2, p2, p2, p2, p3, p59, p594474557⟩ (by decide +kernel)

theorem p3367155270191 : Nat.Prime 3367155270191 :=
  certified 3367155270191 11 42 [2, 5, 17, 79, 250718933]
    ⟨p2, p5, p17, p79, p250718933⟩ (by decide +kernel)

theorem p3367654403669 : Nat.Prime 3367654403669 :=
  certified 3367654403669 2 42 [2, 2, 841913600917]
    ⟨p2, p2, p841913600917⟩ (by decide +kernel)

theorem p3368168256023 : Nat.Prime 3368168256023 :=
  certified 3368168256023 5 42 [2, 83, 20290170217]
    ⟨p2, p83, p20290170217⟩ (by decide +kernel)

theorem p3368403173029 : Nat.Prime 3368403173029 :=
  certified 3368403173029 6 42 [2, 2, 3, 61, 1993, 2308903]
    ⟨p2, p2, p3, p61, p1993, p2308903⟩ (by decide +kernel)

theorem p3368557341599 : Nat.Prime 3368557341599 :=
  certified 3368557341599 7 42 [2, 107, 15740922157]
    ⟨p2, p107, p15740922157⟩ (by decide +kernel)

theorem p3368689489189 : Nat.Prime 3368689489189 :=
  certified 3368689489189 6 42 [2, 2, 3, 3, 103, 908492311]
    ⟨p2, p2, p3, p3, p103, p908492311⟩ (by decide +kernel)

theorem p3369989076821 : Nat.Prime 3369989076821 :=
  certified 3369989076821 2 42 [2, 2, 5, 37, 79, 109, 528863]
    ⟨p2, p2, p5, p37, p79, p109, p528863⟩ (by decide +kernel)

theorem p3372001360997 : Nat.Prime 3372001360997 :=
  certified 3372001360997 2 42 [2, 2, 61, 37423, 369283]
    ⟨p2, p2, p61, p37423, p369283⟩ (by decide +kernel)

theorem p3372287831597 : Nat.Prime 3372287831597 :=
  certified 3372287831597 2 42 [2, 2, 431, 1956083429]
    ⟨p2, p2, p431, p1956083429⟩ (by decide +kernel)

theorem p3372464126321 : Nat.Prime 3372464126321 :=
  certified 3372464126321 3 42 [2, 2, 2, 2, 5, 227, 809, 229553]
    ⟨p2, p2, p2, p2, p5, p227, p809, p229553⟩ (by decide +kernel)

theorem p3372794691263 : Nat.Prime 3372794691263 :=
  certified 3372794691263 5 42 [2, 733, 2300678507]
    ⟨p2, p733, p2300678507⟩ (by decide +kernel)

theorem p3372963652943 : Nat.Prime 3372963652943 :=
  certified 3372963652943 11 42 [2, 13, 129729371267]
    ⟨p2, p13, p129729371267⟩ (by decide +kernel)

theorem p3373184043949 : Nat.Prime 3373184043949 :=
  certified 3373184043949 7 42 [2, 2, 3, 281098670329]
    ⟨p2, p2, p3, p281098670329⟩ (by decide +kernel)

theorem p3373426482719 : Nat.Prime 3373426482719 :=
  certified 3373426482719 13 42 [2, 911233, 1851023]
    ⟨p2, p911233, p1851023⟩ (by decide +kernel)

theorem p3373433814797 : Nat.Prime 3373433814797 :=
  certified 3373433814797 2 42 [2, 2, 843358453699]
    ⟨p2, p2, p843358453699⟩ (by decide +kernel)

theorem p3373698318143 : Nat.Prime 3373698318143 :=
  certified 3373698318143 5 42 [2, 73, 503, 45939409]
    ⟨p2, p73, p503, p45939409⟩ (by decide +kernel)

theorem p3374308150987 : Nat.Prime 3374308150987 :=
  certified 3374308150987 2 42 [2, 3, 562384691831]
    ⟨p2, p3, p562384691831⟩ (by decide +kernel)

theorem p3374359585229 : Nat.Prime 3374359585229 :=
  certified 3374359585229 2 42 [2, 2, 843589896307]
    ⟨p2, p2, p843589896307⟩ (by decide +kernel)

theorem p3374418367603 : Nat.Prime 3374418367603 :=
  certified 3374418367603 3 42 [2, 3, 3, 71, 2640389959]
    ⟨p2, p3, p3, p71, p2640389959⟩ (by decide +kernel)

theorem p3375123796799 : Nat.Prime 3375123796799 :=
  certified 3375123796799 17 42 [2, 13, 129812453723]
    ⟨p2, p13, p129812453723⟩ (by decide +kernel)

theorem p3375564727439 : Nat.Prime 3375564727439 :=
  certified 3375564727439 7 42 [2, 59, 28606480741]
    ⟨p2, p59, p28606480741⟩ (by decide +kernel)

theorem p3375851347613 : Nat.Prime 3375851347613 :=
  certified 3375851347613 2 42 [2, 2, 17, 49644872759]
    ⟨p2, p2, p17, p49644872759⟩ (by decide +kernel)

theorem p3375895444309 : Nat.Prime 3375895444309 :=
  certified 3375895444309 7 42 [2, 2, 3, 3, 3, 23, 3623, 375119]
    ⟨p2, p2, p3, p3, p3, p23, p3623, p375119⟩ (by decide +kernel)

theorem p3375961589621 : Nat.Prime 3375961589621 :=
  certified 3375961589621 2 42 [2, 2, 5, 17, 167, 59456879]
    ⟨p2, p2, p5, p17, p167, p59456879⟩ (by decide +kernel)

theorem p3376850939597 : Nat.Prime 3376850939597 :=
  certified 3376850939597 2 42 [2, 2, 844212734899]
    ⟨p2, p2, p844212734899⟩ (by decide +kernel)

theorem p3376983249427 : Nat.Prime 3376983249427 :=
  certified 3376983249427 5 42 [2, 3, 562830541571]
    ⟨p2, p3, p562830541571⟩ (by decide +kernel)

theorem p3377240526503 : Nat.Prime 3377240526503 :=
  certified 3377240526503 5 42 [2, 1688620263251]
    ⟨p2, p1688620263251⟩ (by decide +kernel)

theorem p3377284632119 : Nat.Prime 3377284632119 :=
  certified 3377284632119 13 42 [2, 23, 61, 421, 2858893]
    ⟨p2, p23, p61, p421, p2858893⟩ (by decide +kernel)

theorem p3377372843981 : Nat.Prime 3377372843981 :=
  certified 3377372843981 2 42 [2, 2, 5, 3191, 52920289]
    ⟨p2, p2, p5, p3191, p52920289⟩ (by decide +kernel)

theorem p3378174156307 : Nat.Prime 3378174156307 :=
  certified 3378174156307 2 42 [2, 3, 3, 187676342017]
    ⟨p2, p3, p3, p187676342017⟩ (by decide +kernel)

theorem p3379115268091 : Nat.Prime 3379115268091 :=
  certified 3379115268091 3 42 [2, 3, 3, 5, 71, 528813031]
    ⟨p2, p3, p3, p5, p71, p528813031⟩ (by decide +kernel)

theorem p3379335860189 : Nat.Prime 3379335860189 :=
  certified 3379335860189 2 42 [2, 2, 17, 131, 379359661]
    ⟨p2, p2, p17, p131, p379359661⟩ (by decide +kernel)

theorem p3379497632261 : Nat.Prime 3379497632261 :=
  certified 3379497632261 2 42 [2, 2, 5, 168974881613]
    ⟨p2, p2, p5, p168974881613⟩ (by decide +kernel)

theorem p3380527181587 : Nat.Prime 3380527181587 :=
  certified 3380527181587 3 42 [2, 3, 563421196931]
    ⟨p2, p3, p563421196931⟩ (by decide +kernel)

theorem p3381042015119 : Nat.Prime 3381042015119 :=
  certified 3381042015119 13 42 [2, 577, 25309, 115763]
    ⟨p2, p577, p25309, p115763⟩ (by decide +kernel)

theorem p3381211183241 : Nat.Prime 3381211183241 :=
  certified 3381211183241 3 42 [2, 2, 2, 5, 11, 23, 23, 79, 183881]
    ⟨p2, p2, p2, p5, p11, p23, p23, p79, p183881⟩ (by decide +kernel)

theorem p3381233248961 : Nat.Prime 3381233248961 :=
  certified 3381233248961 3 42 [2, 2, 2, 2, 2, 2, 5, 7, 8209, 183881]
    ⟨p2, p2, p2, p2, p2, p2, p5, p7, p8209, p183881⟩ (by decide +kernel)

theorem p3381917321821 : Nat.Prime 3381917321821 :=
  certified 3381917321821 6 42 [2, 2, 3, 5, 37, 9967, 152843]
    ⟨p2, p2, p3, p5, p37, p9967, p152843⟩ (by decide +kernel)

theorem p3382667674681 : Nat.Prime 3382667674681 :=
  certified 3382667674681 17 42 [2, 2, 2, 3, 5, 7, 29, 151, 919613]
    ⟨p2, p2, p2, p3, p5, p7, p29, p151, p919613⟩ (by decide +kernel)

theorem p3382961953993 : Nat.Prime 3382961953993 :=
  certified 3382961953993 5 42 [2, 2, 2, 3, 56681, 2486843]
    ⟨p2, p2, p2, p3, p56681, p2486843⟩ (by decide +kernel)

theorem p3382998739847 : Nat.Prime 3382998739847 :=
  certified 3382998739847 5 42 [2, 11, 83, 1852682771]
    ⟨p2, p11, p83, p1852682771⟩ (by decide +kernel)

theorem p3383131170233 : Nat.Prime 3383131170233 :=
  certified 3383131170233 3 42 [2, 2, 2, 11, 17, 71, 2459, 12953]
    ⟨p2, p2, p2, p11, p17, p71, p2459, p12953⟩ (by decide +kernel)

theorem p3383241530869 : Nat.Prime 3383241530869 :=
  certified 3383241530869 2 42 [2, 2, 3, 3, 3, 131, 239132141]
    ⟨p2, p2, p3, p3, p3, p131, p239132141⟩ (by decide +kernel)

theorem p3383682991363 : Nat.Prime 3383682991363 :=
  certified 3383682991363 3 42 [2, 3, 3, 2309, 81412901]
    ⟨p2, p3, p3, p2309, p81412901⟩ (by decide +kernel)

theorem p3384131839181 : Nat.Prime 3384131839181 :=
  certified 3384131839181 2 42 [2, 2, 5, 2671, 63349529]
    ⟨p2, p2, p5, p2671, p63349529⟩ (by decide +kernel)

theorem p3384374670827 : Nat.Prime 3384374670827 :=
  certified 3384374670827 2 42 [2, 37, 45734792849]
    ⟨p2, p37, p45734792849⟩ (by decide +kernel)

theorem p3384595434509 : Nat.Prime 3384595434509 :=
  certified 3384595434509 2 42 [2, 2, 37, 8101, 2822971]
    ⟨p2, p2, p37, p8101, p2822971⟩ (by decide +kernel)

theorem p3385059061169 : Nat.Prime 3385059061169 :=
  certified 3385059061169 3 42 [2, 2, 2, 2, 229979, 919937]
    ⟨p2, p2, p2, p2, p229979, p919937⟩ (by decide +kernel)

theorem p3385073780437 : Nat.Prime 3385073780437 :=
  certified 3385073780437 5 42 [2, 2, 3, 29, 53, 2357, 77867]
    ⟨p2, p2, p3, p29, p53, p2357, p77867⟩ (by decide +kernel)

theorem p3385279847557 : Nat.Prime 3385279847557 :=
  certified 3385279847557 2 42 [2, 2, 3, 3, 94035551321]
    ⟨p2, p2, p3, p3, p94035551321⟩ (by decide +kernel)

theorem p3385537440287 : Nat.Prime 3385537440287 :=
  certified 3385537440287 5 42 [2, 97, 1523, 11458453]
    ⟨p2, p97, p1523, p11458453⟩ (by decide +kernel)

theorem p3385809762239 : Nat.Prime 3385809762239 :=
  certified 3385809762239 7 42 [2, 19, 89100256901]
    ⟨p2, p19, p89100256901⟩ (by decide +kernel)

theorem p3386693048131 : Nat.Prime 3386693048131 :=
  certified 3386693048131 2 42 [2, 3, 3, 5, 7, 5375703251]
    ⟨p2, p3, p3, p5, p7, p5375703251⟩ (by decide +kernel)

theorem p3386751937873 : Nat.Prime 3386751937873 :=
  certified 3386751937873 5 42 [2, 2, 2, 2, 3, 31, 2276042969]
    ⟨p2, p2, p2, p2, p3, p31, p2276042969⟩ (by decide +kernel)

theorem p3386803466749 : Nat.Prime 3386803466749 :=
  certified 3386803466749 19 42 [2, 2, 3, 13, 919, 23623807]
    ⟨p2, p2, p3, p13, p919, p23623807⟩ (by decide +kernel)

theorem p3386840273549 : Nat.Prime 3386840273549 :=
  certified 3386840273549 2 42 [2, 2, 17, 49806474611]
    ⟨p2, p2, p17, p49806474611⟩ (by decide +kernel)

theorem p3387178904033 : Nat.Prime 3387178904033 :=
  certified 3387178904033 3 42 [2, 2, 2, 2, 2, 7, 11, 47, 2797, 10457]
    ⟨p2, p2, p2, p2, p2, p7, p11, p47, p2797, p10457⟩ (by decide +kernel)

theorem p3387267244223 : Nat.Prime 3387267244223 :=
  certified 3387267244223 5 42 [2, 17, 99625507183]
    ⟨p2, p17, p99625507183⟩ (by decide +kernel)

theorem p3388077092909 : Nat.Prime 3388077092909 :=
  certified 3388077092909 2 42 [2, 2, 17, 49824663131]
    ⟨p2, p2, p17, p49824663131⟩ (by decide +kernel)

theorem p3388437874387 : Nat.Prime 3388437874387 :=
  certified 3388437874387 2 42 [2, 3, 3, 19, 9907713083]
    ⟨p2, p3, p3, p19, p9907713083⟩ (by decide +kernel)

theorem p3389601340897 : Nat.Prime 3389601340897 :=
  certified 3389601340897 5 42 [2, 2, 2, 2, 2, 3, 35308347301]
    ⟨p2, p2, p2, p2, p2, p3, p35308347301⟩ (by decide +kernel)

theorem p3389674985227 : Nat.Prime 3389674985227 :=
  certified 3389674985227 2 42 [2, 3, 3, 79, 401, 5944483]
    ⟨p2, p3, p3, p79, p401, p5944483⟩ (by decide +kernel)

theorem p3389689714267 : Nat.Prime 3389689714267 :=
  certified 3389689714267 2 42 [2, 3, 3, 1033, 182300189]
    ⟨p2, p3, p3, p1033, p182300189⟩ (by decide +kernel)

theorem p3389800181827 : Nat.Prime 3389800181827 :=
  certified 3389800181827 3 42 [2, 3, 564966696971]
    ⟨p2, p3, p564966696971⟩ (by decide +kernel)

theorem p3390021122357 : Nat.Prime 3390021122357 :=
  certified 3390021122357 2 42 [2, 2, 11, 31, 661, 3759989]
    ⟨p2, p2, p11, p31, p661, p3759989⟩ (by decide +kernel)

theorem p3390197879813 : Nat.Prime 3390197879813 :=
  certified 3390197879813 2 42 [2, 2, 2011, 421456723]
    ⟨p2, p2, p2011, p421456723⟩ (by decide +kernel)

theorem p3390264165227 : Nat.Prime 3390264165227 :=
  certified 3390264165227 2 42 [2, 6073, 279125981]
    ⟨p2, p6073, p279125981⟩ (by decide +kernel)

theorem p3390757642799 : Nat.Prime 3390757642799 :=
  certified 3390757642799 7 42 [2, 37, 47, 59, 16523999]
    ⟨p2, p37, p47, p59, p16523999⟩ (by decide +kernel)

theorem p3390912322247 : Nat.Prime 3390912322247 :=
  certified 3390912322247 5 42 [2, 1695456161123]
    ⟨p2, p1695456161123⟩ (by decide +kernel)

theorem p3391413213229 : Nat.Prime 3391413213229 :=
  certified 3391413213229 10 42 [2, 2, 3, 103, 179, 233, 65789]
    ⟨p2, p2, p3, p103, p179, p233, p65789⟩ (by decide +kernel)

theorem p3391788905591 : Nat.Prime 3391788905591 :=
  certified 3391788905591 7 42 [2, 5, 339178890559]
    ⟨p2, p5, p339178890559⟩ (by decide +kernel)

theorem p3391855206599 : Nat.Prime 3391855206599 :=
  certified 3391855206599 13 42 [2, 431, 3934866829]
    ⟨p2, p431, p3934866829⟩ (by decide +kernel)

theorem p3391906774367 : Nat.Prime 3391906774367 :=
  certified 3391906774367 5 42 [2, 11, 109, 1414473217]
    ⟨p2, p11, p109, p1414473217⟩ (by decide +kernel)

theorem p3392636131699 : Nat.Prime 3392636131699 :=
  certified 3392636131699 10 42 [2, 3, 11, 11, 1277, 3659399]
    ⟨p2, p3, p11, p11, p1277, p3659399⟩ (by decide +kernel)

theorem p3393255042239 : Nat.Prime 3393255042239 :=
  certified 3393255042239 31 42 [2, 239, 7098859921]
    ⟨p2, p239, p7098859921⟩ (by decide +kernel)

theorem p3393601361741 : Nat.Prime 3393601361741 :=
  certified 3393601361741 3 42 [2, 2, 5, 4831, 35123177]
    ⟨p2, p2, p5, p4831, p35123177⟩ (by decide +kernel)

theorem p3394043497847 : Nat.Prime 3394043497847 :=
  certified 3394043497847 5 42 [2, 23, 11003, 6705767]
    ⟨p2, p23, p11003, p6705767⟩ (by decide +kernel)

theorem p3394485662507 : Nat.Prime 3394485662507 :=
  certified 3394485662507 2 42 [2, 1697242831253]
    ⟨p2, p1697242831253⟩ (by decide +kernel)

theorem p3394692015959 : Nat.Prime 3394692015959 :=
  certified 3394692015959 17 42 [2, 1697346007979]
    ⟨p2, p1697346007979⟩ (by decide +kernel)

theorem p3394949966501 : Nat.Prime 3394949966501 :=
  certified 3394949966501 2 42 [2, 2, 5, 5, 5, 37, 127, 1444967]
    ⟨p2, p2, p5, p5, p5, p37, p127, p1444967⟩ (by decide +kernel)

theorem p3395126852549 : Nat.Prime 3395126852549 :=
  certified 3395126852549 2 42 [2, 2, 37, 22940046301]
    ⟨p2, p2, p37, p22940046301⟩ (by decide +kernel)

theorem p3395215297151 : Nat.Prime 3395215297151 :=
  certified 3395215297151 13 42 [2, 5, 5, 67904305943]
    ⟨p2, p5, p5, p67904305943⟩ (by decide +kernel)

theorem p3395244779149 : Nat.Prime 3395244779149 :=
  certified 3395244779149 2 42 [2, 2, 3, 22259, 12711131]
    ⟨p2, p2, p3, p22259, p12711131⟩ (by decide +kernel)

theorem p3395642796527 : Nat.Prime 3395642796527 :=
  certified 3395642796527 5 42 [2, 1019, 20123, 82799]
    ⟨p2, p1019, p20123, p82799⟩ (by decide +kernel)

theorem p3396239858399 : Nat.Prime 3396239858399 :=
  certified 3396239858399 11 42 [2, 1698119929199]
    ⟨p2, p1698119929199⟩ (by decide +kernel)

theorem p3396564222503 : Nat.Prime 3396564222503 :=
  certified 3396564222503 5 42 [2, 11, 10501, 14702341]
    ⟨p2, p11, p10501, p14702341⟩ (by decide +kernel)

theorem p3396608454059 : Nat.Prime 3396608454059 :=
  certified 3396608454059 2 42 [2, 1698304227029]
    ⟨p2, p1698304227029⟩ (by decide +kernel)

theorem p3396748522709 : Nat.Prime 3396748522709 :=
  certified 3396748522709 2 42 [2, 2, 47, 18067811291]
    ⟨p2, p2, p47, p18067811291⟩ (by decide +kernel)

theorem p3396969689549 : Nat.Prime 3396969689549 :=
  certified 3396969689549 2 42 [2, 2, 17, 172027, 290393]
    ⟨p2, p2, p17, p172027, p290393⟩ (by decide +kernel)

theorem p3397058158301 : Nat.Prime 3397058158301 :=
  certified 3397058158301 2 42 [2, 2, 5, 5, 33970581583]
    ⟨p2, p2, p5, p5, p33970581583⟩ (by decide +kernel)

theorem p3397345689719 : Nat.Prime 3397345689719 :=
  certified 3397345689719 7 42 [2, 1698672844859]
    ⟨p2, p1698672844859⟩ (by decide +kernel)

theorem p3398451693113 : Nat.Prime 3398451693113 :=
  certified 3398451693113 3 42 [2, 2, 2, 7, 65839, 921743]
    ⟨p2, p2, p2, p7, p65839, p921743⟩ (by decide +kernel)

theorem p3398466440861 : Nat.Prime 3398466440861 :=
  certified 3398466440861 2 42 [2, 2, 5, 169923322043]
    ⟨p2, p2, p5, p169923322043⟩ (by decide +kernel)

theorem p3398532807101 : Nat.Prime 3398532807101 :=
  certified 3398532807101 3 42 [2, 2, 5, 5, 33985328071]
    ⟨p2, p2, p5, p5, p33985328071⟩ (by decide +kernel)

theorem p3399439875047 : Nat.Prime 3399439875047 :=
  certified 3399439875047 5 42 [2, 1699719937523]
    ⟨p2, p1699719937523⟩ (by decide +kernel)

theorem p3399683255317 : Nat.Prime 3399683255317 :=
  certified 3399683255317 2 42 [2, 2, 3, 3, 677, 139491353]
    ⟨p2, p2, p3, p3, p677, p139491353⟩ (by decide +kernel)

theorem p3399926644319 : Nat.Prime 3399926644319 :=
  certified 3399926644319 7 42 [2, 85333, 19921523]
    ⟨p2, p85333, p19921523⟩ (by decide +kernel)

theorem p3400701121789 : Nat.Prime 3400701121789 :=
  certified 3400701121789 2 42 [2, 2, 3, 131, 131, 16513709]
    ⟨p2, p2, p3, p131, p131, p16513709⟩ (by decide +kernel)

theorem p3401077328399 : Nat.Prime 3401077328399 :=
  certified 3401077328399 7 42 [2, 1700538664199]
    ⟨p2, p1700538664199⟩ (by decide +kernel)

theorem p3401099458847 : Nat.Prime 3401099458847 :=
  certified 3401099458847 5 42 [2, 157, 10831526939]
    ⟨p2, p157, p10831526939⟩ (by decide +kernel)

theorem p3401283882023 : Nat.Prime 3401283882023 :=
  certified 3401283882023 11 42 [2, 13, 23, 37, 5231, 29387]
    ⟨p2, p13, p23, p37, p5231, p29387⟩ (by decide +kernel)

theorem p3401394538349 : Nat.Prime 3401394538349 :=
  certified 3401394538349 2 42 [2, 2, 1973, 430992719]
    ⟨p2, p2, p1973, p430992719⟩ (by decide +kernel)

theorem p3401748650611 : Nat.Prime 3401748650611 :=
  certified 3401748650611 3 42 [2, 3, 3, 5, 59, 640630631]
    ⟨p2, p3, p3, p5, p59, p640630631⟩ (by decide +kernel)

theorem p3401851936859 : Nat.Prime 3401851936859 :=
  certified 3401851936859 2 42 [2, 19, 29, 3086979979]
    ⟨p2, p19, p29, p3086979979⟩ (by decide +kernel)

theorem p3401874069887 : Nat.Prime 3401874069887 :=
  certified 3401874069887 5 42 [2, 14173, 120012491]
    ⟨p2, p14173, p120012491⟩ (by decide +kernel)

theorem p3402316744349 : Nat.Prime 3402316744349 :=
  certified 3402316744349 2 42 [2, 2, 37, 41, 560698211]
    ⟨p2, p2, p37, p41, p560698211⟩ (by decide +kernel)

theorem p3402427417393 : Nat.Prime 3402427417393 :=
  certified 3402427417393 10 42 [2, 2, 2, 2, 3, 191, 229, 1620611]
    ⟨p2, p2, p2, p2, p3, p191, p229, p1620611⟩ (by decide +kernel)

theorem p3402700418861 : Nat.Prime 3402700418861 :=
  certified 3402700418861 2 42 [2, 2, 5, 151, 1126721993]
    ⟨p2, p2, p5, p151, p1126721993⟩ (by decide +kernel)

theorem p3402943915829 : Nat.Prime 3402943915829 :=
  certified 3402943915829 2 42 [2, 2, 773, 1100564009]
    ⟨p2, p2, p773, p1100564009⟩ (by decide +kernel)

theorem p3403423556549 : Nat.Prime 3403423556549 :=
  certified 3403423556549 2 42 [2, 2, 43, 1471, 13451629]
    ⟨p2, p2, p43, p1471, p13451629⟩ (by decide +kernel)

theorem p3404087730067 : Nat.Prime 3404087730067 :=
  certified 3404087730067 3 42 [2, 3, 317, 1789741183]
    ⟨p2, p3, p317, p1789741183⟩ (by decide +kernel)

theorem p3404109870433 : Nat.Prime 3404109870433 :=
  certified 3404109870433 5 42 [2, 2, 2, 2, 2, 3, 3, 43, 274879673]
    ⟨p2, p2, p2, p2, p2, p3, p3, p43, p274879673⟩ (by decide +kernel)

theorem p3404294375327 : Nat.Prime 3404294375327 :=
  certified 3404294375327 5 42 [2, 13, 130934399051]
    ⟨p2, p13, p130934399051⟩ (by decide +kernel)

theorem p3405578667053 : Nat.Prime 3405578667053 :=
  certified 3405578667053 2 42 [2, 2, 499, 9749, 175013]
    ⟨p2, p2, p499, p9749, p175013⟩ (by decide +kernel)

theorem p3405947761439 : Nat.Prime 3405947761439 :=
  certified 3405947761439 11 42 [2, 277, 6147920147]
    ⟨p2, p277, p6147920147⟩ (by decide +kernel)

theorem p3406375935707 : Nat.Prime 3406375935707 :=
  certified 3406375935707 2 42 [2, 24071, 70756843]
    ⟨p2, p24071, p70756843⟩ (by decide +kernel)

theorem p3406796753989 : Nat.Prime 3406796753989 :=
  certified 3406796753989 2 42 [2, 2, 3, 166741, 1702639]
    ⟨p2, p2, p3, p166741, p1702639⟩ (by decide +kernel)

theorem p3406863201353 : Nat.Prime 3406863201353 :=
  certified 3406863201353 3 42 [2, 2, 2, 13, 70991, 461443]
    ⟨p2, p2, p2, p13, p70991, p461443⟩ (by decide +kernel)

theorem p3407350501417 : Nat.Prime 3407350501417 :=
  certified 3407350501417 10 42 [2, 2, 2, 3, 45013, 3154043]
    ⟨p2, p2, p2, p3, p45013, p3154043⟩ (by decide +kernel)

theorem p3407394803507 : Nat.Prime 3407394803507 :=
  certified 3407394803507 2 42 [2, 1703697401753]
    ⟨p2, p1703697401753⟩ (by decide +kernel)

theorem p3407852605147 : Nat.Prime 3407852605147 :=
  certified 3407852605147 5 42 [2, 3, 11, 51634130381]
    ⟨p2, p3, p11, p51634130381⟩ (by decide +kernel)

theorem p3407985521251 : Nat.Prime 3407985521251 :=
  certified 3407985521251 10 42 [2, 3, 5, 5, 5, 5, 908796139]
    ⟨p2, p3, p5, p5, p5, p5, p908796139⟩ (by decide +kernel)

theorem p3408295667977 : Nat.Prime 3408295667977 :=
  certified 3408295667977 5 42 [2, 2, 2, 3, 3, 3, 3, 5259715537]
    ⟨p2, p2, p2, p3, p3, p3, p3, p5259715537⟩ (by decide +kernel)

theorem p3408347361239 : Nat.Prime 3408347361239 :=
  certified 3408347361239 7 42 [2, 23, 74094507853]
    ⟨p2, p23, p74094507853⟩ (by decide +kernel)

theorem p3409189267123 : Nat.Prime 3409189267123 :=
  certified 3409189267123 2 42 [2, 3, 3, 821, 230693549]
    ⟨p2, p3, p3, p821, p230693549⟩ (by decide +kernel)

theorem p3409602866333 : Nat.Prime 3409602866333 :=
  certified 3409602866333 3 42 [2, 2, 13, 23, 20347, 140111]
    ⟨p2, p2, p13, p23, p20347, p140111⟩ (by decide +kernel)

theorem p3410311970189 : Nat.Prime 3410311970189 :=
  certified 3410311970189 2 42 [2, 2, 891349, 956503]
    ⟨p2, p2, p891349, p956503⟩ (by decide +kernel)

theorem p3410585287721 : Nat.Prime 3410585287721 :=
  certified 3410585287721 3 42 [2, 2, 2, 5, 13, 7103, 923387]
    ⟨p2, p2, p2, p5, p13, p7103, p923387⟩ (by decide +kernel)

theorem p3410895553319 : Nat.Prime 3410895553319 :=
  certified 3410895553319 7 42 [2, 11, 23, 1753, 3845351]
    ⟨p2, p11, p23, p1753, p3845351⟩ (by decide +kernel)

theorem p3411183669337 : Nat.Prime 3411183669337 :=
  certified 3411183669337 5 42 [2, 2, 2, 3, 3, 101, 347, 1351829]
    ⟨p2, p2, p2, p3, p3, p101, p347, p1351829⟩ (by decide +kernel)

theorem p3411227996389 : Nat.Prime 3411227996389 :=
  certified 3411227996389 2 42 [2, 2, 3, 3, 3, 2389, 13221199]
    ⟨p2, p2, p3, p3, p3, p2389, p13221199⟩ (by decide +kernel)

theorem p3411493962517 : Nat.Prime 3411493962517 :=
  certified 3411493962517 2 42 [2, 2, 3, 3, 419, 226166399]
    ⟨p2, p2, p3, p3, p419, p226166399⟩ (by decide +kernel)

theorem p3411752550587 : Nat.Prime 3411752550587 :=
  certified 3411752550587 2 42 [2, 1705876275293]
    ⟨p2, p1705876275293⟩ (by decide +kernel)

theorem p3412269756193 : Nat.Prime 3412269756193 :=
  certified 3412269756193 5 42 [2, 2, 2, 2, 2, 3, 11, 2267, 1425371]
    ⟨p2, p2, p2, p2, p2, p3, p11, p2267, p1425371⟩ (by decide +kernel)

theorem p3412395369277 : Nat.Prime 3412395369277 :=
  certified 3412395369277 2 42 [2, 2, 3, 24023, 11837251]
    ⟨p2, p2, p3, p24023, p11837251⟩ (by decide +kernel)

theorem p3412550541311 : Nat.Prime 3412550541311 :=
  certified 3412550541311 7 42 [2, 5, 341255054131]
    ⟨p2, p5, p341255054131⟩ (by decide +kernel)

theorem p3412727885447 : Nat.Prime 3412727885447 :=
  certified 3412727885447 5 42 [2, 11, 2089, 74257537]
    ⟨p2, p11, p2089, p74257537⟩ (by decide +kernel)

theorem p3413392962359 : Nat.Prime 3413392962359 :=
  certified 3413392962359 7 42 [2, 61, 113, 239, 1035977]
    ⟨p2, p61, p113, p239, p1035977⟩ (by decide +kernel)

theorem p3413659016711 : Nat.Prime 3413659016711 :=
  certified 3413659016711 13 42 [2, 5, 2437, 140076283]
    ⟨p2, p5, p2437, p140076283⟩ (by decide +kernel)

theorem p3413821608331 : Nat.Prime 3413821608331 :=
  certified 3413821608331 2 42 [2, 3, 5, 7, 103, 997, 158303]
    ⟨p2, p3, p5, p7, p103, p997, p158303⟩ (by decide +kernel)

theorem p3413947249907 : Nat.Prime 3413947249907 :=
  certified 3413947249907 2 42 [2, 90197, 18924949]
    ⟨p2, p90197, p18924949⟩ (by decide +kernel)

theorem p3414619841159 : Nat.Prime 3414619841159 :=
  certified 3414619841159 7 42 [2, 37, 59, 313, 2498701]
    ⟨p2, p37, p59, p313, p2498701⟩ (by decide +kernel)

theorem p3415152047999 : Nat.Prime 3415152047999 :=
  certified 3415152047999 23 42 [2, 1707576023999]
    ⟨p2, p1707576023999⟩ (by decide +kernel)

theorem p3415499483371 : Nat.Prime 3415499483371 :=
  certified 3415499483371 3 42 [2, 3, 5, 13, 8757690983]
    ⟨p2, p3, p5, p13, p8757690983⟩ (by decide +kernel)

theorem p3415721259667 : Nat.Prime 3415721259667 :=
  certified 3415721259667 2 42 [2, 3, 41, 13885045771]
    ⟨p2, p3, p41, p13885045771⟩ (by decide +kernel)

theorem p3415920864779 : Nat.Prime 3415920864779 :=
  certified 3415920864779 2 42 [2, 31, 613, 89878463]
    ⟨p2, p31, p613, p89878463⟩ (by decide +kernel)

theorem p3416571469583 : Nat.Prime 3416571469583 :=
  certified 3416571469583 5 42 [2, 23, 241, 308187937]
    ⟨p2, p23, p241, p308187937⟩ (by decide +kernel)

theorem p3416963340997 : Nat.Prime 3416963340997 :=
  certified 3416963340997 5 42 [2, 2, 3, 3, 17, 17, 328427849]
    ⟨p2, p2, p3, p3, p17, p17, p328427849⟩ (by decide +kernel)

theorem p3417384812669 : Nat.Prime 3417384812669 :=
  certified 3417384812669 2 42 [2, 2, 83, 10293327749]
    ⟨p2, p2, p83, p10293327749⟩ (by decide +kernel)

theorem p3417473546659 : Nat.Prime 3417473546659 :=
  certified 3417473546659 2 42 [2, 3, 3, 29, 523, 12517943]
    ⟨p2, p3, p3, p29, p523, p12517943⟩ (by decide +kernel)

theorem p3417569676877 : Nat.Prime 3417569676877 :=
  certified 3417569676877 2 42 [2, 2, 3, 284797473073]
    ⟨p2, p2, p3, p284797473073⟩ (by decide +kernel)

theorem p3418161275917 : Nat.Prime 3418161275917 :=
  certified 3418161275917 2 42 [2, 2, 3, 3, 17, 29, 192594167]
    ⟨p2, p2, p3, p3, p17, p29, p192594167⟩ (by decide +kernel)

theorem p3418213043261 : Nat.Prime 3418213043261 :=
  certified 3418213043261 2 42 [2, 2, 5, 170910652163]
    ⟨p2, p2, p5, p170910652163⟩ (by decide +kernel)

theorem p3418590217223 : Nat.Prime 3418590217223 :=
  certified 3418590217223 5 42 [2, 306083, 5584417]
    ⟨p2, p306083, p5584417⟩ (by decide +kernel)

theorem p3418878658421 : Nat.Prime 3418878658421 :=
  certified 3418878658421 2 42 [2, 2, 5, 170943932921]
    ⟨p2, p2, p5, p170943932921⟩ (by decide +kernel)

theorem p3419093148179 : Nat.Prime 3419093148179 :=
  certified 3419093148179 2 42 [2, 563, 1709, 1776767]
    ⟨p2, p563, p1709, p1776767⟩ (by decide +kernel)

theorem p3419137526279 : Nat.Prime 3419137526279 :=
  certified 3419137526279 13 42 [2, 2039, 16103, 52067]
    ⟨p2, p2039, p16103, p52067⟩ (by decide +kernel)

theorem p3419181904583 : Nat.Prime 3419181904583 :=
  certified 3419181904583 5 42 [2, 1709590952291]
    ⟨p2, p1709590952291⟩ (by decide +kernel)

theorem p3419603513077 : Nat.Prime 3419603513077 :=
  certified 3419603513077 2 42 [2, 2, 3, 17, 23, 3527, 206639]
    ⟨p2, p2, p3, p17, p23, p3527, p206639⟩ (by decide +kernel)

theorem p3420402421487 : Nat.Prime 3420402421487 :=
  certified 3420402421487 5 42 [2, 1710201210743]
    ⟨p2, p1710201210743⟩ (by decide +kernel)

theorem p3420469001381 : Nat.Prime 3420469001381 :=
  certified 3420469001381 2 42 [2, 2, 5, 67, 2552588807]
    ⟨p2, p2, p5, p67, p2552588807⟩ (by decide +kernel)

theorem p3420602163157 : Nat.Prime 3420602163157 :=
  certified 3420602163157 2 42 [2, 2, 3, 493531, 577573]
    ⟨p2, p2, p3, p493531, p577573⟩ (by decide +kernel)

theorem p3421179227447 : Nat.Prime 3421179227447 :=
  certified 3421179227447 5 42 [2, 397, 4308789959]
    ⟨p2, p397, p4308789959⟩ (by decide +kernel)

theorem p3421356795403 : Nat.Prime 3421356795403 :=
  certified 3421356795403 2 42 [2, 3, 7, 13, 6266221237]
    ⟨p2, p3, p7, p13, p6266221237⟩ (by decide +kernel)

theorem p3421467777661 : Nat.Prime 3421467777661 :=
  certified 3421467777661 6 42 [2, 2, 3, 5, 57024462961]
    ⟨p2, p2, p3, p5, p57024462961⟩ (by decide +kernel)

theorem p3421475176709 : Nat.Prime 3421475176709 :=
  certified 3421475176709 2 42 [2, 2, 43, 3167, 6281117]
    ⟨p2, p2, p43, p3167, p6281117⟩ (by decide +kernel)

theorem p3421933923389 : Nat.Prime 3421933923389 :=
  certified 3421933923389 2 42 [2, 2, 855483480847]
    ⟨p2, p2, p855483480847⟩ (by decide +kernel)

theorem p3422622100561 : Nat.Prime 3422622100561 :=
  certified 3422622100561 14 42 [2, 2, 2, 2, 3, 5, 13, 17789, 61667]
    ⟨p2, p2, p2, p2, p3, p5, p13, p17789, p61667⟩ (by decide +kernel)

theorem p3422696102789 : Nat.Prime 3422696102789 :=
  certified 3422696102789 2 42 [2, 2, 855674025697]
    ⟨p2, p2, p855674025697⟩ (by decide +kernel)

theorem p3423821025829 : Nat.Prime 3423821025829 :=
  certified 3423821025829 2 42 [2, 2, 3, 7, 40759774117]
    ⟨p2, p2, p3, p7, p40759774117⟩ (by decide +kernel)

theorem p3423865435489 : Nat.Prime 3423865435489 :=
  certified 3423865435489 13 42 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 440311913]
    ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p3, p440311913⟩ (by decide +kernel)

theorem p3424427971429 : Nat.Prime 3424427971429 :=
  certified 3424427971429 6 42 [2, 2, 3, 285368997619]
    ⟨p2, p2, p3, p285368997619⟩ (by decide +kernel)

theorem p3425042371789 : Nat.Prime 3425042371789 :=
  certified 3425042371789 2 42 [2, 2, 3, 3, 29, 3280691927]
    ⟨p2, p2, p3, p3, p29, p3280691927⟩ (by decide +kernel)

theorem p3425049774719 : Nat.Prime 3425049774719 :=
  certified 3425049774719 11 42 [2, 11, 13, 11975698513]
    ⟨p2, p11, p13, p11975698513⟩ (by decide +kernel)

theorem p3425094191347 : Nat.Prime 3425094191347 :=
  certified 3425094191347 2 42 [2, 3, 19, 1657, 18131977]
    ⟨p2, p3, p19, p1657, p18131977⟩ (by decide +kernel)

theorem p3425605002317 : Nat.Prime 3425605002317 :=
  certified 3425605002317 2 42 [2, 2, 7, 43, 1097, 2593607]
    ⟨p2, p2, p7, p43, p1097, p2593607⟩ (by decide +kernel)

theorem p3425782685953 : Nat.Prime 3425782685953 :=
  certified 3425782685953 5 42 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 405514049]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p11, p405514049⟩ (by decide +kernel)

theorem p3425982585469 : Nat.Prime 3425982585469 :=
  certified 3425982585469 7 42 [2, 2, 3, 285498548789]
    ⟨p2, p2, p3, p285498548789⟩ (by decide +kernel)

theorem p3426271338359 : Nat.Prime 3426271338359 :=
  certified 3426271338359 7 42 [2, 11, 155739606289]
    ⟨p2, p11, p155739606289⟩ (by decide +kernel)

theorem p3426804452567 : Nat.Prime 3426804452567 :=
  certified 3426804452567 5 42 [2, 11, 16741, 9304333]
    ⟨p2, p11, p16741, p9304333⟩ (by decide +kernel)

theorem p3427004381011 : Nat.Prime 3427004381011 :=
  certified 3427004381011 2 42 [2, 3, 5, 7, 47, 997, 348259]
    ⟨p2, p3, p5, p7, p47, p997, p348259⟩ (by decide +kernel)

theorem p3427137669931 : Nat.Prime 3427137669931 :=
  certified 3427137669931 10 42 [2, 3, 5, 13, 22409, 392143]
    ⟨p2, p3, p5, p13, p22409, p392143⟩ (by decide +kernel)

theorem p3427263556357 : Nat.Prime 3427263556357 :=
  certified 3427263556357 2 42 [2, 2, 3, 23, 41843, 296767]
    ⟨p2, p2, p3, p23, p41843, p296767⟩ (by decide +kernel)

theorem p3427693068389 : Nat.Prime 3427693068389 :=
  certified 3427693068389 2 42 [2, 2, 487, 1759596031]
    ⟨p2, p2, p487, p1759596031⟩ (by decide +kernel)

theorem p3427915240361 : Nat.Prime 3427915240361 :=
  certified 3427915240361 3 42 [2, 2, 2, 5, 13, 7121, 925733]
    ⟨p2, p2, p2, p5, p13, p7121, p925733⟩ (by decide +kernel)

theorem p3427937457953 : Nat.Prime 3427937457953 :=
  certified 3427937457953 3 42 [2, 2, 2, 2, 2, 7, 61, 271, 925733]
    ⟨p2, p2, p2, p2, p2, p7, p61, p271, p925733⟩ (by decide +kernel)

theorem p3428863253341 : Nat.Prime 3428863253341 :=
  certified 3428863253341 2 42 [2, 2, 3, 5, 7, 37, 937, 235483]
    ⟨p2, p2, p3, p5, p7, p37, p937, p235483⟩ (by decide +kernel)

theorem p3429003987037 : Nat.Prime 3429003987037 :=
  certified 3429003987037 2 42 [2, 2, 3, 3, 3, 3, 10583345639]
    ⟨p2, p2, p3, p3, p3, p3, p10583345639⟩ (by decide +kernel)

theorem p3429085464839 : Nat.Prime 3429085464839 :=
  certified 3429085464839 11 42 [2, 11, 71, 28319, 77521]
    ⟨p2, p11, p71, p28319, p77521⟩ (by decide +kernel)

theorem p3429352125961 : Nat.Prime 3429352125961 :=
  certified 3429352125961 13 42 [2, 2, 2, 3, 5, 28577934383]
    ⟨p2, p2, p2, p3, p5, p28577934383⟩ (by decide +kernel)

theorem p3429448423127 : Nat.Prime 3429448423127 :=
  certified 3429448423127 5 42 [2, 11, 155884019233]
    ⟨p2, p11, p155884019233⟩ (by decide +kernel)

theorem p3429537313621 : Nat.Prime 3429537313621 :=
  certified 3429537313621 2 42 [2, 2, 3, 5, 11, 5196268657]
    ⟨p2, p2, p3, p5, p11, p5196268657⟩ (by decide +kernel)

theorem p3429648428377 : Nat.Prime 3429648428377 :=
  certified 3429648428377 5 42 [2, 2, 2, 3, 271, 527313719]
    ⟨p2, p2, p2, p3, p271, p527313719⟩ (by decide +kernel)

theorem p3429729914201 : Nat.Prime 3429729914201 :=
  certified 3429729914201 3 42 [2, 2, 2, 5, 5, 107, 4327, 37039]
    ⟨p2, p2, p2, p5, p5, p107, p4327, p37039⟩ (by decide +kernel)

theorem p3430470735407 : Nat.Prime 3430470735407 :=
  certified 3430470735407 5 42 [2, 11, 13, 11994652921]
    ⟨p2, p11, p13, p11994652921⟩ (by decide +kernel)

theorem p3431041222229 : Nat.Prime 3431041222229 :=
  certified 3431041222229 2 42 [2, 2, 37, 23182710961]
    ⟨p2, p2, p37, p23182710961⟩ (by decide +kernel)

theorem p3432048951197 : Nat.Prime 3432048951197 :=
  certified 3432048951197 2 42 [2, 2, 229, 421, 8899711]
    ⟨p2, p2, p229, p421, p8899711⟩ (by decide +kernel)

theorem p3432597336521 : Nat.Prime 3432597336521 :=
  certified 3432597336521 6 42 [2, 2, 2, 5, 11, 16843, 463181]
    ⟨p2, p2, p2, p5, p11, p16843, p463181⟩ (by decide +kernel)

theorem p3433649765669 : Nat.Prime 3433649765669 :=
  certified 3433649765669 2 42 [2, 2, 307, 32381, 86351]
    ⟨p2, p2, p307, p32381, p86351⟩ (by decide +kernel)

theorem p3433842481907 : Nat.Prime 3433842481907 :=
  certified 3433842481907 2 42 [2, 1716921240953]
    ⟨p2, p1716921240953⟩ (by decide +kernel)

theorem p3434005553423 : Nat.Prime 3434005553423 :=
  certified 3434005553423 5 42 [2, 1717002776711]
    ⟨p2, p1717002776711⟩ (by decide +kernel)

theorem p3434465139359 : Nat.Prime 3434465139359 :=
  certified 3434465139359 7 42 [2, 11, 156112051789]
    ⟨p2, p11, p156112051789⟩ (by decide +kernel)

theorem p3434650464781 : Nat.Prime 3434650464781 :=
  certified 3434650464781 2 42 [2, 2, 3, 3, 5, 37, 515713283]
    ⟨p2, p2, p3, p3, p5, p37, p515713283⟩ (by decide +kernel)

theorem p3435006303889 : Nat.Prime 3435006303889 :=
  certified 3435006303889 17 42 [2, 2, 2, 2, 3, 53, 1667, 809981]
    ⟨p2, p2, p2, p2, p3, p53, p1667, p809981⟩ (by decide +kernel)

theorem p3435399228253 : Nat.Prime 3435399228253 :=
  certified 3435399228253 6 42 [2, 2, 3, 557, 513973553]
    ⟨p2, p2, p3, p557, p513973553⟩ (by decide +kernel)

theorem p3435673552237 : Nat.Prime 3435673552237 :=
  certified 3435673552237 2 42 [2, 2, 3, 3, 1531, 62335321]
    ⟨p2, p2, p3, p3, p1531, p62335321⟩ (by decide +kernel)

theorem p3435895982663 : Nat.Prime 3435895982663 :=
  certified 3435895982663 5 42 [2, 11, 13, 12013622317]
    ⟨p2, p11, p13, p12013622317⟩ (by decide +kernel)

theorem p3435933055117 : Nat.Prime 3435933055117 :=
  certified 3435933055117 2 42 [2, 2, 3, 599, 478009607]
    ⟨p2, p2, p3, p599, p478009607⟩ (by decide +kernel)

theorem p3436096176239 : Nat.Prime 3436096176239 :=
  certified 3436096176239 11 42 [2, 11, 156186189829]
    ⟨p2, p11, p156186189829⟩ (by decide +kernel)

theorem p3436288960633 : Nat.Prime 3436288960633 :=
  certified 3436288960633 5 42 [2, 2, 2, 3, 11, 61, 103, 2071661]
    ⟨p2, p2, p2, p3, p11, p61, p103, p2071661⟩ (by decide +kernel)

theorem p3436422430027 : Nat.Prime 3436422430027 :=
  certified 3436422430027 2 42 [2, 3, 572737071671]
    ⟨p2, p3, p572737071671⟩ (by decide +kernel)

theorem p3436466920421 : Nat.Prime 3436466920421 :=
  certified 3436466920421 2 42 [2, 2, 5, 171823346021]
    ⟨p2, p2, p5, p171823346021⟩ (by decide +kernel)

theorem p3436600393069 : Nat.Prime 3436600393069 :=
  certified 3436600393069 2 42 [2, 2, 3, 479, 577, 1036183]
    ⟨p2, p2, p3, p479, p577, p1036183⟩ (by decide +kernel)

theorem p3437089815337 : Nat.Prime 3437089815337 :=
  certified 3437089815337 11 42 [2, 2, 2, 3, 143212075639]
    ⟨p2, p2, p2, p3, p143212075639⟩ (by decide +kernel)

theorem p3437564440487 : Nat.Prime 3437564440487 :=
  certified 3437564440487 5 42 [2, 11, 83, 1873, 1005107]
    ⟨p2, p11, p83, p1873, p1005107⟩ (by decide +kernel)

theorem p3437720183879 : Nat.Prime 3437720183879 :=
  certified 3437720183879 7 42 [2, 1718860091939]
    ⟨p2, p1718860091939⟩ (by decide +kernel)

theorem p3438009430789 : Nat.Prime 3438009430789 :=
  certified 3438009430789 2 42 [2, 2, 3, 461, 1439, 431881]
    ⟨p2, p2, p3, p461, p1439, p431881⟩ (by decide +kernel)

theorem p3439760006273 : Nat.Prime 3439760006273 :=
  certified 3439760006273 3 42 [2, 2, 2, 2, 2, 2, 2, 37, 71, 353, 28979]
    ⟨p2, p2, p2, p2, p2, p2, p2, p37, p71, p353, p28979⟩ (by decide +kernel)

theorem p3439767424859 : Nat.Prime 3439767424859 :=
  certified 3439767424859 2 42 [2, 19, 90520195391]
    ⟨p2, p19, p90520195391⟩ (by decide +kernel)

theorem p3439811936927 : Nat.Prime 3439811936927 :=
  certified 3439811936927 5 42 [2, 208799, 8237137]
    ⟨p2, p208799, p8237137⟩ (by decide +kernel)

theorem p3439945474627 : Nat.Prime 3439945474627 :=
  certified 3439945474627 2 42 [2, 3, 193, 1901, 1562647]
    ⟨p2, p3, p193, p1901, p1562647⟩ (by decide +kernel)

theorem p3440405456269 : Nat.Prime 3440405456269 :=
  certified 3440405456269 6 42 [2, 2, 3, 11, 26063677699]
    ⟨p2, p2, p3, p11, p26063677699⟩ (by decide +kernel)

theorem p3440501909869 : Nat.Prime 3440501909869 :=
  certified 3440501909869 7 42 [2, 2, 3, 29, 9886499741]
    ⟨p2, p2, p3, p29, p9886499741⟩ (by decide +kernel)

theorem p3441028709957 : Nat.Prime 3441028709957 :=
  certified 3441028709957 2 42 [2, 2, 860257177489]
    ⟨p2, p2, p860257177489⟩ (by decide +kernel)

theorem p3441073230149 : Nat.Prime 3441073230149 :=
  certified 3441073230149 2 42 [2, 2, 293, 593, 4951213]
    ⟨p2, p2, p293, p593, p4951213⟩ (by decide +kernel)

theorem p3441169691077 : Nat.Prime 3441169691077 :=
  certified 3441169691077 5 42 [2, 2, 3, 13, 22058780071]
    ⟨p2, p2, p3, p13, p22058780071⟩ (by decide +kernel)

theorem p3441592652969 : Nat.Prime 3441592652969 :=
  certified 3441592652969 3 42 [2, 2, 2, 61, 7603, 927587]
    ⟨p2, p2, p2, p61, p7603, p927587⟩ (by decide +kernel)

theorem p3442015637279 : Nat.Prime 3442015637279 :=
  certified 3442015637279 7 42 [2, 1721007818639]
    ⟨p2, p1721007818639⟩ (by decide +kernel)

theorem p3442149221783 : Nat.Prime 3442149221783 :=
  certified 3442149221783 5 42 [2, 8699, 197847409]
    ⟨p2, p8699, p197847409⟩ (by decide +kernel)

theorem p3442186327297 : Nat.Prime 3442186327297 :=
  certified 3442186327297 5 42 [2, 2, 2, 2, 2, 2, 2, 2, 3, 379, 11825893]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p379, p11825893⟩ (by decide +kernel)

theorem p3442238276921 : Nat.Prime 3442238276921 :=
  certified 3442238276921 3 42 [2, 2, 2, 5, 185533, 463831]
    ⟨p2, p2, p2, p5, p185533, p463831⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
