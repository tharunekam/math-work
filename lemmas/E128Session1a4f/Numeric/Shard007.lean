import E128Session1a4f.Numeric.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Shard007
open E128Session1a4f.Compact



-- Source packet SHA256 ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58; exact subtree path 00110.


def rootSystem : LinearSystem 27 := (((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append ((fun i => -(tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]) i)) ((-(20)))).append ((fun i => -(tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) i)) ((-(20)))).append (tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)


def normal0 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta0 : ℤ := 20

def geSystem0 : LinearSystem 28 := rootSystem.append normal0 beta0

def leSystem0 : LinearSystem 28 := rootSystem.append (fun i => -normal0 i) (-beta0)

def normal1 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta1 : ℤ := 20

def geSystem1 : LinearSystem 29 := geSystem0.append normal1 beta1

def leSystem1 : LinearSystem 29 := geSystem0.append (fun i => -normal1 i) (-beta1)

def normal2 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta2 : ℤ := 20

def geSystem2 : LinearSystem 30 := geSystem1.append normal2 beta2

def leSystem2 : LinearSystem 30 := geSystem1.append (fun i => -normal2 i) (-beta2)

def normal3 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta3 : ℤ := 20

def geSystem3 : LinearSystem 31 := geSystem2.append normal3 beta3

def leSystem3 : LinearSystem 31 := geSystem2.append (fun i => -normal3 i) (-beta3)

def leaf4_low0 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf4_high0 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf4_low1 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf4_high1 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf4_low2 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf4_high2 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf4_low3 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [14], coeff := tab [1] }

def leaf4_high3 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf4_low4 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf4_high4 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf4_low5 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf4_high5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf4_data : Leaf 31 := {
  den := 614465008920681761098700632386885596355649260155759362015073148718750176000
  productCount := 67
  products := tab [⟨0, 15, 117520048226915734153844335134174873592500433498375768824043651370692800000⟩, ⟨0, 21, 23595339511433778487025568910139247763120544179422462933723415626060926976⟩, ⟨0, 27, 154357595435104227219873387596522856743441563170537448741145532980471040000⟩, ⟨0, 41, 85221860672578031595726772131470273013783372507336156952832688347895936000⟩, ⟨0, 44, 14385397207709417625520744702042810613663932662342987086822734582499520000⟩, ⟨1, 41, 73092861367799354654116515891294646869688504913107438962718914146634816000⟩, ⟨5, 15, 8524327858176943095023688190079208006907711047479213487616840905368832000⟩, ⟨5, 28, 117520048226915734153844335134174873592500433498375768824043651370692800000⟩, ⟨5, 43, 91720314406506347959199296335407762214200532186668520559391539299721440000⟩, ⟨10, 33, 40339824291724416131589239539608913233158413749501084538897984901921280000⟩, ⟨11, 16, 240517969722204438446614802134603939252047213733696236750008031307317484800⟩, ⟨11, 28, 117520048226915734153844335134174873592500433498375768824043651370692800000⟩, ⟨11, 38, 289229167798641999072935084398577815292971351483195677033861448459914316875⟩, ⟨11, 44, 120181531672054708133210809782801775141507060962897808294470522298793784000⟩, ⟨12, 26, 57084671204049405373207953663295740119327603948346142166334594389337120000⟩, ⟨13, 40, 29481761016232756684914628662447765907729004853813315166031729856846960000⟩, ⟨14, 15, 17049444129955271404910031179288094075969224140005363639448222769016000000⟩, ⟨14, 16, 8373171450489144401078037534717041757309330077647078587373460515450080000⟩, ⟨14, 41, 44426476188894854054725034809378357072660987269257968121349990173389920000⟩, ⟨14, 42, 23290643098196199965128824755688360041170176691412455283427284562142080000⟩, ⟨14, 43, 23747322374631419572288213476388131806683317410851915190945466612380160000⟩, ⟨15, 15, 97349352241789374965395886749227001808538461253824811492242471507110020000⟩, ⟨15, 21, 31892489607798684157419940676550670095048313391304150807909028473806400000⟩, ⟨15, 25, 16744816621093037408718036783335885001720864068878253587691256893000880000⟩, ⟨16, 21, 91256727689641779420736265896268749083851114555315837460254546821089600000⟩, ⟨16, 25, 32119602791369371756722779648035197594210021077575559154571410949301688000⟩, ⟨16, 41, 614461966443587981432957523701542910497930838005793305565713948595336640⟩, ⟨16, 43, 23366863512643486617873032591467124765414271304445660915879262833907168000⟩, ⟨18, 41, 32297606646180708616712616226099495952585063758517387940379182580569600000⟩, ⟨18, 44, 103134075639824837873022905921637060949299345601679088390004991372008800000⟩, ⟨21, 21, 82962482845841187394351015823589218431663548929432026986369720831203520000⟩, ⟨21, 25, 8753019465008375803888283813412292172335197122589648227431822629563200000⟩, ⟨21, 27, 282761258894394469331980453384780808370729235188506653888647126787234560000⟩, ⟨21, 34, 8524327858176943095023688190079208006907711047479213487616840905368832000⟩, ⟨21, 36, 8294917511699526229105345595140246974530738207762526451042867426520640000⟩, ⟨21, 38, 8294917511699526229105345595140246974530738207762526451042867426520640000⟩, ⟨21, 41, 49321361855003717573213981835575350675419197699461670011963661425712640000⟩, ⟨22, 22, 25651163684552059945967866264580538958167890770640327746576293869255040000⟩, ⟨22, 37, 20169912145862208065794619769804456616579206874750542269448992450960640000⟩, ⟨22, 43, 145224009906399835076685613182527421433178748781748250590781891975709440000⟩, ⟨22, 44, 129012202914131527730203733105572939485433661815482847467363897686234880000⟩, ⟨25, 28, 614461966443587981432957523701542910497930838005793305565713948595336640⟩, ⟨25, 33, 248281471768402367215574259012587315979976568855613999314362972457257920000⟩, ⟨25, 40, 248585752806237872830427260300909097694319598281546009659063762679594880000⟩, ⟨26, 26, 36838247388704315433630546984504970653353167746150677791709469340248000000⟩, ⟨26, 36, 23595339511433778487025568910139247763120544179422462933723415626060926976⟩, ⟨26, 37, 57084671204049405373207953663295740119327603948346142166334594389337120000⟩, ⟨26, 38, 23595339511433778487025568910139247763120544179422462933723415626060926976⟩, ⟨26, 44, 23595339511433778487025568910139247763120544179422462933723415626060926976⟩, ⟨27, 27, 31966229468163536606338830712797030025903916428047050578563153395133120000⟩, ⟨27, 43, 273778899088761980265973910990229004534178353323498163368104638987320480000⟩, ⟨27, 44, 111720357535197814805992277036644165545078334182871510102857081562788480000⟩, ⟨28, 33, 117520048226915734153844335134174873592500433498375768824043651370692800000⟩, ⟨28, 39, 20169912145862208065794619769804456616579206874750542269448992450960640000⟩, ⟨28, 43, 6090482046247017437110812459596790963085217557326145099219631649072720000⟩, ⟨28, 44, 82962482845841187394351015823589218431663548929432026986369720831203520000⟩, ⟨33, 43, 154357595435104227219873387596522856743441563170537448741145532980471040000⟩, ⟨34, 43, 59140711289023965586532616473721095790176051292564119132752239750611520000⟩, ⟨35, 41, 12127538811386604896703109020425189022985477065903815241428564774907960000⟩, ⟨36, 41, 204007875102302358914910500594030781130926772935785872615071694573319440000⟩, ⟨38, 40, 8524327858176943095023688190079208006907711047479213487616840905368832000⟩, ⟨38, 41, 166003837708549978854871589064529737916779702203178030132672719983417560000⟩, ⟨40, 41, 12127538811386604896703109020425189022985477065903815241428564774907960000⟩, ⟨40, 43, 121779685502401239780978503188333957110756916586661248688577110536500320000⟩, ⟨40, 44, 8524327858176943095023688190079208006907711047479213487616840905368832000⟩, ⟨41, 44, 106737524687383827760654593319047360039546671390677710356485521586983360000⟩, ⟨43, 43, 218445584580817537565042696539479813328599185594207870899043344865953920000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 6
  halves := tab [⟨⟨9735, 3⟩, 156184312540845105648510942479321943805494126048295288371218261181423360000, leaf4_low0, leaf4_high0⟩, ⟨⟨11576, 2⟩, 144615796142783838054423336386322725400018065914494788077587222245165088000, leaf4_low1, leaf4_high1⟩, ⟨⟨9230, 4⟩, 105987981111448581950226297756379672334795930573051683711116598120156320000, leaf4_low2, leaf4_high2⟩, ⟨⟨9244, 1⟩, 58760024113457867076922167567087436796250216749187884412021825685346400000, leaf4_low3, leaf4_high3⟩, ⟨⟨2424, 7⟩, 107434230610891483546139743137754043470707404380887131413376401075159488000, leaf4_low4, leaf4_high4⟩, ⟨⟨4803, 2⟩, 41482664401254884822478145060019774548383516489842586029752840411499520000, leaf4_low5, leaf4_high5⟩] }

def tree4 : ProofTree 31 := .leaf leaf4_data

theorem checked4 : CheckTree geSystem3 graph tree4 := by decide +kernel

def leaf5_low0 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf5_high0 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf5_low1 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf5_high1 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf5_low2 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf5_high2 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf5_low3 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf5_high3 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [7], coeff := tab [1] }

def leaf5_low4 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf5_high4 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf5_low5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf5_high5 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf5_low6 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf5_high6 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf5_low7 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [14], coeff := tab [1] }

def leaf5_high7 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf5_low8 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf5_high8 : Dual 31 := { den := 1, massCoeff := 1, terms := 2, row := tab [19, 30], coeff := tab [1, 1] }

def leaf5_low9 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf5_high9 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf5_data : Leaf 31 := {
  den := 754
  productCount := 67
  products := tab [⟨0, 21, 96⟩, ⟨0, 27, 92⟩, ⟨0, 42, 284⟩, ⟨0, 43, 232⟩, ⟨2, 26, 40⟩, ⟨5, 20, 336⟩, ⟨5, 28, 80⟩, ⟨5, 38, 22⟩, ⟨5, 41, 48⟩, ⟨5, 43, 30⟩, ⟨9, 14, 4⟩, ⟨10, 14, 40⟩, ⟨10, 33, 72⟩, ⟨11, 22, 104⟩, ⟨11, 23, 364⟩, ⟨11, 33, 8⟩, ⟨11, 35, 12⟩, ⟨11, 38, 60⟩, ⟨11, 43, 28⟩, ⟨12, 25, 40⟩, ⟨14, 14, 20⟩, ⟨14, 40, 6⟩, ⟨14, 44, 56⟩, ⟨15, 27, 40⟩, ⟨16, 16, 40⟩, ⟨16, 21, 504⟩, ⟨16, 22, 60⟩, ⟨16, 26, 168⟩, ⟨16, 27, 324⟩, ⟨16, 42, 208⟩, ⟨16, 43, 12⟩, ⟨18, 41, 32⟩, ⟨19, 40, 16⟩, ⟨19, 41, 30⟩, ⟨20, 41, 6⟩, ⟨21, 21, 408⟩, ⟨21, 27, 648⟩, ⟨21, 33, 60⟩, ⟨21, 40, 24⟩, ⟨21, 41, 426⟩, ⟨21, 42, 224⟩, ⟨21, 43, 72⟩, ⟨22, 33, 28⟩, ⟨22, 40, 32⟩, ⟨23, 40, 24⟩, ⟨25, 25, 20⟩, ⟨25, 33, 352⟩, ⟨25, 44, 56⟩, ⟨26, 26, 32⟩, ⟨26, 33, 32⟩, ⟨26, 37, 40⟩, ⟨26, 38, 40⟩, ⟨26, 40, 8⟩, ⟨27, 27, 264⟩, ⟨27, 33, 20⟩, ⟨27, 40, 2⟩, ⟨27, 41, 52⟩, ⟨27, 44, 136⟩, ⟨28, 33, 116⟩, ⟨30, 41, 30⟩, ⟨33, 41, 84⟩, ⟨33, 43, 48⟩, ⟨35, 40, 2⟩, ⟨41, 41, 50⟩, ⟨41, 42, 42⟩, ⟨42, 42, 72⟩, ⟨43, 43, 8⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 7⟩, 92, leaf5_low0, leaf5_high0⟩, ⟨⟨9735, 3⟩, 142, leaf5_low1, leaf5_high1⟩, ⟨⟨6640, 3⟩, 24, leaf5_low2, leaf5_high2⟩, ⟨⟨11580, 6⟩, 160, leaf5_low3, leaf5_high3⟩, ⟨⟨7137, 4⟩, 157, leaf5_low4, leaf5_high4⟩, ⟨⟨11580, 1⟩, 52, leaf5_low5, leaf5_high5⟩, ⟨⟨9230, 4⟩, 35, leaf5_low6, leaf5_high6⟩, ⟨⟨9244, 1⟩, 41, leaf5_low7, leaf5_high7⟩, ⟨⟨7105, 1⟩, 7, leaf5_low8, leaf5_high8⟩, ⟨⟨4739, 6⟩, 44, leaf5_low9, leaf5_high9⟩] }

def tree5 : ProofTree 31 := .leaf leaf5_data

theorem checked5 : CheckTree leSystem3 graph tree5 := by decide +kernel

def tree3 : ProofTree 30 := .split normal3 beta3 tree4 tree5

theorem checked3 : CheckTree geSystem2 graph tree3 := ⟨checked4, checked5⟩

def normal6 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta6 : ℤ := 20

def geSystem6 : LinearSystem 31 := leSystem2.append normal6 beta6

def leSystem6 : LinearSystem 31 := leSystem2.append (fun i => -normal6 i) (-beta6)

def normal7 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]

def beta7 : ℤ := 20

def geSystem7 : LinearSystem 32 := geSystem6.append normal7 beta7

def leSystem7 : LinearSystem 32 := geSystem6.append (fun i => -normal7 i) (-beta7)

def leaf8_low0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf8_high0 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf8_low1 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf8_high1 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf8_low2 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_high2 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf8_low3 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_high3 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf8_low4 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf8_high4 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf8_low5 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [14], coeff := tab [1] }

def leaf8_high5 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low6 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf8_high6 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf8_low7 : Dual 32 := { den := 2, massCoeff := -1, terms := 3, row := tab [15, 20, 22], coeff := tab [1, 1, 1] }

def leaf8_high7 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_low8 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf8_high8 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf8_low9 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf8_high9 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf8_low10 : Dual 32 := { den := 1, massCoeff := 1, terms := 6, row := tab [2, 13, 14, 16, 24, 27], coeff := tab [1, 2, 1, 1, 1, 2] }

def leaf8_high10 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf8_data : Leaf 32 := {
  den := 583326558513167650346542
  productCount := 66
  products := tab [⟨0, 42, 58333174763100927430104⟩, ⟨0, 45, 33487563289928310191356⟩, ⟨1, 41, 32136807465481312273680⟩, ⟨2, 41, 55902625814638388787183⟩, ⟨3, 33, 145832936907752318575260⟩, ⟨8, 36, 29166587381550463715052⟩, ⟨9, 16, 58333174763100927430104⟩, ⟨9, 36, 58333174763100927430104⟩, ⟨9, 38, 58333174763100927430104⟩, ⟨10, 33, 87499762144651391145156⟩, ⟨10, 34, 87499762144651391145156⟩, ⟨10, 41, 73726651436697005501937⟩, ⟨14, 35, 87499762144651391145156⟩, ⟨14, 39, 29166587381550463715052⟩, ⟨15, 15, 58333174763100927430104⟩, ⟨16, 23, 58333174763100927430104⟩, ⟨16, 28, 145832936907752318575260⟩, ⟨16, 35, 58333174763100927430104⟩, ⟨16, 39, 32407319312833848572280⟩, ⟨16, 45, 168518060426736012575856⟩, ⟨17, 39, 32136807465481312273680⟩, ⟨17, 45, 33487563289928310191356⟩, ⟨19, 38, 82098542259179083049776⟩, ⟨19, 41, 55362503826091157977645⟩, ⟨20, 20, 29166587381550463715052⟩, ⟨20, 28, 87499762144651391145156⟩, ⟨20, 38, 49691222946345234477496⟩, ⟨20, 45, 87499762144651391145156⟩, ⟨21, 27, 280863434044560020959760⟩, ⟨21, 30, 56172686808912004191952⟩, ⟨21, 38, 79938054304990159811624⟩, ⟨21, 41, 144752692930657856956184⟩, ⟨22, 38, 77777566350801236573472⟩, ⟨23, 28, 58333174763100927430104⟩, ⟨23, 45, 91820738053029237621460⟩, ⟨24, 38, 34567807267022771810432⟩, ⟨24, 41, 14314889512417405504320⟩, ⟨25, 41, 58333174763100927430104⟩, ⟨26, 26, 58333174763100927430104⟩, ⟨26, 35, 58333174763100927430104⟩, ⟨26, 39, 29166587381550463715052⟩, ⟨26, 41, 58333174763100927430104⟩, ⟨27, 27, 145832936907752318575260⟩, ⟨27, 30, 10802439770944616190760⟩, ⟨27, 35, 29166587381550463715052⟩, ⟨27, 39, 81289262490385907790000⟩, ⟨28, 28, 145832936907752318575260⟩, ⟨28, 35, 29166587381550463715052⟩, ⟨28, 38, 57252930786006465811028⟩, ⟨28, 41, 32136807465481312273680⟩, ⟨28, 45, 145832936907752318575260⟩, ⟨29, 38, 15123415679322462667064⟩, ⟨29, 39, 29166587381550463715052⟩, ⟨30, 30, 31327075335739386953204⟩, ⟨33, 37, 29166587381550463715052⟩, ⟨34, 35, 87499762144651391145156⟩, ⟨34, 38, 15123415679322462667064⟩, ⟨34, 39, 58333174763100927430104⟩, ⟨35, 36, 29166587381550463715052⟩, ⟨35, 37, 29166587381550463715052⟩, ⟨35, 41, 76157200385159544144858⟩, ⟨35, 45, 29166587381550463715052⟩, ⟨36, 41, 32677702191486812743920⟩, ⟨36, 43, 87499762144651391145156⟩, ⟨39, 39, 52121441342795198315760⟩, ⟨43, 45, 33487563289928310191356⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨9743, 12⟩, 16203659656416924286140, leaf8_low0, leaf8_high0⟩, ⟨⟨13831, 3⟩, 71296102488234466859016, leaf8_low1, leaf8_high1⟩, ⟨⟨11576, 6⟩, 14583293690775231857526, leaf8_low2, leaf8_high2⟩, ⟨⟨2424, 13⟩, 39969027152495079905812, leaf8_low3, leaf8_high3⟩, ⟨⟨10552, 6⟩, 32948134654383065557440, leaf8_low4, leaf8_high4⟩, ⟨⟨9244, 1⟩, 56847390688293262611840, leaf8_low5, leaf8_high5⟩, ⟨⟨9230, 4⟩, 88982808960662431673040, leaf8_low6, leaf8_high6⟩, ⟨⟨11320, 2⟩, 44826302143535596407360, leaf8_low7, leaf8_high7⟩, ⟨⟨2424, 7⟩, 58333174763100927430104, leaf8_low8, leaf8_high8⟩, ⟨⟨2544, 12⟩, 58333174763100927430104, leaf8_low9, leaf8_high9⟩, ⟨⟨11308, 4⟩, 101003489552169736328160, leaf8_low10, leaf8_high10⟩] }

def tree8 : ProofTree 32 := .leaf leaf8_data

theorem checked8 : CheckTree geSystem7 graph tree8 := by decide +kernel

def leaf9_low0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf9_high0 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf9_low1 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf9_high1 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf9_low2 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf9_high2 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf9_low3 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf9_high3 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf9_low4 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [14], coeff := tab [1] }

def leaf9_high4 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf9_low5 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf9_high5 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf9_low6 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf9_high6 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf9_low7 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf9_high7 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf9_low8 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf9_high8 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf9_low9 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf9_high9 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf9_low10 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf9_high10 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf9_low11 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf9_high11 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf9_low12 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf9_high12 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf9_low13 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf9_high13 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf9_data : Leaf 32 := {
  den := 829060824
  productCount := 81
  products := tab [⟨0, 15, 53620496⟩, ⟨0, 38, 30689472⟩, ⟨2, 25, 9549652⟩, ⟨2, 41, 79482998⟩, ⟨2, 44, 60605992⟩, ⟨3, 41, 41057100⟩, ⟨4, 21, 25978186⟩, ⟨4, 36, 27882182⟩, ⟨5, 15, 57732044⟩, ⟨5, 16, 211854166⟩, ⟨5, 20, 38814074⟩, ⟨5, 42, 87302466⟩, ⟨8, 39, 13762198⟩, ⟨9, 32, 17701856⟩, ⟨9, 38, 54635232⟩, ⟨10, 15, 130212394⟩, ⟨10, 38, 90271690⟩, ⟨10, 43, 57109522⟩, ⟨11, 14, 59123736⟩, ⟨11, 16, 277952134⟩, ⟨11, 22, 8554030⟩, ⟨11, 23, 75507522⟩, ⟨11, 27, 44085164⟩, ⟨11, 28, 39345226⟩, ⟨12, 16, 21668890⟩, ⟨12, 44, 24207928⟩, ⟨14, 16, 24004824⟩, ⟨14, 21, 60605992⟩, ⟨14, 27, 3814092⟩, ⟨15, 36, 25322894⟩, ⟨16, 16, 63496842⟩, ⟨16, 20, 57408698⟩, ⟨16, 23, 23945760⟩, ⟨16, 28, 34021166⟩, ⟨16, 38, 146395720⟩, ⟨16, 42, 16200344⟩, ⟨17, 19, 26802778⟩, ⟨17, 21, 1054600⟩, ⟨17, 36, 90629816⟩, ⟨19, 19, 33093586⟩, ⟨19, 27, 38016678⟩, ⟨19, 33, 47376592⟩, ⟨19, 35, 86488346⟩, ⟨19, 38, 191629368⟩, ⟨19, 40, 64819456⟩, ⟨19, 41, 56617564⟩, ⟨19, 42, 13988710⟩, ⟨20, 21, 3738176⟩, ⟨21, 27, 263253282⟩, ⟨21, 30, 21260766⟩, ⟨21, 38, 245272768⟩, ⟨25, 25, 60341528⟩, ⟨25, 30, 29930162⟩, ⟨25, 33, 118698944⟩, ⟨25, 34, 64819456⟩, ⟨25, 41, 127495458⟩, ⟨26, 26, 29674736⟩, ⟨26, 33, 11972880⟩, ⟨26, 36, 6243904⟩, ⟨27, 27, 162509518⟩, ⟨27, 36, 31838806⟩, ⟨27, 42, 21654588⟩, ⟨28, 28, 160743116⟩, ⟨28, 37, 216202560⟩, ⟨28, 38, 7809442⟩, ⟨29, 30, 50791876⟩, ⟨29, 34, 1318070⟩, ⟨29, 39, 39829432⟩, ⟨29, 41, 39345226⟩, ⟨33, 35, 41647616⟩, ⟨33, 39, 23945760⟩, ⟨34, 37, 21091318⟩, ⟨34, 39, 82032968⟩, ⟨35, 38, 36601168⟩, ⟨35, 39, 59685568⟩, ⟨35, 41, 44075116⟩, ⟨36, 40, 12780358⟩, ⟨37, 38, 20400824⟩, ⟨39, 39, 59685568⟩, ⟨39, 41, 44075116⟩, ⟨40, 44, 21260766⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨9743, 12⟩, 123820867, leaf9_low0, leaf9_high0⟩, ⟨⟨11576, 2⟩, 8352419, leaf9_low1, leaf9_high1⟩, ⟨⟨11324, 8⟩, 133629450, leaf9_low2, leaf9_high2⟩, ⟨⟨9230, 4⟩, 81254759, leaf9_low3, leaf9_high3⟩, ⟨⟨9244, 1⟩, 80371558, leaf9_low4, leaf9_high4⟩, ⟨⟨2544, 12⟩, 22709219, leaf9_low5, leaf9_high5⟩, ⟨⟨5767, 13⟩, 28500996, leaf9_low6, leaf9_high6⟩, ⟨⟨2424, 7⟩, 48692254, leaf9_low7, leaf9_high7⟩, ⟨⟨6624, 4⟩, 104799098, leaf9_low8, leaf9_high8⟩, ⟨⟨2424, 13⟩, 60786121, leaf9_low9, leaf9_high9⟩, ⟨⟨4743, 6⟩, 65229624, leaf9_low10, leaf9_high10⟩, ⟨⟨4803, 2⟩, 25132836, leaf9_low11, leaf9_high11⟩, ⟨⟨4803, 8⟩, 16878790, leaf9_low12, leaf9_high12⟩, ⟨⟨7105, 1⟩, 28902833, leaf9_low13, leaf9_high13⟩] }

def tree9 : ProofTree 32 := .leaf leaf9_data

theorem checked9 : CheckTree leSystem7 graph tree9 := by decide +kernel

def tree7 : ProofTree 31 := .split normal7 beta7 tree8 tree9

theorem checked7 : CheckTree geSystem6 graph tree7 := ⟨checked8, checked9⟩

def leaf10_low0 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf10_high0 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf10_low1 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf10_high1 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_low2 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf10_high2 : Dual 31 := { den := 2, massCoeff := 3, terms := 8, row := tab [2, 5, 7, 13, 21, 25, 27, 30], coeff := tab [1, 1, 1, 2, 1, 1, 2, 1] }

def leaf10_low3 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf10_high3 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf10_low4 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [13], coeff := tab [1] }

def leaf10_high4 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf10_high5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low6 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_high6 : Dual 31 := { den := 1, massCoeff := 1, terms := 2, row := tab [20, 30], coeff := tab [1, 1] }

def leaf10_low7 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf10_high7 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf10_low8 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_high8 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf10_low9 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_high9 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf10_low10 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf10_high10 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf10_low11 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf10_high11 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf10_low12 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf10_high12 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf10_low13 : Dual 31 := { den := 1, massCoeff := 0, terms := 2, row := tab [21, 30], coeff := tab [1, 1] }

def leaf10_high13 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low14 : Dual 31 := { den := 2, massCoeff := 0, terms := 3, row := tab [14, 20, 30], coeff := tab [1, 1, 1] }

def leaf10_high14 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf10_low15 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf10_high15 : Dual 31 := { den := 2, massCoeff := 3, terms := 6, row := tab [2, 7, 13, 20, 27, 30], coeff := tab [1, 3, 1, 1, 1, 1] }

def leaf10_low16 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf10_high16 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf10_data : Leaf 31 := {
  den := 38995455
  productCount := 79
  products := tab [⟨0, 15, 2707528⟩, ⟨0, 27, 803144⟩, ⟨1, 35, 542316⟩, ⟨2, 14, 78258⟩, ⟨2, 21, 509226⟩, ⟨2, 26, 2706658⟩, ⟨2, 33, 824260⟩, ⟨2, 39, 2205314⟩, ⟨2, 40, 215000⟩, ⟨2, 42, 2083230⟩, ⟨3, 25, 545170⟩, ⟨3, 34, 1735514⟩, ⟨3, 35, 2712494⟩, ⟨5, 16, 1190286⟩, ⟨5, 18, 659936⟩, ⟨5, 19, 123330⟩, ⟨5, 20, 3794532⟩, ⟨5, 23, 101458⟩, ⟨5, 30, 246660⟩, ⟨5, 41, 166408⟩, ⟨5, 42, 2011672⟩, ⟨8, 16, 7173026⟩, ⟨9, 28, 579684⟩, ⟨9, 35, 478758⟩, ⟨9, 38, 1737196⟩, ⟨9, 44, 303930⟩, ⟨10, 27, 166512⟩, ⟨10, 33, 2467202⟩, ⟨10, 39, 1452618⟩, ⟨10, 43, 767008⟩, ⟨11, 29, 311714⟩, ⟨12, 19, 69350⟩, ⟨14, 16, 2668102⟩, ⟨14, 35, 2472840⟩, ⟨15, 16, 3523726⟩, ⟨15, 21, 4291038⟩, ⟨15, 27, 3355220⟩, ⟨15, 44, 3745868⟩, ⟨16, 16, 8123918⟩, ⟨16, 20, 2444968⟩, ⟨16, 21, 18647846⟩, ⟨16, 25, 2601158⟩, ⟨16, 27, 12423266⟩, ⟨16, 28, 4581508⟩, ⟨16, 39, 729752⟩, ⟨17, 35, 289738⟩, ⟨17, 36, 174972⟩, ⟨17, 39, 4103874⟩, ⟨18, 19, 233456⟩, ⟨18, 35, 1949646⟩, ⟨18, 39, 563490⟩, ⟨18, 44, 136742⟩, ⟨19, 22, 1815454⟩, ⟨19, 38, 378658⟩, ⟨20, 21, 947904⟩, ⟨21, 21, 18031692⟩, ⟨21, 24, 66944⟩, ⟨21, 27, 35925694⟩, ⟨21, 41, 1423598⟩, ⟨22, 25, 156516⟩, ⟨22, 28, 1421156⟩, ⟨22, 35, 1273138⟩, ⟨23, 28, 145202⟩, ⟨23, 35, 667744⟩, ⟨25, 33, 4510992⟩, ⟨25, 43, 997324⟩, ⟨26, 26, 1391896⟩, ⟨27, 27, 16734238⟩, ⟨27, 28, 1421156⟩, ⟨27, 42, 298738⟩, ⟨28, 28, 413172⟩, ⟨28, 44, 1966326⟩, ⟨30, 32, 155198⟩, ⟨32, 39, 239654⟩, ⟨34, 39, 3101790⟩, ⟨35, 35, 1057050⟩, ⟨36, 38, 76940⟩, ⟨37, 38, 700368⟩, ⟨37, 40, 276158⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 17
  halves := tab [⟨⟨13831, 3⟩, 1045806, leaf10_low0, leaf10_high0⟩, ⟨⟨5767, 13⟩, 1523380, leaf10_low1, leaf10_high1⟩, ⟨⟨9743, 4⟩, 1861110, leaf10_low2, leaf10_high2⟩, ⟨⟨2544, 12⟩, 6619624, leaf10_low3, leaf10_high3⟩, ⟨⟨9230, 4⟩, 8567905, leaf10_low4, leaf10_high4⟩, ⟨⟨9231, 4⟩, 495162, leaf10_low5, leaf10_high5⟩, ⟨⟨7105, 1⟩, 362443, leaf10_low6, leaf10_high6⟩, ⟨⟨2544, 3⟩, 910754, leaf10_low7, leaf10_high7⟩, ⟨⟨6625, 4⟩, 868598, leaf10_low8, leaf10_high8⟩, ⟨⟨2424, 7⟩, 1005836, leaf10_low9, leaf10_high9⟩, ⟨⟨2424, 13⟩, 2230502, leaf10_low10, leaf10_high10⟩, ⟨⟨4739, 6⟩, 8575643, leaf10_low11, leaf10_high11⟩, ⟨⟨4801, 1⟩, 2708060, leaf10_low12, leaf10_high12⟩, ⟨⟨11324, 1⟩, 26818, leaf10_low13, leaf10_high13⟩, ⟨⟨11292, 1⟩, 123382, leaf10_low14, leaf10_high14⟩, ⟨⟨9532, 6⟩, 1957934, leaf10_low15, leaf10_high15⟩, ⟨⟨4743, 6⟩, 112498, leaf10_low16, leaf10_high16⟩] }

def tree10 : ProofTree 31 := .leaf leaf10_data

theorem checked10 : CheckTree leSystem6 graph tree10 := by decide +kernel

def tree6 : ProofTree 30 := .split normal6 beta6 tree7 tree10

theorem checked6 : CheckTree leSystem2 graph tree6 := ⟨checked7, checked10⟩

def tree2 : ProofTree 29 := .split normal2 beta2 tree3 tree6

theorem checked2 : CheckTree geSystem1 graph tree2 := ⟨checked3, checked6⟩

def leaf11_low0 : Dual 29 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf11_high0 : Dual 29 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf11_low1 : Dual 29 := { den := 1, massCoeff := -1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf11_high1 : Dual 29 := { den := 1, massCoeff := 1, terms := 1, row := tab [13], coeff := tab [1] }

def leaf11_data : Leaf 29 := {
  den := 2
  productCount := 7
  products := tab [⟨0, 15, 2⟩, ⟨7, 28, 2⟩, ⟨9, 14, 2⟩, ⟨12, 30, 2⟩, ⟨16, 16, 2⟩, ⟨16, 27, 4⟩, ⟨27, 27, 2⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 2
  halves := tab [⟨⟨13959, 3⟩, 1, leaf11_low0, leaf11_high0⟩, ⟨⟨7137, 4⟩, 1, leaf11_low1, leaf11_high1⟩] }

def tree11 : ProofTree 29 := .leaf leaf11_data

theorem checked11 : CheckTree leSystem1 graph tree11 := by decide +kernel

def tree1 : ProofTree 28 := .split normal1 beta1 tree2 tree11

theorem checked1 : CheckTree geSystem0 graph tree1 := ⟨checked2, checked11⟩

def normal12 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta12 : ℤ := 20

def geSystem12 : LinearSystem 29 := leSystem0.append normal12 beta12

def leSystem12 : LinearSystem 29 := leSystem0.append (fun i => -normal12 i) (-beta12)

def normal13 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta13 : ℤ := 20

def geSystem13 : LinearSystem 30 := geSystem12.append normal13 beta13

def leSystem13 : LinearSystem 30 := geSystem12.append (fun i => -normal13 i) (-beta13)

def normal14 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta14 : ℤ := 20

def geSystem14 : LinearSystem 31 := geSystem13.append normal14 beta14

def leSystem14 : LinearSystem 31 := geSystem13.append (fun i => -normal14 i) (-beta14)

def normal15 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta15 : ℤ := 20

def geSystem15 : LinearSystem 32 := geSystem14.append normal15 beta15

def leSystem15 : LinearSystem 32 := geSystem14.append (fun i => -normal15 i) (-beta15)

def normal16 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta16 : ℤ := 20

def geSystem16 : LinearSystem 33 := geSystem15.append normal16 beta16

def leSystem16 : LinearSystem 33 := geSystem15.append (fun i => -normal16 i) (-beta16)

def leaf17_low0 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf17_high0 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf17_low1 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf17_high1 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf17_low2 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf17_high2 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf17_low3 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf17_high3 : Dual 33 := { den := 1, massCoeff := 0, terms := 2, row := tab [21, 32], coeff := tab [1, 1] }

def leaf17_low4 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf17_high4 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf17_low5 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf17_high5 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf17_low6 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [14], coeff := tab [1] }

def leaf17_high6 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf17_low7 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf17_high7 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf17_low8 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf17_high8 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf17_low9 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf17_high9 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [14], coeff := tab [1] }

def leaf17_data : Leaf 33 := {
  den := 563
  productCount := 65
  products := tab [⟨1, 23, 32⟩, ⟨1, 37, 24⟩, ⟨1, 46, 14⟩, ⟨2, 22, 32⟩, ⟨4, 25, 60⟩, ⟨4, 29, 14⟩, ⟨4, 36, 94⟩, ⟨4, 44, 60⟩, ⟨7, 22, 42⟩, ⟨10, 15, 44⟩, ⟨10, 27, 254⟩, ⟨10, 33, 142⟩, ⟨10, 39, 136⟩, ⟨10, 46, 142⟩, ⟨11, 22, 32⟩, ⟨11, 23, 36⟩, ⟨12, 33, 34⟩, ⟨12, 35, 32⟩, ⟨13, 46, 154⟩, ⟨14, 15, 120⟩, ⟨14, 17, 32⟩, ⟨14, 23, 54⟩, ⟨14, 27, 184⟩, ⟨14, 28, 14⟩, ⟨15, 30, 72⟩, ⟨15, 33, 48⟩, ⟨15, 45, 38⟩, ⟨15, 46, 120⟩, ⟨16, 22, 40⟩, ⟨16, 28, 2⟩, ⟨17, 17, 174⟩, ⟨17, 18, 32⟩, ⟨17, 28, 186⟩, ⟨17, 38, 8⟩, ⟨18, 22, 32⟩, ⟨19, 38, 8⟩, ⟨20, 20, 114⟩, ⟨20, 26, 20⟩, ⟨20, 28, 202⟩, ⟨20, 34, 6⟩, ⟨20, 40, 42⟩, ⟨20, 45, 86⟩, ⟨20, 46, 42⟩, ⟨21, 22, 74⟩, ⟨22, 39, 34⟩, ⟨22, 43, 14⟩, ⟨25, 26, 34⟩, ⟨25, 28, 34⟩, ⟨25, 29, 38⟩, ⟨25, 34, 38⟩, ⟨25, 35, 2⟩, ⟨27, 27, 60⟩, ⟨27, 30, 56⟩, ⟨27, 34, 64⟩, ⟨27, 38, 158⟩, ⟨27, 46, 134⟩, ⟨28, 28, 218⟩, ⟨28, 33, 14⟩, ⟨28, 39, 42⟩, ⟨28, 42, 164⟩, ⟨28, 44, 16⟩, ⟨28, 45, 18⟩, ⟨35, 38, 8⟩, ⟨38, 44, 108⟩, ⟨42, 44, 124⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 3⟩, 37, leaf17_low0, leaf17_high0⟩, ⟨⟨9246, 0⟩, 67, leaf17_low1, leaf17_high1⟩, ⟨⟨13831, 7⟩, 77, leaf17_low2, leaf17_high2⟩, ⟨⟨11576, 2⟩, 59, leaf17_low3, leaf17_high3⟩, ⟨⟨11576, 6⟩, 57, leaf17_low4, leaf17_high4⟩, ⟨⟨9246, 5⟩, 30, leaf17_low5, leaf17_high5⟩, ⟨⟨9244, 5⟩, 19, leaf17_low6, leaf17_high6⟩, ⟨⟨2544, 3⟩, 107, leaf17_low7, leaf17_high7⟩, ⟨⟨7136, 0⟩, 27, leaf17_low8, leaf17_high8⟩, ⟨⟨7107, 5⟩, 83, leaf17_low9, leaf17_high9⟩] }

def tree17 : ProofTree 33 := .leaf leaf17_data

theorem checked17 : CheckTree geSystem16 graph tree17 := by decide +kernel

def normal18 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1]

def beta18 : ℤ := 20

def geSystem18 : LinearSystem 34 := leSystem16.append normal18 beta18

def leSystem18 : LinearSystem 34 := leSystem16.append (fun i => -normal18 i) (-beta18)

def normal19 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]

def beta19 : ℤ := 20

def geSystem19 : LinearSystem 35 := geSystem18.append normal19 beta19

def leSystem19 : LinearSystem 35 := geSystem18.append (fun i => -normal19 i) (-beta19)

def leaf20_low0 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf20_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_high1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf20_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf20_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf20_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf20_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf20_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf20_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf20_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf20_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf20_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf20_low8 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf20_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf20_high9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_low10 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf20_high10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf20_low11 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf20_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_low12 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf20_high12 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf20_data : Leaf 35 := {
  den := 11164
  productCount := 65
  products := tab [⟨4, 15, 970⟩, ⟨4, 25, 184⟩, ⟨4, 36, 2566⟩, ⟨7, 48, 198⟩, ⟨10, 27, 1634⟩, ⟨10, 33, 552⟩, ⟨10, 41, 186⟩, ⟨11, 23, 1280⟩, ⟨11, 47, 1302⟩, ⟨12, 30, 680⟩, ⟨12, 34, 1104⟩, ⟨13, 41, 2⟩, ⟨13, 44, 1376⟩, ⟨14, 15, 372⟩, ⟨14, 38, 838⟩, ⟨14, 48, 86⟩, ⟨15, 21, 1174⟩, ⟨15, 27, 1868⟩, ⟨15, 29, 66⟩, ⟨15, 30, 372⟩, ⟨15, 36, 524⟩, ⟨15, 47, 732⟩, ⟨15, 48, 636⟩, ⟨16, 28, 2658⟩, ⟨17, 17, 1522⟩, ⟨17, 21, 88⟩, ⟨17, 43, 4396⟩, ⟨17, 44, 2560⟩, ⟨20, 20, 2030⟩, ⟨20, 28, 2292⟩, ⟨20, 40, 1622⟩, ⟨20, 44, 2560⟩, ⟨20, 48, 478⟩, ⟨21, 22, 358⟩, ⟨21, 46, 266⟩, ⟨22, 22, 466⟩, ⟨22, 25, 220⟩, ⟨22, 28, 2492⟩, ⟨22, 29, 1046⟩, ⟨22, 43, 2116⟩, ⟨22, 44, 1098⟩, ⟨22, 48, 52⟩, ⟨25, 25, 1682⟩, ⟨25, 27, 1278⟩, ⟨25, 30, 124⟩, ⟨25, 34, 578⟩, ⟨25, 40, 780⟩, ⟨25, 46, 2376⟩, ⟨27, 27, 1462⟩, ⟨27, 38, 4472⟩, ⟨27, 41, 2474⟩, ⟨27, 44, 1462⟩, ⟨28, 28, 266⟩, ⟨28, 41, 18⟩, ⟨28, 42, 340⟩, ⟨28, 44, 2376⟩, ⟨29, 46, 266⟩, ⟨29, 48, 1440⟩, ⟨35, 38, 88⟩, ⟨35, 48, 86⟩, ⟨36, 46, 1192⟩, ⟨38, 43, 834⟩, ⟨40, 48, 1260⟩, ⟨41, 42, 834⟩, ⟨42, 47, 640⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨12807, 7⟩, 1605, leaf20_low0, leaf20_high0⟩, ⟨⟨13831, 3⟩, 765, leaf20_low1, leaf20_high1⟩, ⟨⟨4743, 13⟩, 44, leaf20_low2, leaf20_high2⟩, ⟨⟨11576, 6⟩, 1015, leaf20_low3, leaf20_high3⟩, ⟨⟨9246, 5⟩, 2430, leaf20_low4, leaf20_high4⟩, ⟨⟨4803, 2⟩, 1739, leaf20_low5, leaf20_high5⟩, ⟨⟨9246, 0⟩, 87, leaf20_low6, leaf20_high6⟩, ⟨⟨3448, 13⟩, 276, leaf20_low7, leaf20_high7⟩, ⟨⟨2424, 7⟩, 108, leaf20_low8, leaf20_high8⟩, ⟨⟨2544, 3⟩, 1011, leaf20_low9, leaf20_high9⟩, ⟨⟨6640, 3⟩, 841, leaf20_low10, leaf20_high10⟩, ⟨⟨7105, 5⟩, 427, leaf20_low11, leaf20_high11⟩, ⟨⟨7136, 0⟩, 816, leaf20_low12, leaf20_high12⟩] }

def tree20 : ProofTree 35 := .leaf leaf20_data

theorem checked20 : CheckTree geSystem19 graph tree20 := by decide +kernel

def normal21 : IVec := tab [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta21 : ℤ := 20

def geSystem21 : LinearSystem 36 := leSystem19.append normal21 beta21

def leSystem21 : LinearSystem 36 := leSystem19.append (fun i => -normal21 i) (-beta21)

def leaf22_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf22_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 6, row := tab [7, 11, 13, 15, 33, 35], coeff := tab [1, 1, 1, 2, 1, 2] }

def leaf22_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf22_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf22_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf22_low3 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf22_high3 : Dual 36 := { den := 2, massCoeff := 2, terms := 4, row := tab [7, 24, 34, 35], coeff := tab [1, 1, 1, 1] }

def leaf22_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 3, row := tab [23, 34, 35], coeff := tab [1, 1, 1] }

def leaf22_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf22_low5 : Dual 36 := { den := 2, massCoeff := 0, terms := 4, row := tab [7, 24, 34, 35], coeff := tab [1, 1, 1, 1] }

def leaf22_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf22_low6 : Dual 36 := { den := 2, massCoeff := 0, terms := 8, row := tab [0, 12, 13, 15, 19, 30, 34, 35], coeff := tab [1, 1, 1, 2, 1, 1, 1, 2] }

def leaf22_high6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf22_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf22_high7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf22_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf22_high8 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 27, 35], coeff := tab [1, 1, 1] }

def leaf22_data : Leaf 36 := {
  den := 72
  productCount := 56
  products := tab [⟨0, 49, 16⟩, ⟨2, 33, 18⟩, ⟨2, 49, 20⟩, ⟨5, 44, 6⟩, ⟨10, 43, 6⟩, ⟨10, 45, 18⟩, ⟨11, 38, 24⟩, ⟨11, 43, 18⟩, ⟨11, 44, 6⟩, ⟨11, 47, 18⟩, ⟨12, 43, 12⟩, ⟨14, 36, 18⟩, ⟨14, 49, 10⟩, ⟨15, 44, 6⟩, ⟨16, 47, 12⟩, ⟨17, 36, 34⟩, ⟨17, 40, 2⟩, ⟨17, 43, 10⟩, ⟨17, 44, 6⟩, ⟨17, 47, 6⟩, ⟨18, 49, 10⟩, ⟨19, 47, 6⟩, ⟨20, 49, 12⟩, ⟨21, 21, 18⟩, ⟨21, 27, 36⟩, ⟨21, 36, 12⟩, ⟨21, 40, 6⟩, ⟨21, 44, 30⟩, ⟨22, 29, 4⟩, ⟨23, 44, 6⟩, ⟨24, 47, 6⟩, ⟨25, 25, 18⟩, ⟨25, 29, 36⟩, ⟨25, 36, 12⟩, ⟨25, 47, 12⟩, ⟨25, 49, 20⟩, ⟨26, 43, 6⟩, ⟨26, 49, 8⟩, ⟨27, 27, 18⟩, ⟨27, 36, 6⟩, ⟨27, 44, 18⟩, ⟨27, 47, 18⟩, ⟨28, 47, 6⟩, ⟨28, 49, 20⟩, ⟨29, 29, 14⟩, ⟨29, 43, 2⟩, ⟨29, 44, 36⟩, ⟨30, 47, 6⟩, ⟨33, 44, 6⟩, ⟨36, 47, 6⟩, ⟨41, 48, 36⟩, ⟨43, 45, 6⟩, ⟨43, 49, 6⟩, ⟨44, 49, 30⟩, ⟨45, 48, 18⟩, ⟨48, 49, 8⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨9735, 3⟩, 9, leaf22_low0, leaf22_high0⟩, ⟨⟨9741, 1⟩, 9, leaf22_low1, leaf22_high1⟩, ⟨⟨11576, 2⟩, 9, leaf22_low2, leaf22_high2⟩, ⟨⟨11576, 6⟩, 3, leaf22_low3, leaf22_high3⟩, ⟨⟨12807, 7⟩, 3, leaf22_low4, leaf22_high4⟩, ⟨⟨4743, 13⟩, 15, leaf22_low5, leaf22_high5⟩, ⟨⟨9276, 1⟩, 3, leaf22_low6, leaf22_high6⟩, ⟨⟨9246, 5⟩, 15, leaf22_low7, leaf22_high7⟩, ⟨⟨4803, 5⟩, 6, leaf22_low8, leaf22_high8⟩] }

def tree22 : ProofTree 36 := .leaf leaf22_data

theorem checked22 : CheckTree geSystem21 graph tree22 := by decide +kernel

def normal23 : IVec := tab [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta23 : ℤ := 20

def geSystem23 : LinearSystem 37 := leSystem21.append normal23 beta23

def leSystem23 : LinearSystem 37 := leSystem21.append (fun i => -normal23 i) (-beta23)

def leaf24_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf24_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf24_low1 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf24_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf24_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf24_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf24_low3 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf24_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf24_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 3, row := tab [23, 34, 36], coeff := tab [1, 1, 1] }

def leaf24_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf24_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf24_high5 : Dual 37 := { den := 2, massCoeff := 0, terms := 8, row := tab [3, 13, 15, 23, 24, 31, 33, 36], coeff := tab [1, 3, 1, 1, 1, 2, 1, 3] }

def leaf24_low6 : Dual 37 := { den := 4, massCoeff := -1, terms := 10, row := tab [3, 12, 19, 22, 24, 27, 30, 33, 34, 36], coeff := tab [4, 1, 1, 1, 1, 1, 1, 1, 2, 3] }

def leaf24_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf24_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_high7 : Dual 37 := { den := 3, massCoeff := 2, terms := 9, row := tab [11, 12, 13, 19, 22, 24, 31, 33, 36], coeff := tab [2, 2, 1, 1, 1, 1, 1, 1, 1] }

def leaf24_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf24_high8 : Dual 37 := { den := 2, massCoeff := 2, terms := 6, row := tab [0, 11, 13, 19, 31, 36], coeff := tab [1, 1, 3, 1, 1, 1] }

def leaf24_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf24_high9 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf24_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf24_high10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf24_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf24_high11 : Dual 37 := { den := 3, massCoeff := 3, terms := 9, row := tab [11, 13, 24, 30, 32, 33, 34, 35, 36], coeff := tab [1, 4, 1, 1, 1, 1, 1, 1, 3] }

def leaf24_data : Leaf 37 := {
  den := 188069
  productCount := 81
  products := tab [⟨1, 45, 6134⟩, ⟨2, 38, 3626⟩, ⟨3, 50, 9095⟩, ⟨4, 21, 3984⟩, ⟨4, 36, 33336⟩, ⟨4, 45, 2892⟩, ⟨4, 50, 16485⟩, ⟨5, 22, 33400⟩, ⟨6, 40, 26506⟩, ⟨10, 28, 26944⟩, ⟨10, 38, 13134⟩, ⟨10, 45, 26820⟩, ⟨11, 38, 42352⟩, ⟨12, 27, 2892⟩, ⟨12, 30, 19632⟩, ⟨12, 34, 6134⟩, ⟨12, 35, 16246⟩, ⟨13, 40, 28082⟩, ⟨14, 22, 928⟩, ⟨14, 23, 2182⟩, ⟨14, 47, 53708⟩, ⟨15, 15, 3126⟩, ⟨15, 18, 1660⟩, ⟨15, 21, 53708⟩, ⟨15, 33, 522⟩, ⟨15, 35, 5916⟩, ⟨16, 50, 34531⟩, ⟨17, 17, 49174⟩, ⟨17, 21, 10990⟩, ⟨17, 25, 2892⟩, ⟨17, 29, 5792⟩, ⟨17, 30, 8098⟩, ⟨17, 40, 27376⟩, ⟨17, 49, 28444⟩, ⟨18, 48, 7922⟩, ⟨18, 50, 8098⟩, ⟨19, 20, 22170⟩, ⟨19, 38, 22346⟩, ⟨20, 23, 16760⟩, ⟨20, 28, 28536⟩, ⟨20, 45, 16760⟩, ⟨21, 27, 37152⟩, ⟨22, 22, 25728⟩, ⟨22, 26, 23182⟩, ⟨22, 27, 18586⟩, ⟨22, 29, 8808⟩, ⟨22, 33, 9026⟩, ⟨22, 41, 17382⟩, ⟨22, 43, 49206⟩, ⟨22, 45, 14156⟩, ⟨22, 47, 10990⟩, ⟨23, 40, 928⟩, ⟨23, 50, 5206⟩, ⟨24, 46, 4502⟩, ⟨25, 25, 10034⟩, ⟨25, 26, 21676⟩, ⟨25, 30, 1444⟩, ⟨25, 33, 21676⟩, ⟨25, 35, 9330⟩, ⟨26, 46, 10636⟩, ⟨27, 27, 45139⟩, ⟨27, 28, 15075⟩, ⟨27, 34, 4049⟩, ⟨27, 38, 38542⟩, ⟨27, 40, 31190⟩, ⟨27, 42, 98040⟩, ⟨27, 43, 40055⟩, ⟨28, 28, 14416⟩, ⟨29, 46, 5992⟩, ⟨31, 46, 4502⟩, ⟨33, 40, 22046⟩, ⟨33, 48, 22222⟩, ⟨35, 38, 10990⟩, ⟨40, 46, 1490⟩, ⟨41, 50, 1527⟩, ⟨42, 48, 62876⟩, ⟨42, 50, 73799⟩, ⟨44, 47, 33336⟩, ⟨46, 49, 14416⟩, ⟨47, 48, 3966⟩, ⟨47, 49, 3626⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 39030, leaf24_low0, leaf24_high0⟩, ⟨⟨13831, 3⟩, 10435, leaf24_low1, leaf24_high1⟩, ⟨⟨9246, 0⟩, 25762, leaf24_low2, leaf24_high2⟩, ⟨⟨13831, 7⟩, 19138, leaf24_low3, leaf24_high3⟩, ⟨⟨12807, 7⟩, 17098, leaf24_low4, leaf24_high4⟩, ⟨⟨8254, 0⟩, 7296, leaf24_low5, leaf24_high5⟩, ⟨⟨2544, 3⟩, 14409, leaf24_low6, leaf24_high6⟩, ⟨⟨6640, 3⟩, 3067, leaf24_low7, leaf24_high7⟩, ⟨⟨6640, 0⟩, 36140, leaf24_low8, leaf24_high8⟩, ⟨⟨3448, 7⟩, 8036, leaf24_low9, leaf24_high9⟩, ⟨⟨4743, 6⟩, 6567, leaf24_low10, leaf24_high10⟩, ⟨⟨7105, 5⟩, 1091, leaf24_low11, leaf24_high11⟩] }

def tree24 : ProofTree 37 := .leaf leaf24_data

theorem checked24 : CheckTree geSystem23 graph tree24 := by decide +kernel

def normal25 : IVec := tab [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta25 : ℤ := 20

def geSystem25 : LinearSystem 38 := leSystem23.append normal25 beta25

def leSystem25 : LinearSystem 38 := leSystem23.append (fun i => -normal25 i) (-beta25)

def leaf26_low0 : Dual 38 := { den := 4, massCoeff := 0, terms := 7, row := tab [12, 13, 15, 24, 33, 34, 37], coeff := tab [4, 1, 1, 1, 1, 2, 3] }

def leaf26_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf26_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf26_high1 : Dual 38 := { den := 2, massCoeff := 1, terms := 4, row := tab [2, 33, 34, 37], coeff := tab [1, 1, 1, 1] }

def leaf26_low2 : Dual 38 := { den := 4, massCoeff := 0, terms := 7, row := tab [12, 13, 15, 24, 33, 34, 37], coeff := tab [4, 1, 1, 1, 1, 2, 3] }

def leaf26_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf26_low3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf26_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf26_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf26_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf26_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf26_high5 : Dual 38 := { den := 2, massCoeff := 0, terms := 5, row := tab [11, 23, 30, 34, 37], coeff := tab [1, 2, 1, 1, 1] }

def leaf26_low6 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf26_high6 : Dual 38 := { den := 2, massCoeff := 2, terms := 5, row := tab [11, 24, 30, 34, 37], coeff := tab [1, 2, 1, 1, 1] }

def leaf26_low7 : Dual 38 := { den := 2, massCoeff := -2, terms := 5, row := tab [11, 23, 30, 34, 37], coeff := tab [1, 2, 1, 1, 1] }

def leaf26_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf26_low8 : Dual 38 := { den := 2, massCoeff := 0, terms := 5, row := tab [11, 24, 30, 34, 37], coeff := tab [1, 2, 1, 1, 1] }

def leaf26_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf26_low9 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf26_high9 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf26_data : Leaf 38 := {
  den := 7332248189109487741303631317098176743978015227264533989149410679854082426698853518045715895464415993267082632673935124153036495906883132644100
  productCount := 86
  products := tab [⟨0, 47, 491545282525016929963993747855341319122301349518863735755594347376135176339764801555853672709439520244128460206538946041062206307716706488000⟩, ⟨0, 48, 2602248251084945229437078940020535201964445035814026353347727207838516599864134118188000567249172686330693988184582485739304616900455702580000⟩, ⟨0, 51, 4005633708401705341082753421323768684054653947366911166114462261071132778054925184374900181483661022801072844945325828495388556865043140150000⟩, ⟨1, 44, 125490268745689937498957654047013584527351994895504535636055362115382513438004339109511950265877693330459038434961959940800925937972500658000⟩, ⟨2, 17, 1661438617200399263615294561809104257408746522067774044882630238140525647481296835471408168057810445348002268312309895296864827358274028386000⟩, ⟨2, 38, 668378976567180050006596033790148349232852617321965168131161338784806028326847989235754319365567819307010501503063671187126875311615245001200⟩, ⟨2, 51, 1631736182331962511005232617218248892452475794898482386782118711436722335137518848710099029613247810097500618262699010906541519638549943527000⟩, ⟨3, 25, 1252209921549070049464172687223389228086425094273278210240203226846234621892984509038977711838844813488857430262096900091231344155306431463000⟩, ⟨3, 39, 284259273037557301003503035865413081354839035839206071437528240035267833827803932180627656034744291163603744661440139263198839565637008332000⟩, ⟨3, 40, 504279032393271609717760665211520495890027175400484919189886452202706307684650959872179088806680846651186350166038923322731172220777684900000⟩, ⟨5, 25, 1147112193855950361927952992264244382151868159923690811102643186283348581007139633792959434233480599921375190961207695429864338398875175148000⟩, ⟨6, 51, 1128033404768949108507113857257770463113999250818930880772453694619592263651511531775612915576790693893576850986800914632694037552324236684000⟩, ⟨10, 38, 1378994965004242832188742398895393708348077065794702200577334447780373111298751482652297440372544586801092801779735980502811747741717472827000⟩, ⟨11, 16, 705536118573514454590015792572308322544505012540220471713343449679854600956213363662335240132377614268394291086141619566246514352154074954000⟩, ⟨11, 30, 744906521276706433207386939603487865582252493319672484016072509494810429084613690804015301820131703238487502195467137850075843523098574623000⟩, ⟨11, 33, 1642416637343589901986357776167313794293982909192363362404692579366126335876600790265292405079807250309047895036782131705202518676184088611904⟩, ⟨11, 38, 426901303847697287744520617072527024089618715452925323111536357361142935324703802372691098285189940845321984975086556559155404405654882218000⟩, ⟨11, 44, 1351665155971856115085506666240387161517135044621860020369464339536452727866667010526184992042838282538801921856995740654108663946580071454000⟩, ⟨12, 15, 424177850553613094521270086820070711336255916630259132852451595910673123935072518147027997179702285720311956362805302609814700071328535282000⟩, ⟨12, 27, 46881183702034329957137084860457212341694342265492651694507346643397376686284047036710255442769434209132030252008989418877949131010917765000⟩, ⟨13, 44, 2954774067715680127507440029085652481738908485354065217545755573219976750311048863083881592294429354900339363405724783851310501349744828926000⟩, ⟨13, 51, 1962621271449104387512666809585796466240637166981025165098307326154481788960306564265449354274103391519357638188507037451900460469078611102000⟩, ⟨14, 32, 25939447397399183509302736104394485885286539376142868130970338496559020213684522251915627186022899210996165795097426692615016193715003084125⟩, ⟨14, 44, 285348551629370375163813065414613678909548033836599266794385494662654895796786758037993453263502891264111233879063852347864227773388279838000⟩, ⟨14, 47, 1740526303947723658555996961198551696837562281959359926539761430579480013901581913285427295385198192078629493132430879194511536796287464788000⟩, ⟨16, 33, 1503590967755957496864126432171093319349781872321976626361352632755910073986634792053139049110197487035467334548148384401841871526318795580000⟩, ⟨16, 41, 601573105872620303407182598073852619151758221156112366262123046417226076394414889418980252837325358158465181531010951501502111584087301014000⟩, ⟨16, 44, 803423792013629178878205029185188643675343083429015132635274200582784064377326564386992390402831244214627342271982140794243253341788379212700⟩, ⟨16, 51, 962445334830421007909626702860712975292154671415149944867479279527638088676615299906747893400438152154690068752766511833405784544893875287000⟩, ⟨17, 45, 139827740281252332878116616394288591375275234904849596663093187414109172133202859719503865578052720101230026820771507892491275215067605024000⟩, ⟨17, 49, 391876583653910590437773731002347826145088347330908477567926951576707860930975173486042742823442055403253842747875985814733371695392526668000⟩, ⟨18, 51, 88458383617940379152367507573162965271003962698267367996231288385048454991438906982403961878340825191386388448696854565700537797333737059000⟩, ⟨19, 51, 348461804245457546390316359865766717318383926985649935446540151209220580454724354370288346197978907420590076740477114223168851204282338460800⟩, ⟨20, 33, 1078267225146789589014152951790515883858969872106330988973668972798139663784533081844335875183696986810036695796206756634192830013251108595000⟩, ⟨20, 38, 41115236248587864702595738722479484169575673627979723691706256159031867553653224055372807203266202861541586157462837075397259312654808626800⟩, ⟨21, 33, 167657403910019112925981099211330213648803242309216098895296090282637569673814595042869297665757763193023998431727270086414129056938434568125⟩, ⟨21, 39, 537695922939865741721724271959537254084339642890357053168202927768672312340553830146375489758270230755938298970375102641584157899941219486040⟩, ⟨22, 36, 243826697942931992575171878884696228369059220485802161877181202399959372903295841785227494815885874452055803895009223827969495052877685364000⟩, ⟨22, 38, 89599394676148707193029410250617205827792201185210395825103246619478815239122097228612838508136124362218935210764227435183436791325143036000⟩, ⟨22, 39, 72802155910620119768898837596068873860548887818810432730704458305236096448430886093319698806729044783202477616878640589769615189547167048400⟩, ⟨22, 40, 948573544919343568517345743603125162164044824552282786104108788657384403525134697174947224462301265319598715602537132759310895214454471757000⟩, ⟨23, 49, 24092717845558058724960263106819851074176325729429520454614290301294686901647836658953397430172418982392933838162779666306170572037593226000⟩, ⟨24, 38, 683229323570283948675331461270899610045183637143738817558770249127548496052563234586820095457306181642359615427232826703665820472032747900650⟩, ⟨25, 44, 1931003748239975859410078492290496384376445282413322519184906419988118817739324129776192338306071092409424494914428283254821663519913817377000⟩, ⟨25, 45, 3014548986322707007390752731095854596627518140073576542159086858074040699841213578104140913605985083029576525356314529566399765046525255735500⟩, ⟨26, 47, 1383576794648494088184053373861574165403699383824833991502439420595473659403039623484619070518253368746359901487847135959676692880777103622000⟩, ⟨27, 38, 2551504129834527745432757534273528428472141162566629373175788118782411072545085607587695880471312283806900020089192545002522227796923868690000⟩, ⟨27, 45, 1761263645043946649836172549974273464600970109633735422198243627630590531758756908620930870796137950256811897885396728329898262287963168504000⟩, ⟨27, 47, 679865203461097848847890804814395695785256590722442496803585648106996041531750201369456845244931949899473841527843039511606089534176637954500⟩, ⟨27, 49, 692444429999827102284010080268411039791909298771326931009323621566066604654915263471913489624787571802457983029673174249869897133378466380000⟩, ⟨27, 51, 2695668062866973972535382379476289709647424680265827472434172431995349159461332704610839687959242467025091739490516891585482075033127771487500⟩, ⟨28, 33, 652365183334423575909815846020627905673070995304431831424169649206694022149339062549430276364271811067525960815048398625298619461651171967000⟩, ⟨28, 44, 650106793881992555800676729182789150178494517727857471690970788088844699646522078077191057405928194516668589205075499061603129386216044374000⟩, ⟨28, 47, 547350578985866441452907501499882402008659045498454797513227920250875250792024258031090559346747583973244132982708997457854649636586565856000⟩, ⟨29, 36, 1180683738713824212754820455029428361042307267193210035067550716538826441651582081683459492733233666770756633996686604930602744089188845164000⟩, ⟨29, 38, 1995618729843538407557692252060000651105347298467130013843622208982978974074615966765113368994414117484508282250349630321142204048989513522000⟩, ⟨29, 49, 692444429999827102284010080268411039791909298771326931009323621566066604654915263471913489624787571802457983029673174249869897133378466380000⟩, ⟨30, 33, 1180683738713824212754820455029428361042307267193210035067550716538826441651582081683459492733233666770756633996686604930602744089188845164000⟩, ⟨30, 51, 384068516385618386944088765685383752917385459207397895120144948406194508814681307247411064113050164825670213550267930458274398499958013918600⟩, ⟨31, 44, 1149374577291604902451843038341025579983723560969559302841121737490773738909783371565962349114729977291563440059524175179799059884395235756400⟩, ⟨32, 47, 189025950459925664722698183678880125094408286941842556004610625896227468875117604035669192773044302165341575436729868327188213891061117002000⟩, ⟨32, 51, 13428969104392251291751355443544886465642848224034891437767305888328479329184661092566820423533222546352105368890487078960643304194336151000⟩, ⟨33, 39, 913598939645139293950649721453178314375076070551434435385996842128008430784850393946063495523055721731698823403048025109865618273208287538000⟩, ⟨33, 40, 142751129984035152669484319989257678075488400767351430044655644540355481152359423932666059227859353298036716540807549373871900327418022872400⟩, ⟨33, 45, 508803171419947305448066225578473913969635349811760645106782087783806175922119203923572616195727153131675308251791242783519987198322208368000⟩, ⟨34, 43, 217896497206483483069724816409376166723357953352839546063029688410916781983204307772406655312010089459383344172784723480312369809512854040000⟩, ⟨34, 45, 71783943939842215995907245461858120379981770506659237867337962384883144050550733840266276445795771429591254153705512749353256935147905970800⟩, ⟨35, 49, 266805744658963030381399571359486140534375833583183786489980624536035636483612228876846451056235534741674848178144960266897309421068603151000⟩, ⟨36, 37, 186609980004195186561092006078697976930841869700692701379112170053718338419550157960758870445365162510496276515313831052704421906853214128000⟩, ⟨36, 45, 554651111385470364238276463024346546900149078124068412778337471616460033695807791915499708489326051517782713630963918357219485254048725233000⟩, ⟨36, 48, 933936036797532166931588120925148506332372564085841097935629260014656835045553122956121978147935088463844074392423997478018191984661742327200⟩, ⟨37, 44, 164768924292093690006657080273606921578449328771304510674628067753423589072692695652617616882003135063106731043015863935112612226743989628000⟩, ⟨38, 38, 1264433362386418975199045481834347809929314466351628135233204472999614389409372875158684477307249568614381806947960004820422857399212422446300⟩, ⟨38, 45, 632927109581515270045492170904924330233286432232401457007120432904087292686273070617790779324294911248388073760854430853005618679756958830000⟩, ⟨38, 47, 94949574358249673162109583668459815959955332622888426654947541201793017875702769221400511598909720277373015514716335979874246326346716325200⟩, ⟨39, 45, 24911269980741231728073295828455859604442792062252720470059849428178991099891817519393490208094471722451583911939544547381125404609651886000⟩, ⟨41, 41, 1269605382414448090581496603101530917209514593035803414131144191863796124928580428716579100283408049435925086647560492509414698641105869073200⟩, ⟨41, 47, 523203433468211068920636226255739767564935330907473971333153145795921436859469921522055638732350658524508258020511177992953063648640839426800⟩, ⟨41, 50, 708468011493420307380195490093791810069851683139479872149870510183085013084971445160585760132338276316163808041186371879322972362606432702000⟩, ⟨43, 50, 461698829837965677095115566763675167061651867276713838756941317288078992469059442540843067394998290004417511723233357863156630062645452196000⟩, ⟨44, 44, 3080398913022899488615580148665450110811305646467080482109392781461194258432973798310327577152005356401690631540879420727741410239039261714000⟩, ⟨44, 45, 2373991448626647377103083703177494230316976917942110808220641795785438198831705571353335902973138359968381867399342665621852505553666837418000⟩, ⟨45, 50, 7332217130998169205296240072175508010240995130323050725020949015027349713734824956541483951249139510308249531414205945112511244090107538446⟩, ⟨45, 51, 92943597435188060348825578379689538157984445313954164119983860753867813272694964237849796565129937454611613778489934515510705911001363163400⟩, ⟨47, 47, 46260044990524726847294890045271343913192398298568143375526492208374446143437381429283810417975643598159303037313602177366001540000678476000⟩, ⟨49, 50, 477577361022869258582513721176182514076999682817976484005195912856187529247095878395422326326572305269119701279852494509244027392842253462000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨9231, 9⟩, 2951175829370011414830119303426650049473416407329572570728386508315996766866057663914089345457420097686426965591885612828731849945564825565000, leaf26_low0, leaf26_high0⟩, ⟨⟨13831, 7⟩, 469645280286157243215053285668758029414129099850757497419642485929856386892818853425532958968899132032815983057903387334003988183549371743600, leaf26_low1, leaf26_high1⟩, ⟨⟨9231, 4⟩, 254401585709973652724033112789236956984817674905880322553391043891903087961059601961786308097863576565837654125895621391759993599161104184000, leaf26_low2, leaf26_high2⟩, ⟨⟨9246, 0⟩, 269984739319700028877187134440571031384842843946003805766275254429301636746049756151721308282429555612125467241995955343290142708744269826500, leaf26_low3, leaf26_high3⟩, ⟨⟨9276, 1⟩, 1226294154313282654544318897088586705545532286604552037634165688924434795328472466599272577212399639354689817100633746917771915387892549984000, leaf26_low4, leaf26_high4⟩, ⟨⟨3448, 7⟩, 1152630482053464733084094534672620427573381587424008988213232350232494123355880190937048694161882985900384054126979636402068197600371874705000, leaf26_low5, leaf26_high5⟩, ⟨⟨11576, 6⟩, 245283249304598252984820456416862872505075105912838017085527565616207636779659616228388949384678502136954584085540939621446015333958197224000, leaf26_low6, leaf26_high6⟩, ⟨⟨12807, 7⟩, 72596209217803655497982574972034732774663318122010403218029198168587620928067573827143405457912272379289599320932732129826844000892153846000, leaf26_low7, leaf26_high7⟩, ⟨⟨4743, 13⟩, 607852197388449260542693477486052477532932238783258091193446550468588577304441447174423539999928664067005142500659560216581243033376790752000, leaf26_low8, leaf26_high8⟩, ⟨⟨7136, 0⟩, 82384462146046845003328540136803460789224664385652255337314033876711794536346347826308808441001567531553365521507931967556306113371994814000, leaf26_low9, leaf26_high9⟩] }

def tree26 : ProofTree 38 := .leaf leaf26_data

theorem checked26 : CheckTree geSystem25 graph tree26 := by decide +kernel

def normal27 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]

def beta27 : ℤ := 20

def geSystem27 : LinearSystem 39 := leSystem25.append normal27 beta27

def leSystem27 : LinearSystem 39 := leSystem25.append (fun i => -normal27 i) (-beta27)

def leaf28_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf28_high0 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf28_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf28_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf28_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf28_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf28_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf28_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf28_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf28_high4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf28_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf28_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf28_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf28_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf28_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf28_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 26, 34], coeff := tab [1, 1, 1] }

def leaf28_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf28_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 26, 34], coeff := tab [1, 1, 1] }

def leaf28_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf28_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf28_low10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf28_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf28_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf28_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf28_data : Leaf 39 := {
  den := 96941562443214942956385316790809472278727192877299256724388105731595467350176666980914432283302526328852020920
  productCount := 82
  products := tab [⟨5, 48, 3743738836180512384811054136490020749359448192038432657932577708104134192549707119408917619335694495138952000⟩, ⟨6, 40, 6415897356604767115826671005737113467792317936793292595633013109576967648235133076143905990532826275660756800⟩, ⟨6, 47, 894697447354789118953691369181928834218313339550591980073391120091322496766204515734172699799718453740243200⟩, ⟨9, 38, 1069800596216477410664663313426285768798903500412988429533592165535474254220071773640522196337752619523658400⟩, ⟨9, 41, 9085370726511091606564080006195976041498809489628648689412468874174524045312067907554242403499321923421217600⟩, ⟨10, 33, 19912904371060865719870644091726745040529960708550346503870277363611473727368880767952014759358207427652912800⟩, ⟨10, 44, 9115034978389909649721845841037215369455408534048886925056280139172885852187440862528169860374413667932998800⟩, ⟨10, 45, 3382424506642160608137429144247379211921268889783560668853038231624316590245491199745033709562598398515076400⟩, ⟨12, 30, 274682254552621163644777059872780559230622402758627212012616891331153188631834035106773275752958887886965600⟩, ⟨12, 47, 4264859533170193022075827002060947311624747836881039842917759288171410827890390801230909256904285345950014400⟩, ⟨13, 44, 11274748355473868693791430480824597373070896299278535562843460772081055300818303999150112365208661328383588000⟩, ⟨14, 38, 3257644682945216606783215684380545723207440788447671737722754871300889891264102855090407960066217956936127600⟩, ⟨14, 47, 4211517112984077417135425244251450614708704496437578233474254336884418434588493756450213689549659554784091760⟩, ⟨15, 15, 4327267054778565802807223401070200843019937389574340425937605935995406679090925931574638167275125885042428320⟩, ⟨15, 21, 6390453060288864486519046528548491692315975697132270093413936194264446046293974079112712610546658233273942400⟩, ⟨15, 27, 28236430222115326102363373698680502651899530402259101700791480329200796736884521773695720967374218865259557200⟩, ⟨15, 36, 12919677994415143749520893555012196774471818451151743173896261778398129856146304205755593092515012456239282400⟩, ⟨15, 38, 4327267054778565802807223401070200843019937389574340425937605935995406679090925931574638167275125885042428320⟩, ⟨15, 40, 7443611641553253109355635315421168528322361435564091761489379758214320954156407569539912567576142468920720320⟩, ⟨15, 45, 1069800596216477410664663313426285768798903500412988429533592165535474254220071773640522196337752619523658400⟩, ⟨16, 28, 26730295290328858427550926534538748150426460091154409177638604835863518134804908832579671802056858695292117280⟩, ⟨16, 40, 11064224008587427162164619538236586218801937654686197761877504035672902815948252679663906947601030722666882000⟩, ⟨16, 52, 21315605493072699905681672153950827817380389849436504987626633603035916258082298982383677188418381942693177600⟩, ⟨17, 17, 1067480761729269035962638188643209586147629814757380614757289129980518263343531167625955592742691604668978240⟩, ⟨17, 21, 3257644682945216606783215684380545723207440788447671737722754871300889891264102855090407960066217956936127600⟩, ⟨17, 27, 13878626408943075506245389473881574019772376024875938166718720377857608497951196644214954563285864737685329600⟩, ⟨17, 43, 29863078724042193658156313585332374639091963353906569859607432600120392100950686562007483930054575974722461600⟩, ⟨17, 44, 19293118108997541055099100117136162315109213728939803828767210207323110424497700915058510225758082625923259712⟩, ⟨17, 52, 534967370245932528367483046262573999494674251993353963257675931806328692893999527683812228087141999581235072⟩, ⟨18, 40, 5395640620524646818436357238286599462988428932748025856915593993054829083403063976025356555788891280555419200⟩, ⟨20, 20, 6172172303017111691508820053773793962342301752336052527831759018145399062008541778590184715738458131718818400⟩, ⟨20, 27, 6455912246565831088173531000031702874823693758050398340209469471542442932811710049193252560462629124267785600⟩, ⟨20, 28, 6390453060288864486519046528548491692315975697132270093413936194264446046293974079112712610546658233273942400⟩, ⟨20, 47, 3195226530144432243259523264274245846157987848566135046706968097132223023146987039556356305273329116636971200⟩, ⟨21, 27, 25561948941186695407881750396014120540370523734359856712110724967358850849975380657472479446905776996119498400⟩, ⟨21, 34, 4987800198409221747253410603656972088909964412232273962986304662546145863530731193039658762386547707000970000⟩, ⟨21, 38, 11787638868899346642214883788971912390826278248579049337466928007203173894894744494797725319861290628027704160⟩, ⟨21, 40, 6390453060288864486519046528548491692315975697132270093413936194264446046293974079112712610546658233273942400⟩, ⟨21, 52, 12780906120577728973038093057096983384631951394264540186827872388528892092587948158225425221093316466547884800⟩, ⟨22, 22, 29351701818180917807361245074026203342003541179115777972787961281053181013545964296582656979668210801572093700⟩, ⟨22, 25, 1129664107072721601164345267593299464952346114646160068044121506484237773829562109429409316591780436008918720⟩, ⟨22, 38, 8061043361039511821451830343772455604024560061954487421415395943934436212699072455449367748047047648084228000⟩, ⟨22, 44, 580615783575301022554528755299949325798860527986798837367986602634114225072080325704736325393978966611370400⟩, ⟨23, 47, 1069800596216477410664663313426285768798903500412988429533592165535474254220071773640522196337752619523658400⟩, ⟨25, 25, 19363666177120843938487696700599502254436514001920394012847696264897478582210154290045587913064770960997387200⟩, ⟨25, 27, 2373216262236108025756098304005736929576461388869118324766350833843634717165251401219708966383081860030391600⟩, ⟨25, 34, 20637360334445074521270935927401239380843958158611860026853334615924039736430260495741658376588015904453472900⟩, ⟨25, 47, 9740059132369863542018014548558856466533255110008793588939486314842934229397663522516361178702832258176973200⟩, ⟨25, 52, 6421379858084455017656046499012684596583424382370556678175745870191859310399828767727878565615528968483368000⟩, ⟨26, 29, 1069800596216477410664663313426285768798903500412988429533592165535474254220071773640522196337752619523658400⟩, ⟨26, 52, 12871172901381673110611456035631620009965890465548062722184127784057133927482842618498800841698383286384804000⟩, ⟨27, 27, 18191901661740200894297617661368018275499007162062927925038229388348419434716212831649337024539303456678960000⟩, ⟨27, 38, 4818759115321316486582858651562124889387633981970438350858914264528218301901253321333732872694029071985518944⟩, ⟨27, 39, 881480325973411552423693655773559430985542801579958234913216023999064323518521949024463330370858976582716880⟩, ⟨27, 44, 21258599822501277390973367094173540479310289246386325275617146498393999519691515944804353156325222577756144000⟩, ⟨27, 48, 2959918147215981949717455538860689036677770038989543967761220122691594938972721070934776867245305405577754576⟩, ⟨28, 38, 5397163608167337528275590713853463694518006788944465968086677766904059869527994275216963577510633657003583200⟩, ⟨28, 41, 6390453060288864486519046528548491692315975697132270093413936194264446046293974079112712610546658233273942400⟩, ⟨29, 38, 7522978644083426180167730338067446867893856668656540108311067791026497243821868358053609457475434369111118200⟩, ⟨30, 40, 2270479627507272180485271537598562170720337519221104544473435213330923257547708050517557063076454939682755600⟩, ⟨33, 34, 1069800596216477410664663313426285768798903500412988429533592165535474254220071773640522196337752619523658400⟩, ⟨33, 48, 5395640620524646818436357238286599462988428932748025856915593993054829083403063976025356555788891280555419200⟩, ⟨33, 52, 3743738836180512384811054136490020749359448192038432657932577708104134192549707119408917619335694495138952000⟩, ⟨34, 36, 17951557772027789424044239815942639797274845216055320728648240690258022810194584276732458503900238855595128400⟩, ⟨34, 39, 5163090301228715163291070401229581331651209167933727680535344123530195718159606730175237824323455134403560000⟩, ⟨34, 49, 1402717336087888184688698765064615369380248942839716540187396204555473064550270009297518500409323507039404800⟩, ⟨35, 38, 3257644682945216606783215684380545723207440788447671737722754871300889891264102855090407960066217956936127600⟩, ⟨35, 44, 10989121397135197353548714241977040906286433593030145995251426432521668566530906964504976185290041908064537104⟩, ⟨36, 36, 1350457323914697364437413678761720576718798163980437407248659646795223893969880423296531564635020716213076000⟩, ⟨36, 40, 549675940232853008880988107341788760818649139307230191839307044443860972715631600865595047283415461587862000⟩, ⟨36, 52, 36437613053658812277556263012871240899791858755836799878991571855203427352181428355990184193330138958319254608⟩, ⟨37, 52, 1200778153028795922806269995481009751187736324133689236414288082227827561449379744801126518152253714230326400⟩, ⟨38, 52, 1629627493396223038094223565295656090897642154181435392276533825880623119109872510801528846063772897884014400⟩, ⟨40, 44, 274682254552621163644777059872780559230622402758627212012616891331153188631834035106773275752958887886965600⟩, ⟨41, 47, 8865173564075453327232576195208369134483173318747008533984344012790589767957706458760316922586924564489038336⟩, ⟨42, 44, 17262747655479296760759965929253291053057913362733517340381363522016357965784695741588911926569191980706617280⟩, ⟨43, 47, 7437490250400659973574915220589407698940517388330897607080260202492105229687528944893909350004122614916673675⟩, ⟨44, 44, 3947998202649644575187553018529785725098115153656164732917498478823170830091099934555821105081208771339530000⟩, ⟨46, 47, 1483584373769457694789604622832001665265285152385940635810221504872742140129534209287074894831828222882386880⟩, ⟨47, 47, 10199260832228378625305850224584556528550300715687413006272513937626061264918921110470375422014405737693395600⟩, ⟨47, 50, 2674153797896866507352778506279337599619062431759423858725486814379183902808999171197810103372268805363298400⟩, ⟨52, 52, 1604585936169094315286629113346668467751460891764935794050062265908462243757120332739566818878395772975631200⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 3⟩, 1766171873535068684273338836704763887220577562364215042631216077229454928725635963436993922418843122479032000, leaf28_low0, leaf28_high0⟩, ⟨⟨9735, 3⟩, 19226582288350160679826356628784199286403636856144880758663442235300561350354066477295355665293058134022455200, leaf28_low1, leaf28_high1⟩, ⟨⟨9246, 5⟩, 20420744517764011369108543748627525551402928231005512570228112013998942281217010689476889818458927395649685600, leaf28_low2, leaf28_high2⟩, ⟨⟨9276, 1⟩, 926765456220552169812246615389166426842625645627674129896810156653735489481839086190594660366016606204051200, leaf28_low3, leaf28_high3⟩, ⟨⟨9246, 0⟩, 4798742968181308888012538970295651050780102005690020085262631629922126011585548892796932832004385112691937600, leaf28_low4, leaf28_high4⟩, ⟨⟨11576, 2⟩, 1950090553550117177428953562493461087543435471651751178914153885495136715716953585551326697356760640931597120, leaf28_low5, leaf28_high5⟩, ⟨⟨12807, 7⟩, 6172172303017111691508820053773793962342301752336052527831759018145399062008541778590184715738458131718818400, leaf28_low6, leaf28_high6⟩, ⟨⟨3448, 13⟩, 10546116254782210020021593579635088018021330456072784373354527509936007165221598397515490531258534535039263200, leaf28_low7, leaf28_high7⟩, ⟨⟨3448, 7⟩, 8008729805304152157713794866615230228423220734118794582692346176746661110433768740399253857056771822639433600, leaf28_low8, leaf28_high8⟩, ⟨⟨4803, 2⟩, 13583467318278800971774951416838456805350987434182962964236443648510171542744436591524516894239466196520555200, leaf28_low9, leaf28_high9⟩, ⟨⟨2544, 3⟩, 3929598211026353425191744767379596247554598102281475414000152487939091209201111018954041189089948831777056000, leaf28_low10, leaf28_high10⟩, ⟨⟨7105, 4⟩, 5612380893205095721712433744272539726841448625823133096676510891718180483486155759182851500021355799178135800, leaf28_low11, leaf28_high11⟩] }

def tree28 : ProofTree 39 := .leaf leaf28_data

theorem checked28 : CheckTree geSystem27 graph tree28 := by decide +kernel

def leaf29_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf29_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf29_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_high1 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf29_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf29_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf29_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf29_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf29_low4 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_high4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf29_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf29_high5 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf29_low6 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf29_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf29_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf29_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf29_high8 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf29_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_low10 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf29_high10 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf29_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf29_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf29_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf29_high12 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf29_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf29_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf29_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 26, 34], coeff := tab [1, 1, 1] }

def leaf29_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf29_data : Leaf 39 := {
  den := 766514
  productCount := 68
  products := tab [⟨1, 25, 155568⟩, ⟨2, 38, 27534⟩, ⟨4, 25, 82756⟩, ⟨4, 36, 203276⟩, ⟨9, 14, 48506⟩, ⟨10, 27, 381546⟩, ⟨10, 45, 37144⟩, ⟨10, 52, 180734⟩, ⟨11, 20, 23150⟩, ⟨11, 23, 36016⟩, ⟨11, 47, 16194⟩, ⟨11, 48, 29970⟩, ⟨12, 34, 87808⟩, ⟨12, 48, 44070⟩, ⟨14, 15, 44964⟩, ⟨14, 27, 79214⟩, ⟨14, 38, 57970⟩, ⟨14, 47, 63912⟩, ⟨14, 50, 3542⟩, ⟨15, 15, 14872⟩, ⟨15, 33, 48506⟩, ⟨15, 36, 71058⟩, ⟨15, 38, 23884⟩, ⟨15, 40, 62624⟩, ⟨15, 47, 7146⟩, ⟨16, 28, 212508⟩, ⟨17, 17, 87682⟩, ⟨17, 27, 12908⟩, ⟨17, 43, 345270⟩, ⟨17, 44, 238324⟩, ⟨17, 48, 48506⟩, ⟨17, 52, 3542⟩, ⟨19, 48, 6926⟩, ⟨20, 20, 112708⟩, ⟨20, 22, 10796⟩, ⟨20, 28, 68418⟩, ⟨20, 44, 225416⟩, ⟨21, 38, 18078⟩, ⟨22, 22, 158418⟩, ⟨22, 28, 145474⟩, ⟨22, 39, 23498⟩, ⟨22, 43, 122668⟩, ⟨22, 44, 119162⟩, ⟨22, 52, 3542⟩, ⟨23, 40, 41580⟩, ⟨25, 25, 112708⟩, ⟨25, 34, 31354⟩, ⟨27, 27, 82756⟩, ⟨27, 38, 373066⟩, ⟨27, 41, 59904⟩, ⟨27, 44, 82756⟩, ⟨27, 52, 82756⟩, ⟨28, 41, 22806⟩, ⟨28, 42, 5052⟩, ⟨28, 44, 155568⟩, ⟨28, 47, 68340⟩, ⟨30, 38, 1340⟩, ⟨33, 48, 6926⟩, ⟨36, 46, 22806⟩, ⟨36, 47, 10796⟩, ⟨36, 50, 28208⟩, ⟨37, 46, 50664⟩, ⟨38, 40, 24542⟩, ⟨40, 41, 33512⟩, ⟨40, 45, 82018⟩, ⟨40, 47, 46678⟩, ⟨41, 47, 63690⟩, ⟨47, 47, 5398⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨9246, 5⟩, 133970, leaf29_low0, leaf29_high0⟩, ⟨⟨13831, 3⟩, 46288, leaf29_low1, leaf29_high1⟩, ⟨⟨11576, 2⟩, 15981, leaf29_low2, leaf29_high2⟩, ⟨⟨9246, 0⟩, 50068, leaf29_low3, leaf29_high3⟩, ⟨⟨12807, 7⟩, 66420, leaf29_low4, leaf29_high4⟩, ⟨⟨11576, 6⟩, 37677, leaf29_low5, leaf29_high5⟩, ⟨⟨4803, 2⟩, 165756, leaf29_low6, leaf29_high6⟩, ⟨⟨3448, 7⟩, 58080, leaf29_low7, leaf29_high7⟩, ⟨⟨3448, 13⟩, 11738, leaf29_low8, leaf29_high8⟩, ⟨⟨6640, 3⟩, 59581, leaf29_low9, leaf29_high9⟩, ⟨⟨7105, 5⟩, 39420, leaf29_low10, leaf29_high10⟩, ⟨⟨7105, 10⟩, 16756, leaf29_low11, leaf29_high11⟩, ⟨⟨2544, 3⟩, 57134, leaf29_low12, leaf29_high12⟩, ⟨⟨7136, 0⟩, 3405, leaf29_low13, leaf29_high13⟩, ⟨⟨10552, 6⟩, 4240, leaf29_low14, leaf29_high14⟩] }

def tree29 : ProofTree 39 := .leaf leaf29_data

theorem checked29 : CheckTree leSystem27 graph tree29 := by decide +kernel

def tree27 : ProofTree 38 := .split normal27 beta27 tree28 tree29

theorem checked27 : CheckTree leSystem25 graph tree27 := ⟨checked28, checked29⟩

def tree25 : ProofTree 37 := .split normal25 beta25 tree26 tree27

theorem checked25 : CheckTree leSystem23 graph tree25 := ⟨checked26, checked27⟩

def tree23 : ProofTree 36 := .split normal23 beta23 tree24 tree25

theorem checked23 : CheckTree leSystem21 graph tree23 := ⟨checked24, checked25⟩

def tree21 : ProofTree 35 := .split normal21 beta21 tree22 tree23

theorem checked21 : CheckTree leSystem19 graph tree21 := ⟨checked22, checked23⟩

def tree19 : ProofTree 34 := .split normal19 beta19 tree20 tree21

theorem checked19 : CheckTree geSystem18 graph tree19 := ⟨checked20, checked21⟩

def normal30 : IVec := tab [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta30 : ℤ := 20

def geSystem30 : LinearSystem 35 := leSystem18.append normal30 beta30

def leSystem30 : LinearSystem 35 := leSystem18.append (fun i => -normal30 i) (-beta30)

def leaf31_low0 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf31_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf31_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf31_high1 : Dual 35 := { den := 2, massCoeff := 2, terms := 4, row := tab [7, 24, 33, 34], coeff := tab [1, 1, 1, 1] }

def leaf31_low2 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_high3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf31_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf31_low6 : Dual 35 := { den := 3, massCoeff := 0, terms := 7, row := tab [12, 14, 15, 24, 31, 33, 34], coeff := tab [1, 1, 3, 1, 1, 1, 2] }

def leaf31_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf31_low7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_high7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf31_low8 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf31_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_low9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf31_high9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf31_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf31_high10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_low11 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf31_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf31_low12 : Dual 35 := { den := 1, massCoeff := -2, terms := 4, row := tab [22, 24, 29, 34], coeff := tab [2, 1, 1, 1] }

def leaf31_high12 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf31_low13 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf31_high13 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf31_low14 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf31_high14 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf31_data : Leaf 35 := {
  den := 21449112084045496824239129517906104256007788477044292654700710674149218293943661972748556448886858598791810335717844625
  productCount := 83
  products := tab [⟨0, 27, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨0, 43, 2225217485036874836516560035780564529993011625560235092067260791407381045241521993796381444882062008002213667484164000⟩, ⟨0, 48, 4175113849946731762280912102757490509678363733835822776114749175735413735966837863042256406920891789187359549773881500⟩, ⟨2, 17, 3539609003141382234637468008342265928295198243608975049151434841753872028765028169670582834471323710786034897849658200⟩, ⟨2, 33, 1949874917443928202705167506100646191685795540579296911483180541965558643178808413755920104479988678729212481356073000⟩, ⟨5, 37, 106356813678759720147554591241853428637407029486143467899082575016303198718844095295777460244363018839775226255785800⟩, ⟨5, 38, 2324368061459446602151760836134997767127595327879397927744435173952506064991047368758398321971316976467977539470597750⟩, ⟨5, 43, 2303741106165233691344253460911504204250995472017761906530128121803752619163110681437550049367097735239328820565138100⟩, ⟨5, 47, 3363926298592943159358646890551651003618792038506106065789347664222083074760223094509208008667219074429619924269793500⟩, ⟨5, 48, 8945561416743561110317266062609888889070582117730139936901097204605276287305032481144309786897725838485549693049037000⟩, ⟨9, 40, 88447934399518392700028216771575703540386601840710375366247364790190288968935639386866478966102579241325102247079600⟩, ⟨11, 38, 8128130273839296215770979154644266709162136466909203979328763832238452321565594623634228750135683143916155399810147000⟩, ⟨11, 43, 991424563435413325163506815390520216967636740474929996706780636331980775731276882304306614566488042961527428513629000⟩, ⟨12, 26, 916887747439282269363651285311448896243091643509043433185984132710522232212325177766142583480666432135263273675832800⟩, ⟨12, 47, 2899659190956347306602834237658442891867111841047231010781489330208844174221530365554469422658063659493080686928897000⟩, ⟨14, 23, 1873932420659269946389282034810410497904348766893576926509625089278478990760265349220163216200241751241864205766415420⟩, ⟨14, 36, 1949874917443928202705167506100646191685795540579296911483180541965558643178808413755920104479988678729212481356073000⟩, ⟨14, 37, 1375331621158923404045476927967173344364637465263565149778976199065783348318487766649213875220999648202894910513749200⟩, ⟨14, 43, 958453008936810118962564220993916666686133798328229278953688986207708173639824908694033191453327768409166038540968250⟩, ⟨14, 44, 1098364818361017878052981980676893160608214842203985173467054757636360202985502321262225265112482954163254825913236000⟩, ⟨15, 36, 1812236687977297976631861564493541754625621737714875953025544268415048621307363113961384567693165948465973953260350200⟩, ⟨15, 45, 2790905303522152656402095177406708043039427833985788832339781305849498395296896862098835041111116325699161961266282800⟩, ⟨15, 48, 1013320823238576861248354766949942115364271698253807843762912722596274570470876813447958479493537423591559242279534000⟩, ⟨16, 22, 9158284963447359635995990079485659839322747631445459245986620623169102610568118630968194058195288784937022024262073000⟩, ⟨16, 25, 2491956326027924839971749343896261522984336209537026758244064759026523079249265524634121959252433664102064084056724000⟩, ⟨16, 26, 639928085045898247595625961364306723403054297782711640702813367167709060878641855954875013713082704233146894601427250⟩, ⟨16, 40, 1098364818361017878052981980676893160608214842203985173467054757636360202985502321262225265112482954163254825913236000⟩, ⟨16, 43, 1767886591815828237119351872197919213795121290125229199744750358048773169815452961805367561395189735381152649762839520⟩, ⟨16, 48, 1715889927350656818380547405368568648683500075709781282105198876929691605997351404105209691942390037281706983593344240⟩, ⟨17, 17, 1162240714338499076489287035656050193073799312364999636893915495457303427707565606228898190355067143478988720414211000⟩, ⟨17, 21, 924940665966991583334502534945178321697108141044025458011252308368277817918152709089346716227686937345908484745829500⟩, ⟨17, 36, 1276985337333730267262259645671205995437003915219517492195159031893651415709164495888662119141249476477565836742566000⟩, ⟨19, 38, 1487228539415520535974472290676982577407150661503602411358785592138410926108213568021850220535115958640699444067904000⟩, ⟨20, 48, 1065629315347263087524917125427097337316655702409615753950110296190479723597720877285212150122784510468290542136458500⟩, ⟨21, 21, 3511885676749483677673312517753667227515282631273402150452115428086818070461426249944695073156786104720679042875417000⟩, ⟨21, 27, 5849624752331784608115502518301938575057386621737890734449541625896675929536425241267760313439966036187637444068219000⟩, ⟨21, 36, 1236022405294964657308021436070579111339809376570605160838490716432404970421820926685956134026297908211399098351137800⟩, ⟨21, 40, 8233334920356146714112039811823510936531464299707691359734603413140635151026411077155193204002299384267359303916719000⟩, ⟨21, 44, 2217105161646464239777420427958806761510329656477504850571467770713451697644661367092968388253088172445875748255047000⟩, ⟨21, 47, 1416025668201998345265500285983770244059199091605159310475164121738095014658008440280998289467020904552864986460526800⟩, ⟨21, 48, 1844180763040425552465074314181171912136472043987148106935494120064621819529863658617748734330606114835479468347986800⟩, ⟨22, 22, 6103442980737704626429293243112214416356546687060523733017987932570295571282203531252133364376311686597393660107506000⟩, ⟨22, 43, 898894606877526854797725648912521410835360924411410450462560529241398396622593867109830455615920275642337767889412000⟩, ⟨22, 44, 2313807051007949048758015550903677758284685461680569793934664581476253663909099710158994233569575606779699057499586625⟩, ⟨23, 40, 710057190256407644592406888637107460214347919457529354752436749871019642892739593593765426174790397847738335105693250⟩, ⟨25, 25, 476155126156842204898739189178967082127106479132381284136155086938108165135491055629599056795315096117527164972926000⟩, ⟨25, 33, 2473680978248133950548609128695897137694216002253904098674864766319175662654409548815527333672221924351265342029786000⟩, ⟨25, 34, 617049024507572216045939084209065250533479601449144592241512829735936279486964687897443071037971100863674835872175000⟩, ⟨25, 36, 1173338298243064016945122678725771778366725981749029870148522207966145791847204187708704658056885966412545803879475000⟩, ⟨26, 37, 916887747439282269363651285311448896243091643509043433185984132710522232212325177766142583480666432135263273675832800⟩, ⟨26, 40, 717471580538346821065809874603934954335090260530058194542226643082397458493610842385541024359714144109868677118695875⟩, ⟨27, 27, 3588572885385865289405906735809426067066522037359581188443948745187578970071680864441397360883376847596877539690070000⟩, ⟨27, 40, 2662063273815292049792515921449463772336990365684501102556824498782766232708656876936273901506367522378534770645702500⟩, ⟨27, 43, 6244242295147817696758214989774688399565226195426557966535423402246848512084517420242172715537106602120930446247424250⟩, ⟨27, 44, 10767381572230527223773515344933287203084212322476037161804711828123064796670126782788715436385479651617137196243375000⟩, ⟨27, 45, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨27, 47, 465792250185674679239807335997155398427527166363823770995465051906974195009622278777267367254268236594051792340489000⟩, ⟨27, 48, 654268374155588640960752492100084199597488424093583711678043338351838642870342876233750379885195140210199944009398500⟩, ⟨28, 43, 1667711592457441832119322532215671472802537870560262585199437353387389249889434410037460823702106947682004627682516000⟩, ⟨29, 33, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨30, 45, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨32, 40, 2432894779652984732710358935252044857162068229901417398030513401122607068477339833069642164259907647384428089514683000⟩, ⟨33, 44, 1098364818361017878052981980676893160608214842203985173467054757636360202985502321262225265112482954163254825913236000⟩, ⟨33, 47, 8875292727675811129554555545009837838018103839878179045371718328946680720675955538475222544529603641112277501344884000⟩, ⟨34, 40, 229221936859820567340912821327862224060772910877260858296496033177630558053081294441535645870166608033815818418958200⟩, ⟨35, 41, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨36, 45, 1308366069604875824015167396593533594621168807728708227605214143658889849572980445630222390106072403427301574989924983⟩, ⟨37, 37, 1162240714338499076489287035656050193073799312364999636893915495457303427707565606228898190355067143478988720414211000⟩, ⟨37, 48, 266718641557096914774178353166098753681373068763178437632932467916532373989225606855732076467729021339125437864250400⟩, ⟨38, 40, 1167122255513152096691080755705006909397144558683501128741985889082054095455077315420638009149726283058655930832228500⟩, ⟨38, 43, 1533587422481075454494195188584697558616924790727523552737526690105842195692496849086982478951531881256309111721141000⟩, ⟨38, 44, 750826981046086705825793788813551042306082296839169172449766136346131099473753531551287788189493890292462215691370000⟩, ⟨38, 47, 2173402031828493155318247097383422418368302296510598092738161320573688190810360657707468775617919827160811046260761000⟩, ⟨38, 48, 1075901855741714429000747766311197979554783623523527907468874700340219251333290726684091837585236471596539573045988500⟩, ⟨40, 43, 358330235425256495485197847183173643818153357099298000439629837067656361634291761000491284116847561484843343829159000⟩, ⟨40, 47, 2343127001634300277200327339263801726143434977334785364219284180681301562811509270311735923870910765195608275915281000⟩, ⟨41, 41, 229221936859820567340912821327862224060772910877260858296496033177630558053081294441535645870166608033815818418958200⟩, ⟨42, 45, 764140170349647538897971049688091075120109063199994735581246428608124333137641135120563284188103671393880567017920500⟩, ⟨43, 44, 61990243040124885057100701061003202625848991174486317995130017230118916401638417778367402165548773023183055765655500⟩, ⟨44, 44, 7178842762993697412965063427515357222121883855001646415911436558192869594763509118951099291767171433299491307724886250⟩, ⟨44, 45, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400⟩, ⟨44, 48, 329199661386637229028145163367641564830069376980920257782874636955224186510707914010739757899218867837399509839337000⟩, ⟨45, 47, 581058132053373186436286665540004106591880178759201553127496675049807228179315110341870184256109700492921976187381000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨11576, 2⟩, 4903159787369072227749046588855300645155520105565462626358007868366565893270377249897817221436587845706791103671817000, leaf31_low0, leaf31_high0⟩, ⟨⟨11576, 6⟩, 1070808767068299451712520128161171811772986053298464113265347256782901342623158024498334338768889395429204433785559000, leaf31_low1, leaf31_high1⟩, ⟨⟨13831, 3⟩, 176048898154992149628647134613738233449059515291701225934185931285536074486732360202312895890122096848328349889878000, leaf31_low2, leaf31_high2⟩, ⟨⟨9735, 3⟩, 4056762234607124032219927152205651533638424804463668293366692101355310210808344845847991078796380940202537578252054500, leaf31_low3, leaf31_high3⟩, ⟨⟨9246, 5⟩, 2692551954473213267073612191020578478675963028931183181620140891045165144931649849523153582220583510713092270973864000, leaf31_low4, leaf31_high4⟩, ⟨⟨13831, 7⟩, 320128717789301645220251381598613553858861954423466657109178894949569329477117799273360017153430977104796079028609000, leaf31_low5, leaf31_high5⟩, ⟨⟨9276, 1⟩, 1331031636907646024896257960724731886168495182842250551278412249391383116354328438468136950753183761189267385322851250, leaf31_low6, leaf31_high6⟩, ⟨⟨9246, 0⟩, 695760736761312188661016145912870397257012055307377757005743392491066227264026715870401021620935557622616086747860500, leaf31_low7, leaf31_high7⟩, ⟨⟨6640, 3⟩, 458443873719641134681825642655724448121545821754521716592992066355261116106162588883071291740333216067631636837916400, leaf31_low8, leaf31_high8⟩, ⟨⟨12935, 10⟩, 2578523114871205601391532986209597696109084813225081161633495580085602140159954295786517296634739127062674428897102000, leaf31_low9, leaf31_high9⟩, ⟨⟨2544, 3⟩, 986143636408423458839395060556648648668678204430908782819079814327408968963995059830580282725511515679141944593876000, leaf31_low10, leaf31_high10⟩, ⟨⟨7105, 5⟩, 1166237243766699374194816498920717462166681493537971911596323113752449968615221107991129518755170533613453328092403000, leaf31_low11, leaf31_high11⟩, ⟨⟨3384, 6⟩, 88387187191826415781965010578738082864878094559226370987561755336350872561676755019155719021757728568769247094437375, leaf31_low12, leaf31_high12⟩, ⟨⟨2424, 10⟩, 370179299047730531884128247351087145020552046790181241063304326241177123121256013575997014759145058804429171587396600, leaf31_low13, leaf31_high13⟩, ⟨⟨2424, 7⟩, 554944995909009320304187388540934233080045302622827064070245432383470765199660868080598218610087334179077290942220000, leaf31_low14, leaf31_high14⟩] }

def tree31 : ProofTree 35 := .leaf leaf31_data

theorem checked31 : CheckTree geSystem30 graph tree31 := by decide +kernel

def normal32 : IVec := tab [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta32 : ℤ := 20

def geSystem32 : LinearSystem 36 := leSystem30.append normal32 beta32

def leSystem32 : LinearSystem 36 := leSystem30.append (fun i => -normal32 i) (-beta32)

def leaf33_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf33_low1 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf33_high1 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf33_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf33_high2 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf33_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf33_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf33_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf33_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf33_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf33_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf33_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 28], coeff := tab [1, 1, 1] }

def leaf33_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf33_low7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf33_high7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [35], coeff := tab [1] }

def leaf33_low8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf33_high8 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf33_low9 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf33_high9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf33_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf33_high10 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf33_low11 : Dual 36 := { den := 1, massCoeff := -1, terms := 3, row := tab [28, 34, 35], coeff := tab [1, 1, 1] }

def leaf33_high11 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf33_data : Leaf 36 := {
  den := 1031732949776879588960747880447425891237774972288882633387003969599844592288956547486274027083748899435506481819297612153213
  productCount := 89
  products := tab [⟨0, 49, 115237387662404721815434034616515174664560921301019998244857769292461713509873923033881617045204575041537662201411971584000⟩, ⟨4, 48, 99845297072416187903594307210579428048578741792567226301870214422248833429169996822198840574952955895364536957775795944000⟩, ⟨5, 49, 47310587560474689859081135574207536159408857075137674543978479026650534828871850346085987950271653410737105695454022064000⟩, ⟨7, 14, 10445008580129027530972182869048241629378878500234816699745702971056402147258503604571982197379780537985266520892181128000⟩, ⟨7, 33, 36414167167587080294252041453270144347128717594936282533623254671643692191814940017507812444982842738309419361071172638400⟩, ⟨7, 49, 46111049672177308380058451002278767515917184291539426671999652098170783408629719202803188943367473113687905336179510976000⟩, ⟨10, 49, 144583235171077046701213887947111162702545089588964695501982582607818832262739138255456189549126888060725154878085313582400⟩, ⟨11, 14, 108707682955600000239864810851876069490949396396122043962125616596382031287825571252777154010405357472283866866543890220000⟩, ⟨11, 16, 128805834758422880774507845340323024115935954871809572008238728551382182118363291780614401074637604359396614469040768800000⟩, ⟨11, 23, 276427042586651609529322100843377762433863912811874798855869612507383248273714670447370626547762837642386598545993115563200⟩, ⟨11, 34, 2834436089052107898362109453780185228485293951986798548862615977188382633978269140556926792878701128897711214002792742000⟩, ⟨11, 35, 180768779800953741865983018656579441246473312017770699347486121224548245505255333936734253675034016692561062740001709224000⟩, ⟨11, 38, 84164015066199862095950569322373094998286253044086203886902318580029724568986242047029308651554343506734851125213727664000⟩, ⟨11, 41, 120403651332128977767043973416916037311431641678763160892530278692960028508147320111544946582002290207823901710315815632000⟩, ⟨11, 43, 5662649486360961992337035352228251499279072439754087111887992402286340717717288513516582615849874922715515268370014040000⟩, ⟨11, 44, 64242511607407675903101359973598220620712764540672146437483948673510042264513696585474554956902067927694077328581354800000⟩, ⟨11, 49, 24838058469249212176017596176458956483689649964447279135588701488991530785157721431695143673892618040636980490113361583600⟩, ⟨12, 25, 134858728236981763103289603605490741860876447776508948215681723625313250904966074388020684414477490767300747253036428278000⟩, ⟨12, 35, 12942908879757653987502965749519555487778725787925381187279472239921145074151666254729479333790197986436143679711677252000⟩, ⟨12, 47, 16791342907296031600423635751507932745963513538352173681869674396508393325339619718742300494521925674988972761434265864000⟩, ⟨14, 14, 57046944351538474921221602592669130822910971482325139830189143047993672601711135625110975262677175959173524275506444760000⟩, ⟨14, 21, 32358387390577984499516289349307205069221739398797420345519659358396686668239251081098619020270238219406440204249011472000⟩, ⟨14, 27, 28960975057262239298352500804939997843330442063808973243115570966921299053139367499304459020571149780175912474302219174400⟩, ⟨14, 35, 50001328833349477866614800813493480319047904183748205133836502179148253462756133160368292502271555139089175127396783548000⟩, ⟨14, 37, 10445008580129027530972182869048241629378878500234816699745702971056402147258503604571982197379780537985266520892181128000⟩, ⟨14, 43, 67485974998318258564550623757631106393514604116262179196644723643123841959331827120399733707165172332823997818097535396000⟩, ⟨14, 44, 68889120599136013703670399333179284466229535615679147339747927445578517060602280416144438139964953524079155157720049686000⟩, ⟨14, 48, 6153487493528631858869629271427360376751373748647284324767349198985514585097952090433725761080599667507555955648210088000⟩, ⟨15, 15, 90857266416190855920100494819803197735008052707522035675870155981107059774097942313742584867618638926310195078993630360000⟩, ⟨15, 21, 60323200314584780191754893939725071112682989833009365890713254546775336863456873080078466180700744186782741078656210049500⟩, ⟨15, 27, 169701303486609635221126915473523557088525966384029636122129828088351414147790721654893381001052342201179773184491400496000⟩, ⟨15, 45, 52909473662306014102759376470563457598392153770420239578768831574183142500927690623729300133735754406090609328052131184000⟩, ⟨16, 25, 88379511871673174395112031087700971072174603225450567787999333188160668199873628472039445474787656801235151894344062704000⟩, ⟨16, 27, 60184526290873091041888790735265933018171074913853022520849545915633324594805248084492078902124420636928068110659299221800⟩, ⟨16, 29, 19125875649299084397598909517165575300757616862427913586146096686445193633188073541636441140001287123107933958956022704000⟩, ⟨16, 33, 63804648173030870954182853335883432748587380171829144176238992286498486976447669021905136279695814359450057169947076618600⟩, ⟨16, 35, 169175903661576620150739853864884773775921332321355246412945605807059031853428147040538605162025755139104962158633200056000⟩, ⟨16, 42, 232372688381749386262118883147744915128073648316034835987836084616344882605425668279892196533298921378100649075904630200000⟩, ⟨16, 49, 223670442325880259405713920935070599709249721252637314606102456962912370742497718704776998865038077606193883004241634272000⟩, ⟨17, 17, 60201825666064488883521986708458018655715820839381580446265139346480014254073660055772473291001145103911950855157907816000⟩, ⟨17, 42, 109293933942263482521589813683896972793288876962202825401058497425484245632212920250288278877949916410886322234853448950000⟩, ⟨17, 44, 72402437643155598245881252012349994608326105159522433107788927417303247632848418748261147551427874450439781185755547936000⟩, ⟨17, 47, 48012474807314919726133767169513375431839829300458904064498086562922138101927661346765729955897750249580671856634689880000⟩, ⟨17, 48, 218957038505843055028585886294015108694679529686589091456805014664494571383005759697866420386776463650538304935922402883120⟩, ⟨19, 49, 151358124184699102254932778853543242429855347024264090477352828413090537531254113621449027502362511426844670426345632344000⟩, ⟨20, 27, 88172668927805194423188905405717016186443750151260809908458824204923405621690263564405709379360971410371864490644034376000⟩, ⟨20, 41, 27604942780333572575352718158554847442639384575871429345444607777834683043962273368902243548036045777090752692896764096000⟩, ⟨21, 21, 112330882544588153018166060814427033055047957235661431721078442419034979463508020093456052591623601662161601342633755436800⟩, ⟨21, 27, 363790860816838172111169238796157415105707901213380780225118642528848832397997040444658974040917224659218380322069422216000⟩, ⟨21, 44, 196292919689158507077290586952276029465960681853600842427961396025797783895553079599404062445112462402178385882959066736000⟩, ⟨21, 45, 10898606370580640228913463111013951653189933082991493011823861433414485339099541906648464992336414199846129034123414346000⟩, ⟨21, 47, 99845297072416187903594307210579428048578741792567226301870214422248833429169996822198840574952955895364536957775795944000⟩, ⟨21, 49, 150633271516585222150555944811694163782622461784386422080754863491699406700141135205757317480745692794139964756964417480848⟩, ⟨22, 33, 63276870528568679028300065103308999965644670387597178415149210733989298801785143516216798132913706282959715209900183916000⟩, ⟨22, 43, 57812722299114545582109922134861364229277633537937632470766805189894080275798144711704213723715576473896420106298341617000⟩, ⟨23, 27, 8597789470124727291698398676466561859738724987693288931549935130804760656400749726356011271732060090989724015808471317400⟩, ⟨23, 49, 134139785923937654011560078935743869678911228023762516110488614488904149660028294485886316936566580672702748130455818064000⟩, ⟨25, 33, 63804648173030870954182853335883432748587380171829144176238992286498486976447669021905136279695814359450057169947076618600⟩, ⟨25, 41, 48012474807314919726133767169513375431839829300458904064498086562922138101927661346765729955897750249580671856634689880000⟩, ⟨25, 48, 16596269218471323458506292351356366056332123300641201154734459233725007165170347997255571355622207146146384159201338736000⟩, ⟨26, 26, 63804648173030870954182853335883432748587380171829144176238992286498486976447669021905136279695814359450057169947076618600⟩, ⟨26, 29, 6349136839476721692331125176467614911807058452450428749452259788901977100111322874847516016048290528730873119366255742080⟩, ⟨26, 33, 63804648173030870954182853335883432748587380171829144176238992286498486976447669021905136279695814359450057169947076618600⟩, ⟨26, 36, 53431392021490290444093624327239792568536589319326974371161125843718857840024387941842536139987155189381268852866455536000⟩, ⟨26, 37, 36572686552023093703493188399895076567545322708844587246145246451930698314540502567335271827516972028836885738886780977000⟩, ⟨26, 48, 29802516457653800240825260886789182787540009585951978139622883809667120844745377318317948287159272942632881045168291224000⟩, ⟨27, 27, 237507996412285284301060736918965797230351518997052180429556219083004438022120158186630145627957461077064199331725727000000⟩, ⟨27, 42, 234330050387522887156322398326629999087917620392258106271129433774524458022300477657685334770911273924218277476058887504000⟩, ⟨27, 44, 346247934639262115388506164090310996634043218254387342297744670213387372086573671045098062627905246055618776940982459032250⟩, ⟨27, 45, 72402437643155598245881252012349994608326105159522433107788927417303247632848418748261147551427874450439781185755547936000⟩, ⟨28, 43, 129429088797576539875029657495195554877787257879253811872794722399211450741516662547294793337901979864361436797116772520000⟩, ⟨28, 49, 16493095253525231749616821617378129322411763741933840223932380002254247795582255247716682368509102838843520314517138584000⟩, ⟨29, 29, 99913149805730775866831544252516621000021880590931186360519123844214344019335929541751812943675316042082419755572449560000⟩, ⟨30, 33, 70683749970736940715405104503643369135352017927670788812261485931135291934833086692638361897412609401886673399194644003625⟩, ⟨33, 40, 19430032700846841337171522432692795163251355904391613404632621764530532556837852488940138467191096250824235063973946480000⟩, ⟨33, 47, 462746014501907519223675828078932574235823367758686855080216188275807713131683371999756030002604241052810775404611545504000⟩, ⟨34, 42, 104965568717155479590958117836762988461326369576801443035299456187492363348614612043850063168540286966921692699200195736000⟩, ⟨35, 41, 120403651332128977767043973416916037311431641678763160892530278692960028508147320111544946582002290207823901710315815632000⟩, ⟨35, 49, 64548490068343058577432982999910413962115150260785135873593862132378828742302298651956330839239684235079260017775001616000⟩, ⟨40, 42, 93988257561611925673224730873174837721367428436895580866632831243579992268728692660786210175456060621999467502005649184000⟩, ⟨41, 41, 96402355794057009010366917306766344322765681730754563325943655304240252966095169345571294348230440174834725338542147808000⟩, ⟨41, 49, 56598019826192490514494601573082738642394349633272393423688715832497624435278078198640714200201904141829497521207765472256⟩, ⟨42, 44, 63209045116331987203790598965327292723770863545887420603489641673110098106345432770838659942377991182770303041121567788000⟩, ⟨42, 48, 100930572040594624728633375767216160962150249855529913544281847187708059879487062005048827972506792372488064533403793726000⟩, ⟨42, 49, 1031734736414967275003807841175987423168646998523194671785992215696571278768089967162721352607847210918766881897016558088⟩, ⟨43, 43, 151235650803684644037825248768654057060745771212095616485400101182851442105136169099628720009597479364490052253227271868800⟩, ⟨43, 44, 196761147775959529218330101740163860653189403141342749142560862651179852674599064642279377758953746825583904127059392496000⟩, ⟨44, 44, 168926516428564590104250403011197940788234430846284723463405979357573328544412657835968884675688973393953541284692866505600⟩, ⟨44, 49, 26427631568006333888417209046516071290180507134303142207632997328293321689756402847405772351635430607550381196132596262500⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 151367490839969903752666580408618728188317519176252843921385029958856157256026689954733149539431209696345225505970388792000, leaf33_low0, leaf33_high0⟩, ⟨⟨11576, 6⟩, 117028581575100590515425400498449681637121628254912563814056483397133899938492603837231757075466372033810585039166154568000, leaf33_low1, leaf33_high1⟩, ⟨⟨13831, 7⟩, 60054408405993438591606975621419524049397380589242996029452399051022775248433641860461079895683772463257676478289671600000, leaf33_low2, leaf33_high2⟩, ⟨⟨12935, 10⟩, 171783316193464962538246842161699009273816852311785672534076938621495318230193515094294628418157108337527886053063940464000, leaf33_low3, leaf33_high3⟩, ⟨⟨9735, 3⟩, 66748088307807494686013446286801404456381968481167862315175097133789269421225783457847037599398618081620777941581477880000, leaf33_low4, leaf33_high4⟩, ⟨⟨9246, 5⟩, 81036636385083636542444677180489433620525913677109160044493641462757514232742698570252060262302175570247973482332718164000, leaf33_low5, leaf33_high5⟩, ⟨⟨3384, 6⟩, 28521513146086835727268726378663113861633270391867160397930073270458100254406333226854075853341930109533219090903101966375, leaf33_low6, leaf33_high6⟩, ⟨⟨9276, 1⟩, 1031734736414967275003807841175987423168646998523194671785992215696571278768089967162721352607847210918766881897016558088, leaf33_low7, leaf33_high7⟩, ⟨⟨9246, 0⟩, 78301296960064480692253273660677616936906245423635309912329766369829070263649685007885102653274118685799272286827149497750, leaf33_low8, leaf33_high8⟩, ⟨⟨6640, 3⟩, 110580264974708322700104783786304010976619395190554737319833341621674980333081432274265382584865322909392608170964363152000, leaf33_low9, leaf33_high9⟩, ⟨⟨2544, 3⟩, 23627513047671006297797126133801238698518633553966290193572340817478731574841754973192092044454516280582447677030913544000, leaf33_low10, leaf33_high10⟩, ⟨⟨7105, 1⟩, 141652105204513949641916240489326142115367518239864842232912865679652204257094319262094939804765908056470043211270715967000, leaf33_low11, leaf33_high11⟩] }

def tree33 : ProofTree 36 := .leaf leaf33_data

theorem checked33 : CheckTree geSystem32 graph tree33 := by decide +kernel

def normal34 : IVec := tab [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta34 : ℤ := 20

def geSystem34 : LinearSystem 37 := leSystem32.append normal34 beta34

def leSystem34 : LinearSystem 37 := leSystem32.append (fun i => -normal34 i) (-beta34)

def leaf35_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf35_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf35_low1 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf35_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf35_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf35_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf35_low3 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf35_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf35_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf35_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf35_high5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf35_low6 : Dual 37 := { den := 2, massCoeff := 0, terms := 7, row := tab [0, 3, 6, 13, 20, 22, 36], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf35_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf35_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf35_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf35_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf35_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf35_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf35_high9 : Dual 37 := { den := 2, massCoeff := 2, terms := 6, row := tab [0, 11, 13, 19, 31, 36], coeff := tab [1, 1, 3, 1, 1, 1] }

def leaf35_low10 : Dual 37 := { den := 4, massCoeff := 0, terms := 9, row := tab [1, 3, 9, 11, 13, 20, 22, 31, 36], coeff := tab [1, 1, 1, 1, 6, 2, 1, 1, 2] }

def leaf35_high10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf35_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf35_high11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf35_low12 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf35_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf35_low13 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf35_high13 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf35_data : Leaf 37 := {
  den := 3056486
  productCount := 75
  products := tab [⟨0, 42, 263866⟩, ⟨1, 33, 49280⟩, ⟨1, 50, 241428⟩, ⟨4, 14, 122096⟩, ⟨4, 15, 129202⟩, ⟨4, 23, 49280⟩, ⟨4, 37, 468782⟩, ⟨9, 50, 49280⟩, ⟨10, 17, 488580⟩, ⟨10, 45, 265904⟩, ⟨11, 17, 60598⟩, ⟨11, 23, 374232⟩, ⟨11, 28, 60598⟩, ⟨11, 46, 158944⟩, ⟨12, 22, 133414⟩, ⟨12, 35, 19234⟩, ⟨14, 15, 83848⟩, ⟨14, 22, 117940⟩, ⟨14, 26, 63700⟩, ⟨15, 15, 308732⟩, ⟨15, 21, 555660⟩, ⟨15, 27, 307682⟩, ⟨15, 34, 78332⟩, ⟨15, 45, 63700⟩, ⟨16, 46, 90346⟩, ⟨16, 50, 241010⟩, ⟨17, 17, 599276⟩, ⟨17, 35, 133414⟩, ⟨17, 43, 260608⟩, ⟨18, 42, 46662⟩, ⟨18, 47, 163182⟩, ⟨19, 38, 443030⟩, ⟨19, 50, 352602⟩, ⟨20, 20, 365716⟩, ⟨20, 27, 130810⟩, ⟨20, 28, 264416⟩, ⟨20, 44, 288402⟩, ⟨20, 50, 360470⟩, ⟨21, 27, 793152⟩, ⟨22, 29, 116520⟩, ⟨22, 34, 95378⟩, ⟨22, 41, 120296⟩, ⟨22, 43, 775202⟩, ⟨22, 50, 170414⟩, ⟨25, 25, 269168⟩, ⟨25, 34, 197114⟩, ⟨25, 35, 116520⟩, ⟨25, 46, 120982⟩, ⟨25, 50, 352602⟩, ⟨26, 46, 49280⟩, ⟨27, 27, 397804⟩, ⟨27, 28, 622890⟩, ⟨27, 38, 405634⟩, ⟨27, 42, 1013002⟩, ⟨27, 47, 870802⟩, ⟨27, 50, 150664⟩, ⟨28, 35, 133414⟩, ⟨28, 42, 752424⟩, ⟨29, 38, 20148⟩, ⟨29, 46, 385398⟩, ⟨30, 50, 230506⟩, ⟨33, 42, 341234⟩, ⟨33, 47, 488580⟩, ⟨34, 47, 175274⟩, ⟨35, 38, 116520⟩, ⟨35, 46, 36848⟩, ⟨37, 46, 613064⟩, ⟨38, 38, 10074⟩, ⟨38, 46, 120982⟩, ⟨41, 42, 311942⟩, ⟨42, 42, 267756⟩, ⟨42, 44, 295684⟩, ⟨46, 50, 363512⟩, ⟨47, 47, 10074⟩, ⟨50, 50, 120708⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 7⟩, 293281, leaf35_low0, leaf35_high0⟩, ⟨⟨13831, 3⟩, 130695, leaf35_low1, leaf35_high1⟩, ⟨⟨11576, 2⟩, 172550, leaf35_low2, leaf35_high2⟩, ⟨⟨11576, 6⟩, 177821, leaf35_low3, leaf35_high3⟩, ⟨⟨9735, 3⟩, 66707, leaf35_low4, leaf35_high4⟩, ⟨⟨9246, 0⟩, 432774, leaf35_low5, leaf35_high5⟩, ⟨⟨3384, 6⟩, 144658, leaf35_low6, leaf35_high6⟩, ⟨⟨2544, 3⟩, 275477, leaf35_low7, leaf35_high7⟩, ⟨⟨2424, 13⟩, 143952, leaf35_low8, leaf35_high8⟩, ⟨⟨6640, 0⟩, 377211, leaf35_low9, leaf35_high9⟩, ⟨⟨11278, 5⟩, 261500, leaf35_low10, leaf35_high10⟩, ⟨⟨4803, 2⟩, 360894, leaf35_low11, leaf35_high11⟩, ⟨⟨7105, 5⟩, 68197, leaf35_low12, leaf35_high12⟩, ⟨⟨7105, 2⟩, 150769, leaf35_low13, leaf35_high13⟩] }

def tree35 : ProofTree 37 := .leaf leaf35_data

theorem checked35 : CheckTree geSystem34 graph tree35 := by decide +kernel

def normal36 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]

def beta36 : ℤ := 20

def geSystem36 : LinearSystem 38 := leSystem34.append normal36 beta36

def leSystem36 : LinearSystem 38 := leSystem34.append (fun i => -normal36 i) (-beta36)

def leaf37_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf37_high0 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf37_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf37_high1 : Dual 38 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 28, 33], coeff := tab [1, 1, 1] }

def leaf37_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf37_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf37_low3 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf37_high3 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf37_low4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf37_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf37_high5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_low6 : Dual 38 := { den := 3, massCoeff := 0, terms := 8, row := tab [0, 1, 2, 13, 20, 22, 24, 26], coeff := tab [2, 1, 1, 1, 1, 1, 1, 1] }

def leaf37_high6 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf37_low7 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf37_high7 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf37_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf37_low9 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf37_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf37_high10 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf37_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf37_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf37_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf37_high12 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf37_data : Leaf 38 := {
  den := 1431282939717934530936267756454712672141573176877238607598046005738641595540182782325255863441983764936417864075756432872080162627202219
  productCount := 84
  products := tab [⟨9, 33, 80153264766868056554290871679818036642948498904932513147382196083359208444290018135363545443147690635629350914589729563898092634624000⟩, ⟨10, 33, 461678507901317538221466742753398853414691999229998200904570997234377077250395940378586313210308858879165024705769976585847274117872000⟩, ⟨10, 40, 327523773364090631468203752811916457918603211509689702707454643051998960530216202542562557456267152494508071757526201501429709212837488⟩, ⟨10, 43, 209486448606478885032188889434782591883369975289304156875480029008829590852702003733721984927462758761171824049659913255961133901392000⟩, ⟨10, 44, 320467552622096687732754763663836792252162087037693090039728038645526171313697927798988532182834011029434051620910233580554173793568000⟩, ⟨10, 45, 1430234818183801884140627741536753091347612277334889531473601061362440875677800011102893264001166604779511230382210486905806590449072⟩, ⟨11, 38, 410764630404505015632479975717111189606598323147169105813437973918869595928275549494691509744351699187455878861071898424560477589952000⟩, ⟨12, 30, 270729380278876570846046596156396600105650144651187059506833575749802008845610961005778052463483591440206359922909083449168868926848000⟩, ⟨13, 40, 116970877323582310227114536482559732377871636064563456105647670445998882025693681205441084788199499275647758618619445025753698847136000⟩, ⟨13, 43, 117374893893503498090568234107879433028527451331434703190842640294182077943162918844310389446904250240263839575439766402604188273936000⟩, ⟨14, 14, 64851333667647879550494150045171402426301046888959451794758871654914598529508088738734130843190152422600386671742387273915249812029000⟩, ⟨14, 15, 21547793870942401267655408535393643560792652012578373355534479267230747656162712031682007743897048659578323621577559124757914733696000⟩, ⟨14, 23, 7216119163389515056209019886663739108716509976462611157788098190526946900493441024737100222003867834407221142190769358757853634960000⟩, ⟨14, 26, 17933978911395634910854266351558032493386987803572282526314746850939697500662069104738473529795192536420203515764394820135505836352000⟩, ⟨15, 15, 324988292019742770470392890219062013749657644599619543187695136065339418197057660180537308236501320605554603900662442970588684716656000⟩, ⟨15, 21, 90914151233388956976380988221716087977135043985628636884368439559472985895798140240649029184570280303813892163830434051376853036297600⟩, ⟨15, 27, 480815333754426460516859913110007709471182355774269159460175383488974253829783354853160488965173405021927468058053685565986207034640000⟩, ⟨15, 33, 26355678467760476980478398185566703157511282751871428712658496216752595989148648853247418869800367409941853139721323468780219725720000⟩, ⟨15, 40, 249993481894196048714235764573011539153506545503244662457335738430771472918711773641052687048955399408547147284405400208268214977424000⟩, ⟨16, 20, 37859156951924167521369557864208170065083854400041193480183557506652846709118235588017762870619116008869414921882042300447821511887200⟩, ⟨16, 22, 56850337961280828030694408136398135430135216044692261711293766037419197987192887470617096267828798097930362713937236927218253595256000⟩, ⟨16, 23, 57852194892827941380969212017216978975858474139388790037134424953986372499326742022139502813530334575351016060404019695066333995692800⟩, ⟨16, 27, 131013876474852080989981167163672038902071353648997514333459639208773209985752672772784115786366406544688051638065082769997550270144000⟩, ⟨16, 28, 136090566182659784307815566070822107435230611667413187016339059698760083323022263174961118477669353776147388169222900908451973597488000⟩, ⟨16, 34, 35509278244563357123491447376084904336906235851073119402103198764860601051310896827382177588994481222112002961213501743868301555976960⟩, ⟨16, 35, 7223408172645464061316301724933096420947536754216613795321217481628489271100000056075218505056396993835915304960659024776800961864000⟩, ⟨16, 40, 100582551536082122212291144773596701106778908011544546810321858517770284567392453611009646353426810970771801793603138873307153016144000⟩, ⟨16, 51, 136090566182659784307815566070822107435230611667413187016339059698760083323022263174961118477669353776147388169222900908451973597488000⟩, ⟨17, 17, 173205895247678645441490889562604391158403884905064559566946891124228451371052519330206498398222814247878458355639399493389047524408000⟩, ⟨17, 21, 122488624227328121059902627738663992709871076648328070705547697950435742501373300698988339990024343986154614188904676460446912028384000⟩, ⟨17, 40, 134874796213796641333497311579104417258713927921561291769612673763059257431305305565695239041367381197282002079265429020586869040384000⟩, ⟨17, 43, 104517159790354753071815104189224264367710127959088081146147769868793756299531539272903738523162174964656589912546150966193558532816800⟩, ⟨17, 51, 41633547789596972654778547270761648207036658758036167868238387060208039189251027720460934054828479933650155678934209379107383626086000⟩, ⟨20, 20, 3607149604498869821287837935779957355227269299709683559832537355264668034496343029263286920557797237779347365402800723595981312608000⟩, ⟨20, 27, 102933566460197862873757299580296623998502398747586746583327349113205972113175000799071863697053657162161793095689391103069413706562000⟩, ⟨20, 28, 209486448606478885032188889434782591883369975289304156875480029008829590852702003733721984927462758761171824049659913255961133901392000⟩, ⟨20, 51, 21289016238189202605611509007989558869856204398760196002990002266558659854473342519799493780802209272766743618679723079788731386928000⟩, ⟨21, 27, 470512979402514345327308908435838162948778766617795902510923224979800810952827454632977958309751976735743345942731554515853584221808000⟩, ⟨21, 38, 92108145714878117762187117522939376186966085839098431365026186420479197718069410375141605552847938769342404818890120802520639098688000⟩, ⟨21, 40, 248028063406558048262362026063968574069142888601113754192257399248929620212479242431767566035645347917459542484003590767209497331041600⟩, ⟨22, 28, 231483091960384119976517784757393563917532622921253797001507686232071355601031215669832435792096329097261933241051408285332858569792000⟩, ⟨22, 40, 217440680090853235334617061622887757006976440590887530341989152186164012553898822133598451669902131263988601211450087131158013751104000⟩, ⟨22, 41, 520085388430473412414773724195182942308222646303596193263127658677251227519200004037415732364060583556185901957167449783929669254208000⟩, ⟨22, 42, 138077424810251766912711900119542445418285335131754464854079641370725560043822191273622260357461329279866357976380551329523114639896000⟩, ⟨22, 43, 74372210545557697975312642559911160750075838421414255636627255190846925535245600577350449728060663448534583979874945319101942703351744⟩, ⟨22, 44, 343665830545187569297594600471510200886184954165336441611754856257846222683315953588118524581057415258880510367913562804564978277640000⟩, ⟨23, 37, 3616270083903418164704494921711132974330245960391629662385843391561165298806068296088225699117993943816716132445538525678398458784000⟩, ⟨23, 51, 157906636017754776548521083139210049425434350416415468576400117180878624598944925083695068487438444943930808430523239036554788539428000⟩, ⟨25, 25, 169799567455611182592037996712125937785561274934735743462619304088691610811063015016781848694202427964690831004280697075575211651488000⟩, ⟨25, 33, 221776918009513583300287213086395257835547473384207553931033075970758237051304432101398006126763176057582437622557955248052287759508000⟩, ⟨25, 40, 20342508354911842991059256717699989264243938299073921125992137634257911798480744140413142704611778842596986865392490513977555444024000⟩, ⟨26, 26, 79551522431525075212555625860624136441819854478982021277229881519567717345392426653060335394147728313179914589306382111920603255747200⟩, ⟨26, 51, 1430234818183801884140627741536753091347612277334889531473601061362440875677800011102893264001166604779511230382210486905806590449072⟩, ⟨27, 27, 397699146334355964329259182016264676523256609068941648648099776993701176138386531584742341112586914282385678914569755426312367983248000⟩, ⟨27, 43, 168830416986283527638859935763191764577289813513393367964843295607708029169386173317373572479058452503483619100766836565609546933280000⟩, ⟨27, 44, 526148560057253542870386371238909168319587936221643299143138214283592239238983423773603221471931756162410867135424583265866673170384000⟩, ⟨28, 41, 52374796158843449278389184901345887852166083395362151856779757176652764461440563786866513893000467217277876042165454450071790636163200⟩, ⟨33, 34, 81360663309856993409197386494605714777259381045996709874246766963731666580473653326212491065934627217996147836113770213204566522552000⟩, ⟨33, 42, 57852194892827941380969212017216978975858474139388790037134424953986372499326742022139502813530334575351016060404019695066333995692800⟩, ⟨33, 44, 57852194892827941380969212017216978975858474139388790037134424953986372499326742022139502813530334575351016060404019695066333995692800⟩, ⟨33, 51, 157906636017754776548521083139210049425434350416415468576400117180878624598944925083695068487438444943930808430523239036554788539428000⟩, ⟨34, 36, 87565397031661339845344555604291005592710955755197318253485779267088216878232653740993465142928567639561912064216968586069791251984000⟩, ⟨34, 40, 81360663309856993409197386494605714777259381045996709874246766963731666580473653326212491065934627217996147836113770213204566522552000⟩, ⟨34, 48, 248028063406558048262362026063968574069142888601113754192257399248929620212479242431767566035645347917459542484003590767209497331041600⟩, ⟨34, 51, 127800220284492152590752544578842588977184802705351495585026113236065676144665441202361027532298724211572619797621962036261298489536000⟩, ⟨35, 38, 225425722141855888022164968847113373290145492061303142340887068244559371246341215807484774304763213532872909581008681642235756535104000⟩, ⟨36, 51, 91849942452170763201691689823461207701222806801323180920323003940707212199491743832295897688148314068408978097940123012299505808656000⟩, ⟨37, 37, 1801303297460707662645626878509764598674574656593059863316877911035819742667254422043946176323887411561097267483892300888925176888000⟩, ⟨37, 40, 279663343831901749927604149248419307978704207257831746855624437078309374202672903339991881590026201147109528576330212104854848716928000⟩, ⟨38, 40, 225425722141855888022164968847113373290145492061303142340887068244559371246341215807484774304763213532872909581008681642235756535104000⟩, ⟨38, 41, 154241009804135497309283383891218470635526814222390047511858937990067153259370589432664959843263065221319838570630542705528161715096000⟩, ⟨38, 44, 9023563521664365199625411618528410670962853484762709977751426254652623821311041079513522170354363437094708078121201810131271864032000⟩, ⟨38, 47, 3602606594921415325291253757019529197349149313186119726633755822071639485334508844087892352647774823122194534967784601777850353776000⟩, ⟨40, 41, 54722027826162854697554452719667074799386904524117512508555171043432520460715826511762872709609852704607386205928053412048252156312320⟩, ⟨40, 45, 1430234818183801884140627741536753091347612277334889531473601061362440875677800011102893264001166604779511230382210486905806590449072⟩, ⟨40, 51, 250327690797779040110590935315030479652448003504878311035809397638666724402153328453014071795495895002350481469148406612991736915856000⟩, ⟨42, 42, 26526766334166340973241936473633751307838249347787750197346542096366755035755177949358144000021637182927565323935897747866582821312000⟩, ⟨42, 43, 226393953632109343469496351047274986821355712241452363022203183079984359717842715325332350834355517841982933452460453957451796980632000⟩, ⟨42, 44, 227233569244155439536361416879671051896349614156010486308889888253845746603014955035039116710465722254688700154182974555128149884432000⟩, ⟨44, 44, 259460291764586679989677149080575588799902787153697764948178468018718277558570662708475597724735711057425329587814220468914521447648000⟩, ⟨47, 47, 17128560696811998612462607683074887321528290746525623131420371992364561385362874384465787592828342572209715333918688465937803478432000⟩, ⟨48, 51, 450084860546876250820570352873956290807856056573589139838731912950680407148605924546634174088086420583026012192647379103033433617197000⟩, ⟨49, 51, 45971833441622203418805891692252777936173251771478592083080034115221313861072143214021569200037498010770003833713908507686640407291600⟩, ⟨51, 51, 185930526363894244938281606399777901875189596053535639091568137977117313838114001443376124320151658621336459949687363297754856758379360⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨11576, 2⟩, 226608633530420558266437122685043996291439867317995484207505622709373749133365716044873997672912111406623857281337245977283641603619200, leaf37_low0, leaf37_high0⟩, ⟨⟨11576, 6⟩, 1430234818183801884140627741536753091347612277334889531473601061362440875677800011102893264001166604779511230382210486905806590449072, leaf37_low1, leaf37_high1⟩, ⟨⟨13831, 7⟩, 217339604724009109844899313664898754077333238222458703312164867167821897774567648746027897960961591902768863440433946539607864234908000, leaf37_low2, leaf37_high2⟩, ⟨⟨13831, 3⟩, 35245734819056077559885767949673552186257630699562777040205473626311772552371206499293089514944442919339446663115433529455674732208000, leaf37_low3, leaf37_high3⟩, ⟨⟨9246, 5⟩, 160842283853084666132683604891674548310315823911972141356457892237010991531571776331306629468708923580496301542431609332295779741792000, leaf37_low4, leaf37_high4⟩, ⟨⟨9735, 3⟩, 101410292731858813300924705390136527259366151693671873869766334424231749131188753843481429476855333835222067679912235012881151890032000, leaf37_low5, leaf37_high5⟩, ⟨⟨3384, 6⟩, 126793866860266124480552104746166054197483357919759710237021370688159652099095745665150112056841011062013406948777525434911931777400000, leaf37_low6, leaf37_high6⟩, ⟨⟨2424, 10⟩, 69682573358528715427070779124811356460297796703283290205778370833736461665179050480043520779593988052594944232994420799308481873280000, leaf37_low7, leaf37_high7⟩, ⟨⟨9246, 0⟩, 226875405242446601128416833598541755111947070788385477661407242316871650161108683433256380570388700436621288420757933614211549181632000, leaf37_low8, leaf37_high8⟩, ⟨⟨2544, 3⟩, 55868547585304761099243271153779417630766104583394122323187541459470346706164062933706768125045570499199657436805097144758069939416875, leaf37_low9, leaf37_high9⟩, ⟨⟨6640, 3⟩, 153297688608069985301275949491966693941477256635666608846657354353556946765921551931210908570250468471236095388743199280667981188384000, leaf37_low10, leaf37_high10⟩, ⟨⟨5767, 6⟩, 1430234818183801884140627741536753091347612277334889531473601061362440875677800011102893264001166604779511230382210486905806590449072, leaf37_low11, leaf37_high11⟩, ⟨⟨7105, 5⟩, 54457838768521514626597048274946510492193653846418639474946733799371496268292986394699342717479289560742912579683365232886423283632000, leaf37_low12, leaf37_high12⟩] }

def tree37 : ProofTree 38 := .leaf leaf37_data

theorem checked37 : CheckTree geSystem36 graph tree37 := by decide +kernel

def normal38 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1]

def beta38 : ℤ := 20

def geSystem38 : LinearSystem 39 := leSystem36.append normal38 beta38

def leSystem38 : LinearSystem 39 := leSystem36.append (fun i => -normal38 i) (-beta38)

def leaf39_low0 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf39_high0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf39_low1 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf39_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf39_low2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf39_high2 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf39_low3 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf39_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf39_low4 : Dual 39 := { den := 3, massCoeff := 0, terms := 9, row := tab [0, 3, 11, 20, 22, 24, 26, 37, 38], coeff := tab [3, 1, 1, 1, 1, 1, 1, 1, 1] }

def leaf39_high4 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf39_low5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf39_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 24, 28], coeff := tab [1, 1, 1] }

def leaf39_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf39_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf39_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf39_high7 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf39_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf39_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf39_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf39_high9 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf39_low10 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf39_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf39_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf39_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf39_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf39_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf39_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf39_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf39_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf39_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf39_data : Leaf 39 := {
  den := 21445795
  productCount := 70
  products := tab [⟨0, 42, 1274540⟩, ⟨3, 52, 865558⟩, ⟨4, 36, 4754608⟩, ⟨4, 40, 397654⟩, ⟨6, 40, 936640⟩, ⟨10, 17, 1006198⟩, ⟨10, 43, 655900⟩, ⟨10, 47, 1521240⟩, ⟨10, 51, 5731512⟩, ⟨11, 22, 2084364⟩, ⟨11, 38, 1914546⟩, ⟨12, 28, 192556⟩, ⟨12, 30, 726672⟩, ⟨12, 34, 1792400⟩, ⟨12, 35, 1264582⟩, ⟨12, 43, 2137962⟩, ⟨14, 15, 4404528⟩, ⟨14, 22, 186570⟩, ⟨14, 23, 1103078⟩, ⟨14, 26, 3301450⟩, ⟨14, 50, 397654⟩, ⟨15, 15, 2709322⟩, ⟨15, 27, 6310310⟩, ⟨15, 33, 4404528⟩, ⟨15, 38, 292490⟩, ⟨15, 40, 1196954⟩, ⟨16, 28, 3426734⟩, ⟨16, 52, 292490⟩, ⟨17, 17, 3177562⟩, ⟨17, 25, 425546⟩, ⟨17, 27, 516730⟩, ⟨17, 43, 3426734⟩, ⟨17, 44, 1674778⟩, ⟨19, 38, 1395568⟩, ⟨19, 52, 4441462⟩, ⟨20, 25, 1198678⟩, ⟨20, 40, 2100170⟩, ⟨20, 52, 1047154⟩, ⟨21, 27, 1945406⟩, ⟨22, 22, 5122892⟩, ⟨22, 23, 2270934⟩, ⟨22, 33, 2270934⟩, ⟨22, 38, 134332⟩, ⟨22, 41, 4095016⟩, ⟨22, 44, 901272⟩, ⟨24, 38, 1009698⟩, ⟨25, 25, 1966612⟩, ⟨25, 26, 3175536⟩, ⟨25, 30, 133056⟩, ⟨25, 33, 3175536⟩, ⟨25, 34, 547968⟩, ⟨25, 40, 4348276⟩, ⟨25, 46, 1945406⟩, ⟨25, 50, 1044134⟩, ⟨25, 52, 511542⟩, ⟨26, 50, 397654⟩, ⟨27, 27, 2599836⟩, ⟨27, 38, 4754608⟩, ⟨27, 41, 2268686⟩, ⟨27, 44, 2599836⟩, ⟨28, 41, 1945406⟩, ⟨33, 42, 1461294⟩, ⟨33, 50, 397654⟩, ⟨37, 38, 329946⟩, ⟨37, 46, 2235018⟩, ⟨38, 47, 1047154⟩, ⟨40, 40, 936640⟩, ⟨43, 47, 1289506⟩, ⟨44, 47, 355850⟩, ⟨45, 47, 2735834⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 7⟩, 1445459, leaf39_low0, leaf39_high0⟩, ⟨⟨9735, 3⟩, 2302526, leaf39_low1, leaf39_high1⟩, ⟨⟨9246, 0⟩, 2561484, leaf39_low2, leaf39_high2⟩, ⟨⟨11576, 2⟩, 2711445, leaf39_low3, leaf39_high3⟩, ⟨⟨3384, 6⟩, 2231989, leaf39_low4, leaf39_high4⟩, ⟨⟨12935, 6⟩, 111276, leaf39_low5, leaf39_high5⟩, ⟨⟨11294, 5⟩, 124586, leaf39_low6, leaf39_high6⟩, ⟨⟨2424, 10⟩, 669822, leaf39_low7, leaf39_high7⟩, ⟨⟨2544, 3⟩, 1480067, leaf39_low8, leaf39_high8⟩, ⟨⟨6640, 3⟩, 1601217, leaf39_low9, leaf39_high9⟩, ⟨⟨4803, 2⟩, 2246844, leaf39_low10, leaf39_high10⟩, ⟨⟨7105, 5⟩, 687101, leaf39_low11, leaf39_high11⟩, ⟨⟨7105, 1⟩, 667147, leaf39_low12, leaf39_high12⟩, ⟨⟨7105, 4⟩, 848016, leaf39_low13, leaf39_high13⟩, ⟨⟨5057, 5⟩, 1756816, leaf39_low14, leaf39_high14⟩] }

def tree39 : ProofTree 39 := .leaf leaf39_data

theorem checked39 : CheckTree geSystem38 graph tree39 := by decide +kernel

def normal40 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1]

def beta40 : ℤ := 20

def geSystem40 : LinearSystem 40 := leSystem38.append normal40 beta40

def leSystem40 : LinearSystem 40 := leSystem38.append (fun i => -normal40 i) (-beta40)

def leaf41_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf41_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf41_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf41_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf41_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf41_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf41_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf41_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [39], coeff := tab [1] }

def leaf41_low4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf41_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf41_low5 : Dual 40 := { den := 5, massCoeff := -1, terms := 10, row := tab [0, 1, 3, 9, 20, 22, 24, 26, 37, 39], coeff := tab [3, 1, 1, 1, 1, 2, 1, 1, 1, 1] }

def leaf41_high5 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf41_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf41_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf41_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf41_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf41_low8 : Dual 40 := { den := 2, massCoeff := -1, terms := 4, row := tab [12, 23, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf41_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf41_low9 : Dual 40 := { den := 5, massCoeff := -1, terms := 9, row := tab [13, 14, 23, 24, 31, 33, 34, 38, 39], coeff := tab [5, 1, 1, 1, 1, 1, 1, 1, 4] }

def leaf41_high9 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf41_low10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf41_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf41_low11 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf41_high11 : Dual 40 := { den := 2, massCoeff := 1, terms := 4, row := tab [12, 23, 38, 39], coeff := tab [1, 1, 1, 1] }

def leaf41_low12 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 33, 39], coeff := tab [1, 1, 1] }

def leaf41_high12 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf41_low13 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [30, 38, 39], coeff := tab [1, 1, 1] }

def leaf41_high13 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf41_low14 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf41_high14 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf41_low15 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf41_high15 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [37], coeff := tab [1] }

def leaf41_data : Leaf 40 := {
  den := 77388949
  productCount := 79
  products := tab [⟨0, 47, 3699642⟩, ⟨1, 44, 520078⟩, ⟨5, 27, 5003832⟩, ⟨5, 40, 4975870⟩, ⟨5, 47, 1084564⟩, ⟨9, 21, 8571188⟩, ⟨9, 44, 2649186⟩, ⟨10, 27, 8896112⟩, ⟨10, 38, 13999910⟩, ⟨10, 43, 11087864⟩, ⟨10, 53, 19170452⟩, ⟨11, 20, 4038774⟩, ⟨11, 28, 4975870⟩, ⟨11, 38, 3669010⟩, ⟨12, 22, 1921422⟩, ⟨13, 47, 3393788⟩, ⟨13, 53, 9478614⟩, ⟨14, 22, 5944180⟩, ⟨14, 23, 4848618⟩, ⟨14, 38, 4047446⟩, ⟨15, 15, 10769802⟩, ⟨15, 27, 16556594⟩, ⟨15, 36, 16649096⟩, ⟨15, 50, 15141096⟩, ⟨16, 28, 9241374⟩, ⟨16, 40, 11425546⟩, ⟨17, 17, 7034632⟩, ⟨17, 25, 1084564⟩, ⟨17, 27, 1822892⟩, ⟨17, 44, 9198784⟩, ⟨17, 48, 7256100⟩, ⟨18, 47, 4078688⟩, ⟨18, 53, 5249962⟩, ⟨19, 20, 2100550⟩, ⟨19, 38, 3073370⟩, ⟨19, 53, 7442006⟩, ⟨20, 28, 16731566⟩, ⟨20, 35, 4570960⟩, ⟨20, 40, 6036728⟩, ⟨20, 44, 7375892⟩, ⟨22, 29, 20179654⟩, ⟨22, 46, 2786210⟩, ⟨22, 47, 4708714⟩, ⟨22, 49, 2317918⟩, ⟨22, 50, 2494488⟩, ⟨22, 51, 5944180⟩, ⟨23, 23, 10397558⟩, ⟨23, 36, 914284⟩, ⟨25, 25, 14150048⟩, ⟨25, 34, 241900⟩, ⟨25, 35, 5933182⟩, ⟨25, 47, 3133162⟩, ⟨26, 26, 417432⟩, ⟨26, 29, 7753032⟩, ⟨26, 46, 8634298⟩, ⟨27, 27, 14646710⟩, ⟨27, 38, 16696048⟩, ⟨27, 40, 12609212⟩, ⟨28, 28, 199540⟩, ⟨28, 35, 4975870⟩, ⟨28, 41, 5244622⟩, ⟨28, 42, 3108666⟩, ⟨28, 44, 3138350⟩, ⟨33, 42, 42006⟩, ⟨34, 47, 9901346⟩, ⟨34, 52, 16145430⟩, ⟨34, 53, 23766226⟩, ⟨36, 46, 5444162⟩, ⟨36, 50, 7193012⟩, ⟨38, 40, 2864828⟩, ⟨38, 43, 11087864⟩, ⟨38, 47, 6084826⟩, ⟨40, 40, 20207722⟩, ⟨42, 43, 12816402⟩, ⟨42, 44, 1825528⟩, ⟨46, 48, 199540⟩, ⟨46, 53, 63110⟩, ⟨48, 50, 4776330⟩, ⟨52, 53, 5627684⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 7⟩, 9239232, leaf41_low0, leaf41_high0⟩, ⟨⟨11576, 2⟩, 9140438, leaf41_low1, leaf41_high1⟩, ⟨⟨13831, 3⟩, 2969099, leaf41_low2, leaf41_high2⟩, ⟨⟨13443, 2⟩, 228571, leaf41_low3, leaf41_high3⟩, ⟨⟨9246, 5⟩, 5744317, leaf41_low4, leaf41_high4⟩, ⟨⟨3384, 6⟩, 5224561, leaf41_low5, leaf41_high5⟩, ⟨⟨9276, 1⟩, 3093749, leaf41_low6, leaf41_high6⟩, ⟨⟨4803, 2⟩, 1596921, leaf41_low7, leaf41_high7⟩, ⟨⟨9735, 3⟩, 700672, leaf41_low8, leaf41_high8⟩, ⟨⟨9742, 0⟩, 7323355, leaf41_low9, leaf41_high9⟩, ⟨⟨4743, 6⟩, 3417044, leaf41_low10, leaf41_high10⟩, ⟨⟨6640, 3⟩, 3616477, leaf41_low11, leaf41_high11⟩, ⟨⟨11064, 6⟩, 1324593, leaf41_low12, leaf41_high12⟩, ⟨⟨3056, 3⟩, 8032476, leaf41_low13, leaf41_high13⟩, ⟨⟨7105, 1⟩, 9498047, leaf41_low14, leaf41_high14⟩, ⟨⟨7136, 0⟩, 6239397, leaf41_low15, leaf41_high15⟩] }

def tree41 : ProofTree 40 := .leaf leaf41_data

theorem checked41 : CheckTree geSystem40 graph tree41 := by decide +kernel

def normal42 : IVec := tab [0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta42 : ℤ := 20

def geSystem42 : LinearSystem 41 := leSystem40.append normal42 beta42

def leSystem42 : LinearSystem 41 := leSystem40.append (fun i => -normal42 i) (-beta42)

def leaf43_low0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf43_high0 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf43_low1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf43_high1 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf43_low2 : Dual 41 := { den := 5, massCoeff := -1, terms := 9, row := tab [0, 13, 21, 23, 26, 33, 38, 39, 40], coeff := tab [1, 5, 1, 1, 1, 1, 2, 1, 4] }

def leaf43_high2 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf43_low3 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf43_high3 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf43_low4 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf43_high4 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf43_low5 : Dual 41 := { den := 5, massCoeff := -1, terms := 9, row := tab [0, 2, 11, 13, 19, 23, 26, 38, 40], coeff := tab [1, 2, 1, 2, 1, 3, 1, 3, 1] }

def leaf43_high5 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_low6 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_high6 : Dual 41 := { den := 5, massCoeff := 4, terms := 9, row := tab [0, 13, 19, 23, 26, 33, 38, 39, 40], coeff := tab [1, 5, 1, 1, 1, 1, 1, 2, 4] }

def leaf43_low7 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf43_high7 : Dual 41 := { den := 5, massCoeff := 4, terms := 9, row := tab [0, 2, 11, 13, 19, 23, 26, 38, 40], coeff := tab [1, 2, 1, 2, 1, 3, 1, 3, 1] }

def leaf43_low8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf43_high8 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf43_low9 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf43_high9 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf43_low10 : Dual 41 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf43_high10 : Dual 41 := { den := 2, massCoeff := 1, terms := 6, row := tab [0, 22, 24, 31, 37, 40], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf43_low11 : Dual 41 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf43_high11 : Dual 41 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf43_data : Leaf 41 := {
  den := 260972749642475367744194814547384151027959946309861064267177298769709910389989984747588885823019460627421635763440295894256788
  productCount := 92
  products := tab [⟨5, 38, 498042096733555974678674802296781683891454433930208477822228812421457459749506711408246673987696820061531609522473591190800⟩, ⟨11, 20, 53806117943470433127689070041297732790690007797081883489354527973047159389123113161489829206953071669448025748498503035947200⟩, ⟨11, 28, 24547064926135065761885575899340388340709506654500770322762921071623913214188558508814375674363908616498062893097757791562400⟩, ⟨11, 35, 4970934451207301537745249455305020997316611873893890331025674242073213503023647938627071565134345404042715493138593557790080⟩, ⟨11, 38, 20468553622618300449539262463020674694833107716033666068929246879124996777156197394346765268200245781352357912923620532076800⟩, ⟨11, 40, 17584775776858907430614894704065235074734109385443930573766167686353940569654864836490865720459935502815731683231471850681600⟩, ⟨11, 44, 83092204157352343324134270261396912033970876995614256460653271913480377179599308278596258078713980749183876442494419362441600⟩, ⟨13, 51, 8949727664210676636887023196279615993111183929335707900509187164226464640217473140532279052453811169829991885794792928120000⟩, ⟨14, 35, 17717504901780152728569077187027528967500034064291526546820866449958196751602635084005663330777001738262339165911409148637120⟩, ⟨14, 36, 26580691162705709611554458892950459499540216270127052464512285877752599981445895227380868785787819174395075900810534996516400⟩, ⟨14, 38, 47257464681409954483834905294690300967732925044383133079412997693223049991582923308434389811783945834379058775986494160882720⟩, ⟨14, 45, 8444461066958474492086498496877943990048635733386770554631441990578918161916135365695448999322982754941592960223881968356800⟩, ⟨14, 47, 18382377666417609208417598039094874872680960664933116325511164619833174800402283999298615766478662566710788883378043412745600⟩, ⟨14, 48, 1929567901577695606148802930894740128348407566576186634963755251082023725757793100021598943952333705820647418778381972524800⟩, ⟨14, 51, 741403575819270825942118171600890915792960577782469438576272436672851445763470218119094480595321402591598191448227732340850⟩, ⟨14, 53, 1393099957411298918496222044858613535724851192416882076755415824068560723712143327996020945744945553624070623077096949024800⟩, ⟨15, 51, 46127580436959474062437008281512754557105980406236697299446045614142757466353994207562515200350951977800835248829862990480400⟩, ⟨16, 16, 27491332591802991812975396653782590159492093115637205057712464001970182985935679067110399494122066014197658754709358288816800⟩, ⟨16, 25, 2439009894283956361977809312182370115505814237190927498867737361764894475782630997924497730556571343105070685885758521345600⟩, ⟨16, 28, 13436879451919050209294224071119121402929628778117066255203839126885545653196073518314023538478136175115463790091449977436000⟩, ⟨16, 33, 72223053450971200830380106911670043443571006237562976379262557738028840372419163945517743263201913748271779170658984307659360⟩, ⟨16, 47, 12145570750414021358631740166750633045352938916226420588037073998382941106731407105416383090229799778970715957280752159397600⟩, ⟨17, 45, 56353520756036585273457259269580881802720366133895229012522582992556320514936101198003781859938147810842216343981688514554400⟩, ⟨17, 54, 10112258607895628314489218340523626917044970503524829063859978152652662342216511827460436194349301753380486807949597923075200⟩, ⟨18, 54, 29992541073142561890052493915030667733809557463009032333091474811314874008915069838656622092620285516183100568675767846815520⟩, ⟨19, 38, 13791312044508062193134685988803564352311331723303171345223669391117756974852193976069009525220287553898997252305244321917600⟩, ⟨20, 20, 6895656022254031096567342994401782176155665861651585672611834695558878487426096988034504762610143776949498626152622160958800⟩, ⟨20, 28, 13791312044508062193134685988803564352311331723303171345223669391117756974852193976069009525220287553898997252305244321917600⟩, ⟨20, 40, 83576403092354165833475139344100430507570101495478373075870711043121435704245733678879741448927139928507432490527489827514000⟩, ⟨20, 47, 26660233010164017895398755591732377085494882070543282422356765940744533259689825777540196532644474499548048473416406992688000⟩, ⟨21, 27, 64729786210110826126348080997721877750490920365763945944359911636445486855317777783500154337330107967997171234472040127522400⟩, ⟨21, 38, 8835881068046835865157819467108078435375356051540530576309239583854442381432602744597092141169876353014258494454331958828800⟩, ⟨21, 45, 130028106614962386355147571478890130132036227944029810094971109643913922961565234033548105858218149856627302978493398309720000⟩, ⟨21, 47, 21600893371166863523394686188804335330400310887824379859060045587387401581973537706280644596804228972803860821113229607119900⟩, ⟨21, 54, 67973000441103890460463886782561572544278771676423540862506942318227848609159396407744672920005067215199480073180565754801600⟩, ⟨22, 33, 26843046036519428303824347058647113385509704119027007787538640907195352916327698868586186451725465181830663662948405212066432⟩, ⟨22, 40, 14229774192387313562247851494193762396898698112291670794920823212041641707128763183092762113934194858900903129213531176880000⟩, ⟨22, 43, 45235503505986443993481770043275691075581168052434402012333635602866242877515196241506351242722543176788710987561201375889728⟩, ⟨25, 33, 12556619208673840360299280971300394391791311528008949243195542542558149843463506008820658667455742454295155845801973974001600⟩, ⟨25, 54, 31944365653660036111412094860320790671280522206006639504296136112995076937463442490849377926764973744012204480497191387765760⟩, ⟨26, 54, 25168565935504247739904190697927833063336691577350236922873964876627866301187471193278284273527512321272531945741903088236800⟩, ⟨27, 43, 111172000141831091170421299258897884846767277416999801555735206142637376563384804322346117460928284078548527003328376262779840⟩, ⟨27, 45, 46474832369164154787823736345831189461213528820994248642808529728972167339912872850862689632934119702180182521466987714955200⟩, ⟨27, 51, 59911112030626461742476549174364300541577314381575703478798014978833111059578881856469903989645010263267223085874094832620225⟩, ⟨28, 33, 22617751752993221996740885021637845537790584026217201006166817801433121438757598120753175621361271588394355493780600687944864⟩, ⟨28, 40, 22617751752993221996740885021637845537790584026217201006166817801433121438757598120753175621361271588394355493780600687944864⟩, ⟨28, 43, 20686968066762093289702028983205346528466997584954757017835504086676635462278290964103514287830431330848495878457866482876400⟩, ⟨30, 54, 4179299872233896755488666134575840607174553577250646230266247472205682171136429983988062837234836660872211869231290847074400⟩, ⟨32, 44, 14583844456115539070296724504902230720068589247673987074112088401376560203723790643472070253592675119213555012958079629104720⟩, ⟨33, 33, 16925919341780517679426697805959404074573531380566300787768415688507208873417624768402132817934818626887526735686840055371200⟩, ⟨33, 37, 5103795150359517550162169421189966147831593025673322862689333071229016471487774122123623021568835731008655085849598991864000⟩, ⟨33, 40, 28748215334771840438247740948598780231262379828635267043163502322719550194525174237338965382053778677886519858387359738721600⟩, ⟨33, 47, 66320140326750879426848748921024908850337965347247695257991049912808467280439263339603751821965647841064941851527275436852800⟩, ⟨34, 52, 9835705729461683319031115442343477475846311182641805617293262476463958878470157667509595119455520114783011183031764891356000⟩, ⟨36, 38, 10108150160465551542422118170558625443487124497090569247068052376046763373225903818863147284736212925474183793265978097266800⟩, ⟨36, 45, 92985715028465993470764078046293922185098975052838654427421435822310699644795296734318162218395402263857854518710161845720320⟩, ⟨36, 52, 22449381392549103718849513669119449665300827817585311172374012706137093239461635851864194165122850211805811904496874131955200⟩, ⟨36, 54, 69334234508072085741664611159275664813794400472749533044327284194698116075648649515919568854822830423018746915455940962800000⟩, ⟨37, 37, 13899705299707373049836580678013224473474982658252209648438638030144936670139493828389284349247938643369440876194599921103240⟩, ⟨37, 52, 10081779309153881430029686395279223049193459512450357045540481699569017452324451531155898455777438940318421323004597861412000⟩, ⟨38, 41, 46905471351258189462280699927208945739498048943912712779372279894132521295261381600620646604087943726483367033726499441097600⟩, ⟨38, 43, 28855668277739945511789496838112073106374478682603558506929523649107922285844590473005927621999370882004055789438665042781440⟩, ⟨38, 44, 14583844456115539070296724504902230720068589247673987074112088401376560203723790643472070253592675119213555012958079629104720⟩, ⟨38, 48, 17475941430025669468635642616306714443691213619158208195012136007288641221567512284235798471175433061087671655565367976605750⟩, ⟨38, 54, 28150755061564191766736263571444995178331701125953661931728516884837202103100290515384907181994944626320581076308342324414000⟩, ⟨39, 44, 8757518747932326534618308604144751757017520918772793368417714688216231842575218683822860978844064889672569241267656435704000⟩, ⟨39, 54, 38588716235412650217710247003805406701513128867714071983728878631647207779496281232222748869539619990309689000678841008584000⟩, ⟨40, 40, 23233056444209735540742278704215235331970628056949188650799873820421452134558696005839331430948022879260618448114219280768880⟩, ⟨40, 44, 57640219399543044190447828728411994305732855219208012467692265975649165452652121907665183326016729865412064500072648385140800⟩, ⟨43, 44, 34124394003830212636527566840281124825561288049613333327397644871290113497725488077945127237623589549297690309510107335795200⟩, ⟨44, 44, 34530918706859880911054786292576863416474174085827787795674530994554383875965798657638436063146979524266191593558168989228800⟩, ⟨44, 52, 5826682861432765315982240107716519911660775962642956057812115224991810187151690738872507504373101692752771685553169299524800⟩, ⟨44, 53, 2669052872949374973391625417763207296854658080016889978874580772022265204748492785228740130143157049329753489213619836427060⟩, ⟨45, 47, 32476771747887703379935629774659470515801864242773416829367738381544994886421166532363534225544389973079074555172144577561856⟩, ⟨45, 48, 37688351799684786181951380407046923501453603648800408299942611930704949787910900243133042588518572443457372914599827178612800⟩, ⟨45, 51, 18782223920754860923866993680555903200088334637155892443932235062378903292674578859017060175081475532320487516688435885968200⟩, ⟨45, 52, 35728591368052479802543980460004838418213147843612336754247033614901222052982469558882076874403107591557017606933641196616200⟩, ⟨45, 54, 3917624437585431061791146366334499804467191228559561375202104700017284313872563184887963444808534339791170120169850003685600⟩, ⟨47, 47, 10100460430408141461370446722730128961597822766777073188302690601702110072827862051028333174972244714804366993118951868208400⟩, ⟨47, 48, 13078426631308504045776225787875396929158739668217410779805589406821324820028048676797876213508357498107827778075342959561600⟩, ⟨47, 49, 22417002477079080973101173024404373535975874700540716973567704033964780124212412338616313115846230716308015060403849794264880⟩, ⟨47, 51, 81127750638541699392426870511756240572403155054571062268676056732427269670826085195550974311259475168091501094004863170271200⟩, ⟨47, 52, 62950106277561554927992113556726311356927639457583538464716038356436240088290377986431915365746755889377297108564189327287104⟩, ⟨48, 48, 20686968066762093289702028983205346528466997584954757017835504086676635462278290964103514287830431330848495878457866482876400⟩, ⟨48, 52, 52287355730119355270698036158859994798902127556516851753208887306913721820368424460824649042836000194119520679157280641116400⟩, ⟨48, 54, 85311519874685309494338298410527894840154404470241007508671657595856495188098951001885983378184955434208948308106138403866304⟩, ⟨49, 52, 4454749223699288718036283295650303311962255306618991335058570088913406126465004553819424019963922623822063670949237469996800⟩, ⟨50, 54, 924347315307142847927835642515396466443171629443078780562625375592126477834975856356273638144816294140174368558829380580800⟩, ⟨51, 51, 6504026384757216965274158165819653641348837965842473330313966298039718602087015994465327281484190248280188495695356056921600⟩, ⟨51, 52, 13111136919751315658765879245152597247707092322889985861138291511688320304027683857263986604211999540567210122452869371922400⟩, ⟨52, 52, 11735450176565417441893228103798256208868446661601743233310076770633228880264607820848707495847143057723969659925694641249600⟩, ⟨52, 53, 8284890752012169229575415758841701662194353123156483885042790403455355838372746564378452608557242340071192488564322596316800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨9246, 0⟩, 22037809400352370150670605918518926421436979307596247134213822473191246530071505861246683938762264624589372019581098106202688, leaf43_low0, leaf43_high0⟩, ⟨⟨9246, 5⟩, 51476534511928822116788535070417820648817666538144300102249814685689355426953601933259697515095342888194634063120986039959200, leaf43_low1, leaf43_high1⟩, ⟨⟨9231, 4⟩, 4092476191735806151400642645652203655812530282186465803287120229451107618593051529689959400728818743376542007318564660062400, leaf43_low2, leaf43_high2⟩, ⟨⟨13831, 3⟩, 11224690696274551859424756834559724832650413908792655586187006353068546619730817925932097082561425105902905952248437065977600, leaf43_low3, leaf43_high3⟩, ⟨⟨11576, 2⟩, 48932636004071874512179799325658800442335398133642982946033980820408195420389034395860235719291212571045480635583030334496100, leaf43_low4, leaf43_high4⟩, ⟨⟨9735, 3⟩, 21160058812571621410672345654338940731820712706440208841528207922338679100708771630642264094828632463154802437008877982484800, leaf43_low5, leaf43_high5⟩, ⟨⟨6640, 9⟩, 35390892016747635948077591230704225578721530189135849639367572049542987440005319563051433425684741735304115739193247612527200, leaf43_low6, leaf43_high6⟩, ⟨⟨6640, 3⟩, 10991348044111176996256369610947117161993264375591512368007632840869227481037709669912450355953101743820151157884741155048800, leaf43_low7, leaf43_high7⟩, ⟨⟨12935, 10⟩, 15778359050083635473496106191264425777455992949179518886266499256882932823986790615351950252089064916096890168668449926480000, leaf43_low8, leaf43_high8⟩, ⟨⟨2424, 10⟩, 14694485286508070424078017815513153285986606046139033917727922168290749375492202521279350065853216988301946136811720821170000, leaf43_low9, leaf43_high9⟩, ⟨⟨12935, 6⟩, 19487467550898452547063868954450057088370370464256068553011851090266835983094724764446188729108912103638697972596807237148800, leaf43_low10, leaf43_high10⟩, ⟨⟨7105, 1⟩, 5705992077191350154086175295358755402558481408756220489295868879710046569926454336916575243062726743996097473424334952699200, leaf43_low11, leaf43_high11⟩] }

def tree43 : ProofTree 41 := .leaf leaf43_data

theorem checked43 : CheckTree geSystem42 graph tree43 := by decide +kernel

def normal44 : IVec := tab [1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta44 : ℤ := 20

def geSystem44 : LinearSystem 42 := leSystem42.append normal44 beta44

def leSystem44 : LinearSystem 42 := leSystem42.append (fun i => -normal44 i) (-beta44)

def leaf45_low0 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf45_high0 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf45_low1 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf45_high1 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf45_low2 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf45_high2 : Dual 42 := { den := 7, massCoeff := 6, terms := 9, row := tab [8, 23, 24, 33, 34, 38, 39, 40, 41], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf45_low3 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf45_high3 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf45_low4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf45_high4 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf45_low5 : Dual 42 := { den := 1, massCoeff := -1, terms := 5, row := tab [23, 30, 32, 38, 41], coeff := tab [1, 1, 1, 1, 1] }

def leaf45_high5 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf45_low6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf45_high6 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf45_low7 : Dual 42 := { den := 7, massCoeff := -1, terms := 9, row := tab [14, 23, 24, 33, 34, 38, 39, 40, 41], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf45_high7 : Dual 42 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf45_low8 : Dual 42 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 24, 41], coeff := tab [1, 1, 1] }

def leaf45_high8 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf45_low9 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf45_high9 : Dual 42 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf45_low10 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf45_high10 : Dual 42 := { den := 7, massCoeff := 6, terms := 9, row := tab [14, 23, 24, 33, 34, 38, 39, 40, 41], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf45_low11 : Dual 42 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf45_high11 : Dual 42 := { den := 7, massCoeff := 6, terms := 9, row := tab [14, 23, 24, 33, 34, 38, 39, 40, 41], coeff := tab [7, 1, 1, 1, 1, 1, 1, 1, 6] }

def leaf45_data : Leaf 42 := {
  den := 642740894
  productCount := 82
  products := tab [⟨1, 33, 19168254⟩, ⟨4, 15, 44791054⟩, ⟨4, 45, 28478436⟩, ⟨5, 15, 4153996⟩, ⟨5, 55, 61974726⟩, ⟨6, 27, 45228954⟩, ⟨6, 28, 27574236⟩, ⟨6, 40, 45621630⟩, ⟨7, 22, 82731328⟩, ⟨9, 22, 39018190⟩, ⟨10, 51, 18304574⟩, ⟨10, 55, 129092056⟩, ⟨11, 23, 21906658⟩, ⟨11, 46, 69705262⟩, ⟨13, 30, 4469986⟩, ⟨13, 47, 9045882⟩, ⟨13, 55, 58756588⟩, ⟨14, 15, 74923696⟩, ⟨14, 23, 46011112⟩, ⟨14, 53, 286875394⟩, ⟨15, 15, 112990844⟩, ⟨15, 33, 115676746⟩, ⟨15, 36, 41541126⟩, ⟨15, 45, 229905886⟩, ⟨15, 55, 141550760⟩, ⟨16, 17, 50254196⟩, ⟨16, 46, 69705262⟩, ⟨17, 18, 91700252⟩, ⟨17, 19, 50947202⟩, ⟨17, 26, 2539812⟩, ⟨17, 36, 91237394⟩, ⟨17, 45, 24438454⟩, ⟨17, 52, 30081944⟩, ⟨17, 53, 143557956⟩, ⟨17, 54, 42655188⟩, ⟨17, 55, 181902360⟩, ⟨19, 28, 50947202⟩, ⟨19, 38, 75465284⟩, ⟨20, 23, 69665634⟩, ⟨20, 27, 35183548⟩, ⟨20, 35, 29120830⟩, ⟨20, 40, 229323284⟩, ⟨20, 44, 85437744⟩, ⟨20, 54, 69665634⟩, ⟨21, 22, 141135130⟩, ⟨22, 29, 14902694⟩, ⟨22, 33, 40753050⟩, ⟨22, 44, 9079634⟩, ⟨22, 45, 10961266⟩, ⟨22, 49, 9748150⟩, ⟨22, 55, 51966760⟩, ⟨23, 46, 4327074⟩, ⟨23, 55, 2621804⟩, ⟨25, 26, 33426932⟩, ⟨25, 33, 46123058⟩, ⟨25, 35, 33426932⟩, ⟨25, 37, 65378188⟩, ⟨26, 46, 24203626⟩, ⟨26, 50, 41174562⟩, ⟨27, 38, 54266584⟩, ⟨27, 54, 12696126⟩, ⟨27, 55, 112191664⟩, ⟨28, 28, 25983052⟩, ⟨28, 38, 173379682⟩, ⟨28, 42, 249994464⟩, ⟨28, 44, 21775760⟩, ⟨28, 47, 155075108⟩, ⟨28, 51, 91700252⟩, ⟨29, 42, 180539992⟩, ⟨30, 52, 144486798⟩, ⟨33, 46, 69705262⟩, ⟨34, 47, 73509404⟩, ⟨34, 52, 65378188⟩, ⟨36, 50, 69208036⟩, ⟨38, 55, 90345312⟩, ⟨46, 48, 62942046⟩, ⟨47, 52, 70209172⟩, ⟨47, 54, 58593658⟩, ⟨49, 55, 36958994⟩, ⟨51, 55, 59921304⟩, ⟨52, 53, 12696126⟩, ⟨54, 55, 48519336⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 7⟩, 90486661, leaf45_low0, leaf45_high0⟩, ⟨⟨13831, 3⟩, 110284330, leaf45_low1, leaf45_high1⟩, ⟨⟨11576, 2⟩, 77265985, leaf45_low2, leaf45_high2⟩, ⟨⟨11576, 6⟩, 8175101, leaf45_low3, leaf45_high3⟩, ⟨⟨9276, 1⟩, 34852631, leaf45_low4, leaf45_high4⟩, ⟨⟨9270, 3⟩, 54793940, leaf45_low5, leaf45_high5⟩, ⟨⟨5767, 13⟩, 1317154, leaf45_low6, leaf45_high6⟩, ⟨⟨9246, 0⟩, 12189772, leaf45_low7, leaf45_high7⟩, ⟨⟨3384, 6⟩, 51556015, leaf45_low8, leaf45_high8⟩, ⟨⟨10552, 6⟩, 24422723, leaf45_low9, leaf45_high9⟩, ⟨⟨7105, 5⟩, 104286257, leaf45_low10, leaf45_high10⟩, ⟨⟨7136, 0⟩, 73110325, leaf45_low11, leaf45_high11⟩] }

def tree45 : ProofTree 42 := .leaf leaf45_data

theorem checked45 : CheckTree geSystem44 graph tree45 := by decide +kernel

def normal46 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1]

def beta46 : ℤ := 20

def geSystem46 : LinearSystem 43 := leSystem44.append normal46 beta46

def leSystem46 : LinearSystem 43 := leSystem44.append (fun i => -normal46 i) (-beta46)

def normal47 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1]

def beta47 : ℤ := 20

def geSystem47 : LinearSystem 44 := geSystem46.append normal47 beta47

def leSystem47 : LinearSystem 44 := geSystem46.append (fun i => -normal47 i) (-beta47)

def leaf48_low0 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf48_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf48_low1 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf48_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf48_low2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf48_high2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf48_low3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf48_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf48_low4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf48_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf48_low5 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf48_high5 : Dual 44 := { den := 3, massCoeff := 3, terms := 9, row := tab [0, 2, 8, 11, 13, 23, 37, 38, 43], coeff := tab [1, 1, 1, 1, 1, 2, 1, 1, 1] }

def leaf48_low6 : Dual 44 := { den := 5, massCoeff := -1, terms := 9, row := tab [0, 1, 9, 20, 22, 26, 31, 37, 43], coeff := tab [4, 1, 1, 1, 1, 1, 1, 2, 1] }

def leaf48_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf48_low7 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_high7 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf48_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf48_high8 : Dual 44 := { den := 5, massCoeff := 4, terms := 9, row := tab [0, 1, 9, 21, 22, 26, 31, 37, 43], coeff := tab [4, 1, 1, 1, 1, 1, 1, 3, 2] }

def leaf48_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf48_high9 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf48_low10 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf48_high10 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf48_low11 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf48_high11 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf48_data : Leaf 44 := {
  den := 4971760605107491637954040792004846079718044734606456749292521713231137024254373176723543737354249485851976125379395937142768190400
  productCount := 82
  products := tab [⟨5, 42, 197698391177902117363679746694576376217408442109653947201211820768343601794423767922728963155457793773543488602940072894683344000⟩, ⟨10, 33, 936485538880656294927255482087852941554608409033632165413397290857566365552996984039620827851759319527254922446358463385245808000⟩, ⟨10, 42, 269325483748235499558481898811478992519602608628175093595005871156264406762196016250417250476617796180402128248056477459752800000⟩, ⟨10, 43, 349800062548486812725287343685875472106832426149761067928018813465078544266018968926118626380277088312460923339107816618603504000⟩, ⟨10, 51, 1274292735840642320635511873282759999279125626074805757671046749659272251264233268249855116775766485814850368329583384230461472000⟩, ⟨10, 57, 589685069498557756345597135880880674655487696327634638548699797158178306226860818431027819775866955828546614072953602345883568000⟩, ⟨11, 20, 652855854443450052364085717947259885099537717359489484453833423839195276109008080603789209791704431589625280171399933947388656000⟩, ⟨11, 23, 349576061483842546067548302097961873571927948417851641014642776827357566714619110467533765579572505136031324899469555977838517125⟩, ⟨11, 38, 330884281176970419030944467969856972482188911357966513451857554403141633113268600579053575611153952529212812646596894850468312000⟩, ⟨11, 44, 139917873264327222941357669382548842455305745458051938867649391600693460098409149905704571589072172162013788577648852924213040000⟩, ⟨12, 42, 197814924270255728986057394644293191057501226337245844605987070883739029794302591245996118453515829608364321782193205858370160000⟩, ⟨13, 22, 288384479697936619596843146871224025632938756106503029452657098697484973830054435033799445695960818879943346140320334913401200000⟩, ⟨13, 44, 356623305104942044183302909219486655833340466834151510008374440870290700970938201770911145757688594081577197834620606567171408000⟩, ⟨13, 47, 106974095317460014097173250915223305573923306619670447523606532799628545005566503749627818975169728347638001062132760299229273000⟩, ⟨14, 14, 488748150745018279097076948168600555442183255942397473237798112084049449207030560472875833458144308499038899445134083536623945600⟩, ⟨14, 15, 556773089163189810491040828858443306523252925906315407210142579005787866509368818073772671150920947542280525882646218844478872000⟩, ⟨14, 23, 128441294208631061059623057534378528359402303257940466594544027079732381885816278837012764963574540817831387404756664987910528000⟩, ⟨14, 27, 142957622587641680180978219388303897179574368682060734983623883175405011308214843897266204454266072387897794208089786470170384000⟩, ⟨14, 35, 927718006008896232221415700229734328397987022788635374459019914494412383235314496141102208585055647078072592814537305028014062400⟩, ⟨14, 38, 11197631599082043517679224892026806761062757106477730242711280138614056191058870405366446945491811976329331728511537328619452000⟩, ⟨14, 40, 478052733653118011716305370390375211722294630315010791131135421302369322002897928844490619595996588220213777640300247491061220000⟩, ⟨14, 53, 254774809736068750021574165186085764373228763447531373311468950738012347304619101170416669887178269563920666268037027945455760000⟩, ⟨15, 15, 165724947666414244061652528401996740063728805175870407592126946051488031627671281999423414793278817249674109581970752463567889600⟩, ⟨15, 21, 335112325115511675837374725939949209189639462399826349053693161628975798760926459733640717206298602836357591751388372384894185600⟩, ⟨15, 27, 1222353435654189137728621833691160668750305454736674726061675181704605991241040411180460600831954588376577190419886186960583542400⟩, ⟨15, 40, 556773089163189810491040828858443306523252925906315407210142579005787866509368818073772671150920947542280525882646218844478872000⟩, ⟨15, 44, 503928524252106008588723989184754977623250598810640424339696356332110942566900136487274960343198911386156383368375015328090448000⟩, ⟨15, 45, 383228296248131602403615815934730385553329713921591384462780707724407061831716736380989397003984931975094292455739150095609200000⟩, ⟨16, 28, 677965694998967362070396707099077572987981475719469849240519324756087402113200699088550333245231525112303175562607623714595912000⟩, ⟨16, 35, 677965694998967362070396707099077572987981475719469849240519324756087402113200699088550333245231525112303175562607623714595912000⟩, ⟨16, 42, 470300527161445827742527445465125883964635798472064670193873765821790360024472557025390771710656103005831932597484567802016984000⟩, ⟨16, 46, 4971748429992427321849575852059902201911864155276112227763808381544640948830138459982702443798364517490223287459122573907036688⟩, ⟨17, 27, 875757521613344996142310608803212130978970566800929860303349733262909231353565673685026485513106410420296212102891315770780774400⟩, ⟨17, 44, 950179193748552742295631748585828416687701310667438803859818750605122495385925222207437967048241152619515814235472805963638210000⟩, ⟨19, 44, 681061428766085934499941897542452356426282760996727702433398408430772732716457323285301704629912947601400450336866106014662560000⟩, ⟨20, 25, 249649760907739406118515026759418166121642751386727857590704053346792868157068918396567323566798218292778306101045684800887526000⟩, ⟨20, 28, 314833673667066637795223800658146841282017782919859349515386282736336102300589242848508861876413584221016778097675308110208128000⟩, ⟨20, 37, 106974095317460014097173250915223305573923306619670447523606532799628545005566503749627818975169728347638001062132760299229273000⟩, ⟨20, 40, 1151756393048438761818434560322757266852169302380566539250303099971731493937483813123405971536300660422445549218329553800857920000⟩, ⟨21, 27, 1429038073320227743875889015400824348746251664303407121204242190542339420264837611995028134119092752021780026887157635997323113600⟩, ⟨21, 40, 335112325115511675837374725939949209189639462399826349053693161628975798760926459733640717206298602836357591751388372384894185600⟩, ⟨21, 44, 399961884870899181199072023852863640824194658301541989272619221755546534431027898456709023411712005876308465583303715442800716800⟩, ⟨21, 47, 535294284469005225517246339699761085360820610519124644424814605517041276709280812983455728043543324884754872711748923128653216000⟩, ⟨22, 22, 1662380279997467959008526910286283089184152720649597896589756362869415549454040104266662117431032098727381161131842842049411648000⟩, ⟨22, 44, 1212408827664819996029984286730397203624121258918209823963455026376675599802437273574729192435039768300247433257575504865049297600⟩, ⟨23, 40, 321189669770708629136984711842362457189460941390650588065495023303018526976913386378424922344981826163567587884304015541773568000⟩, ⟨25, 25, 361581703999449259770878243786174705593590120383717252928276973203246614460373706180560177730790146726561693633390732647784486400⟩, ⟨25, 28, 238167589460715081286207226445983339013741995462328729473715371571000764015815016047075566169981533771986744309419045456624512000⟩, ⟨25, 35, 141796746666450690106226762269088119840623576621065589383638028707155535082499492619827520678741234010416350444466953979523328000⟩, ⟨25, 46, 332082433301020908902166325996367513486479476020351007579643689606989376353158103243119438039967095633888960040208568867836420000⟩, ⟨25, 57, 613980980812317831915158463657999970718031416766025907645530553142561081030227942347261446372689594027407092728385619066832844000⟩, ⟨27, 27, 755475521200007046011874767679145775977924365128786952120405036269446164438733051082755074672689253743087474939519349146510640000⟩, ⟨27, 38, 248127925341581400535930772653636523940148488340951996579709475603891507612594710572149659856849985161249591056185414963937136000⟩, ⟨27, 43, 1477573194117647405600703027461680118680439219616497639118580807270282322802834516806083761996197618080640339257621887398392281000⟩, ⟨27, 44, 755475521200007046011874767679145775977924365128786952120405036269446164438733051082755074672689253743087474939519349146510640000⟩, ⟨28, 41, 314833673667066637795223800658146841282017782919859349515386282736336102300589242848508861876413584221016778097675308110208128000⟩, ⟨28, 51, 335112325115511675837374725939949209189639462399826349053693161628975798760926459733640717206298602836357591751388372384894185600⟩, ⟨29, 35, 10680447755085772979268691411514290444493800548391218534401306942093750695660877465054140588181234194393605343628619922464096000⟩, ⟨30, 57, 349937140490834857978788207382702279815841700172156637545128611184416959213807886293603226455927383037160470432049796038609488000⟩, ⟨33, 47, 654643031707187939175922799025681072849604888773011218602351993299472295753434601492384307546403868851025842120952082685268176000⟩, ⟨35, 36, 117784563802813116103668255846805663137562866521503905645277255921880521231636696682881978094973722982935464416113876439194136000⟩, ⟨35, 37, 168102149784580022152700822866779480187593767545196417537095980113701999294461648749415144103838144546288287383351480470217429000⟩, ⟨35, 48, 335112325115511675837374725939949209189639462399826349053693161628975798760926459733640717206298602836357591751388372384894185600⟩, ⟨35, 51, 438983947617401180368648381188040646164702584552100258303580616850964190553790459505659558692668735630553596223290083527726032000⟩, ⟨36, 57, 1005845058090953504420434420936974433912804886905571837986897649445447590803785237568754829670189353249467139081325376223966960000⟩, ⟨37, 37, 162802845314613489128575531679543397039935098283600652294532768161411416460432745540995294129417477902702525785815096878567952000⟩, ⟨38, 42, 106974095317460014097173250915223305573923306619670447523606532799628545005566503749627818975169728347638001062132760299229273000⟩, ⟨38, 43, 314833673667066637795223800658146841282017782919859349515386282736336102300589242848508861876413584221016778097675308110208128000⟩, ⟨40, 40, 160594834885354314568492355921181228594730470695325294032747511651509263488456693189212461172490913081783793942152007770886784000⟩, ⟨40, 45, 321189669770708629136984711842362457189460941390650588065495023303018526976913386378424922344981826163567587884304015541773568000⟩, ⟨42, 43, 25470022694633336689803154979815072755696025385635820838953936380863939287039643749911385470278506749437619300507800071245065000⟩, ⟨42, 54, 95277408937137108955305460579545164148136769526197272657494585709043641876535754459598827320177717234133198888589456991249832000⟩, ⟨42, 57, 853075960118919223530473670790606170164112210249562425966030509183069539853914467997032004017861452727830662438341250386234710400⟩, ⟨43, 44, 616201871090163132051271583359119234770856044668755435008861843899070965056277754044466298648737975155038267619403963079579759000⟩, ⟨44, 47, 254677536502952847221693195094382518138024221762473454874315351393155327000207538039203020506375019826893397798574207572075376000⟩, ⟨44, 57, 603619587453388695733695240524244001015409094570076288749391879221477295354050752974401210539488120269700738555742035735449624000⟩, ⟨45, 47, 243978930588505157560775259915698581337005329321074209650350465833706480585993708505148974886506437608571480845867519984532880000⟩, ⟨47, 51, 285136771271724194683760867427835892706102740917816655398341460881079512185252987798799410228269080773683295943953849389871760000⟩, ⟨48, 57, 1511315566173813854168990488201562551123992481459083572251483368093183979620259218233583855050890058392685486658261626808894144000⟩, ⟨49, 57, 410230473903316047492514263655188974788294209856526501551939854142230226073422754703006236126219732354488867314976862625334308000⟩, ⟨51, 57, 424155643595466261799261870748091008586433335061352987033845423479510404921793669912131202008715763371196155193596850257727752000⟩, ⟨57, 57, 581573996090412325808366932765922939453313638705622257741272877727047871332484099455893866464288003472465491543007205506957216000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨13831, 3⟩, 509721842191652643407290899659138238366358312449443682657172783596848046804351734856270755279012135073918791301014144012551080000, leaf48_low0, leaf48_high0⟩, ⟨⟨13831, 7⟩, 197778744128642513489214951590860307071939726341573737455624750431816992477467785102192552633954144042820953822105013228126288000, leaf48_low1, leaf48_high1⟩, ⟨⟨9246, 5⟩, 882084398869624202263634425365466519694040414645761846861320841886952426405347146125963336802935640199878325194360456660925864000, leaf48_low2, leaf48_high2⟩, ⟨⟨9246, 0⟩, 403688975084855209893768979440761289898826576710453556955181022433111871913558251024236523214397118941513856674031320103562808000, leaf48_low3, leaf48_high3⟩, ⟨⟨12935, 10⟩, 401667287880896282734705409950979531572771789923563824505155075708274403406384615258925691150675768917522527712137371321035280000, leaf48_low4, leaf48_high4⟩, ⟨⟨6640, 3⟩, 746411317818706451713709168390194194804000493285578206518065226994299881351783189161893970021947675602318117568928323758889320000, leaf48_low5, leaf48_high5⟩, ⟨⟨3384, 6⟩, 144564113640740617449481977999213338361533344590835121666962822725065413177108956484958478138258386728539994452035169658485264000, leaf48_low6, leaf48_high6⟩, ⟨⟨11576, 2⟩, 914026173759053490924991660824383134613323215176109768892510733097343461344816541389577608052067014357534086273821977375666912000, leaf48_low7, leaf48_high7⟩, ⟨⟨12935, 6⟩, 351189986052096666778848155754923839747236941716179672598274553267003723532322799804872333287696108576179207285893699818918104000, leaf48_low8, leaf48_high8⟩, ⟨⟨11576, 6⟩, 54237255599917388965631736567926205839038518057557587939241545980486992169056055927084026659618522008984254045008609897167672960, leaf48_low9, leaf48_high9⟩, ⟨⟨7105, 5⟩, 280757558399572366410328989292794477284434681709709866979603296840167959463348995387258490943907643340624373880044568879456189440, leaf48_low10, leaf48_high10⟩, ⟨⟨7105, 1⟩, 85632951681733803922434437168205002464540719999689876263409060269765852208827106200309971169779328062141637170015282427983408000, leaf48_low11, leaf48_high11⟩] }

def tree48 : ProofTree 44 := .leaf leaf48_data

theorem checked48 : CheckTree geSystem47 graph tree48 := by decide +kernel

def leaf49_low0 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_high0 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf49_low1 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf49_high1 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_low2 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_high2 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf49_low3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf49_high3 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf49_low4 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf49_high4 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf49_low5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_high5 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf49_low6 : Dual 44 := { den := 3, massCoeff := 0, terms := 7, row := tab [0, 1, 3, 20, 23, 26, 37], coeff := tab [3, 1, 1, 1, 1, 1, 1] }

def leaf49_high6 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_low7 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf49_high7 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_low8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_high8 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf49_low9 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [42], coeff := tab [1] }

def leaf49_high9 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_low10 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf49_high10 : Dual 44 := { den := 3, massCoeff := 3, terms := 7, row := tab [0, 1, 3, 20, 23, 26, 37], coeff := tab [3, 1, 1, 1, 1, 1, 1] }

def leaf49_low11 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf49_high11 : Dual 44 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf49_low12 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf49_high12 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf49_low13 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf49_high13 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf49_low14 : Dual 44 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf49_high14 : Dual 44 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf49_data : Leaf 44 := {
  den := 212387247
  productCount := 75
  products := tab [⟨0, 40, 3836392⟩, ⟨4, 36, 35062578⟩, ⟨6, 40, 15356418⟩, ⟨10, 27, 62746302⟩, ⟨10, 33, 34864212⟩, ⟨10, 42, 11695726⟩, ⟨10, 43, 37993098⟩, ⟨10, 57, 20947990⟩, ⟨11, 23, 49458878⟩, ⟨11, 28, 3836392⟩, ⟨11, 38, 10599690⟩, ⟨13, 17, 2684800⟩, ⟨13, 22, 15694068⟩, ⟨13, 43, 3836392⟩, ⟨13, 57, 52331214⟩, ⟨14, 15, 18327626⟩, ⟨14, 22, 37475352⟩, ⟨14, 23, 19530460⟩, ⟨14, 50, 32358322⟩, ⟨15, 15, 53100236⟩, ⟨15, 27, 11522738⟩, ⟨15, 33, 18677792⟩, ⟨15, 40, 17757422⟩, ⟨15, 45, 852668⟩, ⟨15, 52, 32083844⟩, ⟨16, 20, 11725696⟩, ⟨16, 22, 7799176⟩, ⟨16, 28, 22334618⟩, ⟨16, 46, 7857640⟩, ⟨17, 17, 30542424⟩, ⟨17, 21, 17562570⟩, ⟨17, 27, 33381688⟩, ⟨17, 40, 14620904⟩, ⟨17, 43, 12629688⟩, ⟨17, 44, 34803400⟩, ⟨17, 51, 350166⟩, ⟨19, 20, 1229002⟩, ⟨19, 40, 350166⟩, ⟨20, 37, 7804764⟩, ⟨20, 40, 79589028⟩, ⟨20, 45, 3890962⟩, ⟨20, 53, 3890962⟩, ⟨21, 22, 3836392⟩, ⟨21, 27, 37993098⟩, ⟨22, 22, 83500072⟩, ⟨22, 39, 45701516⟩, ⟨22, 51, 37825518⟩, ⟨22, 52, 6156094⟩, ⟨22, 57, 1434514⟩, ⟨23, 55, 3836392⟩, ⟨25, 25, 8234288⟩, ⟨25, 26, 16448974⟩, ⟨25, 28, 3189698⟩, ⟨25, 33, 16448974⟩, ⟨25, 34, 27059766⟩, ⟨25, 46, 34803400⟩, ⟨27, 38, 46788274⟩, ⟨27, 40, 6228242⟩, ⟨27, 41, 16726348⟩, ⟨27, 51, 4186558⟩, ⟨28, 57, 37993098⟩, ⟨30, 52, 13015384⟩, ⟨33, 46, 3836392⟩, ⟨34, 50, 14085882⟩, ⟨34, 52, 12465214⟩, ⟨37, 50, 10303984⟩, ⟨37, 55, 8220522⟩, ⟨38, 42, 2516734⟩, ⟨38, 47, 19530460⟩, ⟨39, 42, 17176782⟩, ⟨40, 46, 3836392⟩, ⟨40, 57, 535022⟩, ⟨42, 51, 37786050⟩, ⟨45, 47, 6849596⟩, ⟨52, 52, 3424798⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨13831, 3⟩, 4090526, leaf49_low0, leaf49_high0⟩, ⟨⟨6640, 3⟩, 19762490, leaf49_low1, leaf49_high1⟩, ⟨⟨13831, 7⟩, 25025006, leaf49_low2, leaf49_high2⟩, ⟨⟨2544, 3⟩, 22503927, leaf49_low3, leaf49_high3⟩, ⟨⟨11576, 2⟩, 40409015, leaf49_low4, leaf49_high4⟩, ⟨⟨12935, 10⟩, 1506602, leaf49_low5, leaf49_high5⟩, ⟨⟨3384, 6⟩, 8200147, leaf49_low6, leaf49_high6⟩, ⟨⟨2424, 10⟩, 5219964, leaf49_low7, leaf49_high7⟩, ⟨⟨9246, 0⟩, 34092678, leaf49_low8, leaf49_high8⟩, ⟨⟨3440, 3⟩, 3492696, leaf49_low9, leaf49_high9⟩, ⟨⟨12935, 6⟩, 4611147, leaf49_low10, leaf49_high10⟩, ⟨⟨4803, 2⟩, 8978380, leaf49_low11, leaf49_high11⟩, ⟨⟨7105, 5⟩, 21191891, leaf49_low12, leaf49_high12⟩, ⟨⟨7105, 1⟩, 7218024, leaf49_low13, leaf49_high13⟩, ⟨⟨7105, 4⟩, 6084754, leaf49_low14, leaf49_high14⟩] }

def tree49 : ProofTree 44 := .leaf leaf49_data

theorem checked49 : CheckTree leSystem47 graph tree49 := by decide +kernel

def tree47 : ProofTree 43 := .split normal47 beta47 tree48 tree49

theorem checked47 : CheckTree geSystem46 graph tree47 := ⟨checked48, checked49⟩

def leaf50_low0 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf50_high0 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf50_low1 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_high1 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf50_low2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf50_high2 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf50_low3 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf50_high3 : Dual 43 := { den := 1, massCoeff := 2, terms := 3, row := tab [2, 24, 42], coeff := tab [1, 1, 1] }

def leaf50_low4 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf50_high4 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf50_low5 : Dual 43 := { den := 2, massCoeff := 0, terms := 5, row := tab [2, 23, 30, 38, 42], coeff := tab [1, 1, 1, 1, 2] }

def leaf50_high5 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf50_low6 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf50_high6 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf50_low7 : Dual 43 := { den := 2, massCoeff := 2, terms := 8, row := tab [0, 2, 3, 8, 30, 37, 38, 42], coeff := tab [1, 2, 1, 1, 1, 1, 1, 1] }

def leaf50_high7 : Dual 43 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf50_low8 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf50_high8 : Dual 43 := { den := 3, massCoeff := 3, terms := 9, row := tab [0, 2, 11, 12, 13, 19, 23, 26, 38], coeff := tab [1, 1, 1, 1, 1, 1, 1, 1, 1] }

def leaf50_low9 : Dual 43 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf50_high9 : Dual 43 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf50_data : Leaf 43 := {
  den := 3166968916632125242371300676200
  productCount := 86
  products := tab [⟨4, 56, 515508721626790414228803552000⟩, ⟨5, 38, 879765752359609335393947728500⟩, ⟨5, 56, 804096780913135164577680721800⟩, ⟨11, 28, 80938449217084058856243191022⟩, ⟨11, 38, 316715670849459360741821182260⟩, ⟨12, 36, 21114378056630624049454745484⟩, ⟨12, 48, 52785945141576560123636863710⟩, ⟨14, 15, 266283239185532710942168127760⟩, ⟨14, 20, 11730210031461457805252636380⟩, ⟨14, 22, 263929725707882800618184318550⟩, ⟨14, 23, 93841680251691662442021091040⟩, ⟨14, 27, 445747981195535396599600182440⟩, ⟨14, 29, 188849095661789432492017599360⟩, ⟨14, 30, 75073344201353329953616872832⟩, ⟨14, 33, 164222940440460409273536909320⟩, ⟨14, 35, 844575122265224961978189819360⟩, ⟨14, 40, 931329062316637797951780314400⟩, ⟨14, 42, 1099122098353020997979476170600⟩, ⟨14, 43, 80938449217084058856243191022⟩, ⟨14, 50, 714369790916002780339885555542⟩, ⟨14, 56, 243988368654398322349254836704⟩, ⟨16, 16, 1277419872426152754992012101782⟩, ⟨16, 22, 640469467717795596166793946348⟩, ⟨16, 27, 2083285301587554906212868221088⟩, ⟨16, 28, 1527273346096281806243893256676⟩, ⟨16, 38, 950147012548378082225463546780⟩, ⟨16, 40, 897361067406801522101826683070⟩, ⟨16, 42, 2209971569927338650509596693992⟩, ⟨16, 52, 369501615991035920865458045970⟩, ⟨16, 56, 59824071160453434806788445538⟩, ⟨17, 17, 818182149694436681916371387505⟩, ⟨17, 34, 52785945141576560123636863710⟩, ⟨17, 43, 1161290793114684322720011001620⟩, ⟨17, 48, 475073506274189041112731773390⟩, ⟨17, 51, 158357835424729680370910591130⟩, ⟨18, 56, 739003231982071841730916091940⟩, ⟨19, 38, 316715670849459360741821182260⟩, ⟨22, 22, 883284815369047772735523519414⟩, ⟨22, 33, 140762520377537493663031636560⟩, ⟨22, 43, 80938449217084058856243191022⟩, ⟨22, 51, 816422618189717463245583492048⟩, ⟨22, 56, 40474846114946883161894080800⟩, ⟨23, 27, 140762520377537493663031636560⟩, ⟨23, 40, 211143780566306240494547454840⟩, ⟨25, 33, 1073314217878723389180616228770⟩, ⟨25, 56, 369501615991035920865458045970⟩, ⟨26, 26, 184750807995517960432729022985⟩, ⟨26, 33, 369501615991035920865458045970⟩, ⟨27, 27, 102052827273714682905697936506⟩, ⟨27, 37, 228739095613498427202426409410⟩, ⟨27, 38, 17595315047192186707878954570⟩, ⟨27, 43, 133724394358660618979880054732⟩, ⟨27, 51, 1238710179322329944234678401728⟩, ⟨27, 56, 234010566518325236175637108350⟩, ⟨28, 41, 52785945141576560123636863710⟩, ⟨29, 40, 175953150471921867078789545700⟩, ⟨29, 52, 105571890283153120247273727420⟩, ⟨31, 56, 105571890283153120247273727420⟩, ⟨33, 34, 457478191226996854404852818820⟩, ⟨33, 36, 158357835424729680370910591130⟩, ⟨33, 44, 703812601887687468315158182800⟩, ⟨34, 42, 52785945141576560123636863710⟩, ⟨34, 56, 12323566959122932324584481800⟩, ⟨36, 40, 158357835424729680370910591130⟩, ⟨36, 52, 1034604524774900578423282528716⟩, ⟨37, 37, 290322698278671080680002750405⟩, ⟨38, 38, 316715670849459360741821182260⟩, ⟨38, 41, 123167205330345306955152681990⟩, ⟨38, 54, 158357835424729680370910591130⟩, ⟨38, 56, 580645396557342161360005500810⟩, ⟨40, 40, 316715670849459360741821182260⟩, ⟨40, 42, 263929725707882800618184318550⟩, ⟨40, 45, 369501615991035920865458045970⟩, ⟨40, 51, 316715670849459360741821182260⟩, ⟨40, 53, 70381260188768746831515818280⟩, ⟨42, 44, 316715670849459360741821182260⟩, ⟨42, 45, 218181906585183115177699036668⟩, ⟨42, 48, 823460744208594337928735073876⟩, ⟨42, 51, 985337642642762455641221455920⟩, ⟨42, 52, 112610016302029994930425309248⟩, ⟨42, 56, 1456892085907513059412377438396⟩, ⟨43, 44, 52785945141576560123636863710⟩, ⟨43, 56, 80938449217084058856243191022⟩, ⟨45, 45, 184750807995517960432729022985⟩, ⟨45, 51, 369501615991035920865458045970⟩, ⟨56, 56, 14076252037753749366303163656⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨13831, 7⟩, 451996233775107831410438270160, leaf50_low0, leaf50_high0⟩, ⟨⟨11576, 2⟩, 158357835424729680370910591130, leaf50_low1, leaf50_high1⟩, ⟨⟨9246, 0⟩, 263929725707882800618184318550, leaf50_low2, leaf50_high2⟩, ⟨⟨11576, 6⟩, 158357835424729680370910591130, leaf50_low3, leaf50_high3⟩, ⟨⟨9246, 5⟩, 281525040755074987326063273120, leaf50_low4, leaf50_high4⟩, ⟨⟨12935, 10⟩, 392391096627648765520840402800, leaf50_low5, leaf50_high5⟩, ⟨⟨9276, 1⟩, 299120355802267174033942227690, leaf50_low6, leaf50_high6⟩, ⟨⟨2544, 3⟩, 554252423986553881298187068955, leaf50_low7, leaf50_high7⟩, ⟨⟨6640, 3⟩, 184750807995517960432729022985, leaf50_low8, leaf50_high8⟩, ⟨⟨7105, 4⟩, 422287561132612480989094909680, leaf50_low9, leaf50_high9⟩] }

def tree50 : ProofTree 43 := .leaf leaf50_data

theorem checked50 : CheckTree leSystem46 graph tree50 := by decide +kernel

def tree46 : ProofTree 42 := .split normal46 beta46 tree47 tree50

theorem checked46 : CheckTree leSystem44 graph tree46 := ⟨checked47, checked50⟩

def tree44 : ProofTree 41 := .split normal44 beta44 tree45 tree46

theorem checked44 : CheckTree leSystem42 graph tree44 := ⟨checked45, checked46⟩

def tree42 : ProofTree 40 := .split normal42 beta42 tree43 tree44

theorem checked42 : CheckTree leSystem40 graph tree42 := ⟨checked43, checked44⟩

def tree40 : ProofTree 39 := .split normal40 beta40 tree41 tree42

theorem checked40 : CheckTree leSystem38 graph tree40 := ⟨checked41, checked42⟩

def tree38 : ProofTree 38 := .split normal38 beta38 tree39 tree40

theorem checked38 : CheckTree leSystem36 graph tree38 := ⟨checked39, checked40⟩

def tree36 : ProofTree 37 := .split normal36 beta36 tree37 tree38

theorem checked36 : CheckTree leSystem34 graph tree36 := ⟨checked37, checked38⟩

def tree34 : ProofTree 36 := .split normal34 beta34 tree35 tree36

theorem checked34 : CheckTree leSystem32 graph tree34 := ⟨checked35, checked36⟩

def tree32 : ProofTree 35 := .split normal32 beta32 tree33 tree34

theorem checked32 : CheckTree leSystem30 graph tree32 := ⟨checked33, checked34⟩

def tree30 : ProofTree 34 := .split normal30 beta30 tree31 tree32

theorem checked30 : CheckTree leSystem18 graph tree30 := ⟨checked31, checked32⟩

def tree18 : ProofTree 33 := .split normal18 beta18 tree19 tree30

theorem checked18 : CheckTree leSystem16 graph tree18 := ⟨checked19, checked30⟩

def tree16 : ProofTree 32 := .split normal16 beta16 tree17 tree18

theorem checked16 : CheckTree geSystem15 graph tree16 := ⟨checked17, checked18⟩

def normal51 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta51 : ℤ := 20

def geSystem51 : LinearSystem 33 := leSystem15.append normal51 beta51

def leSystem51 : LinearSystem 33 := leSystem15.append (fun i => -normal51 i) (-beta51)

def leaf52_low0 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf52_high0 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_low1 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf52_high1 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf52_low2 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_high2 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_low3 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_high3 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf52_low4 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_high4 : Dual 33 := { den := 2, massCoeff := 1, terms := 5, row := tab [3, 19, 21, 31, 32], coeff := tab [1, 1, 1, 1, 2] }

def leaf52_low5 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_high5 : Dual 33 := { den := 2, massCoeff := 1, terms := 5, row := tab [3, 19, 21, 31, 32], coeff := tab [1, 1, 1, 1, 2] }

def leaf52_low6 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf52_high6 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf52_low7 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high7 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf52_low8 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high8 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_low9 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf52_high9 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf52_low10 : Dual 33 := { den := 2, massCoeff := -1, terms := 5, row := tab [3, 19, 21, 31, 32], coeff := tab [1, 1, 1, 1, 2] }

def leaf52_high10 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf52_low11 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf52_high11 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf52_low12 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf52_high12 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [15], coeff := tab [1] }

def leaf52_low13 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf52_high13 : Dual 33 := { den := 2, massCoeff := 2, terms := 6, row := tab [3, 6, 14, 20, 22, 32], coeff := tab [1, 1, 3, 1, 1, 1] }

def leaf52_data : Leaf 33 := {
  den := 5642478
  productCount := 69
  products := tab [⟨1, 14, 272220⟩, ⟨1, 22, 204780⟩, ⟨1, 25, 74152⟩, ⟨1, 37, 943768⟩, ⟨1, 46, 241224⟩, ⟨4, 27, 828484⟩, ⟨4, 29, 1239924⟩, ⟨4, 36, 1142288⟩, ⟨4, 38, 82032⟩, ⟨5, 46, 153942⟩, ⟨10, 14, 1105096⟩, ⟨10, 15, 211816⟩, ⟨10, 17, 954348⟩, ⟨10, 18, 1025800⟩, ⟨10, 25, 105908⟩, ⟨10, 33, 560496⟩, ⟨11, 23, 2556564⟩, ⟨11, 27, 346372⟩, ⟨11, 35, 139662⟩, ⟨12, 35, 118932⟩, ⟨13, 46, 560496⟩, ⟨14, 34, 359540⟩, ⟨14, 36, 1211004⟩, ⟨14, 44, 1586296⟩, ⟨15, 15, 134692⟩, ⟨15, 27, 1586296⟩, ⟨15, 46, 560496⟩, ⟨17, 30, 71452⟩, ⟨17, 33, 47912⟩, ⟨17, 34, 642226⟩, ⟨17, 39, 1239924⟩, ⟨17, 45, 47912⟩, ⟨19, 20, 189952⟩, ⟨19, 46, 201902⟩, ⟨20, 20, 1610036⟩, ⟨20, 22, 291248⟩, ⟨20, 39, 1239924⟩, ⟨20, 40, 813984⟩, ⟨22, 22, 497392⟩, ⟨22, 33, 65118⟩, ⟨22, 46, 563374⟩, ⟨23, 28, 560496⟩, ⟨25, 28, 198068⟩, ⟨25, 30, 359396⟩, ⟨25, 33, 465304⟩, ⟨25, 34, 1480532⟩, ⟨25, 45, 420164⟩, ⟨27, 27, 205720⟩, ⟨27, 38, 1504264⟩, ⟨27, 46, 1239924⟩, ⟨28, 28, 710424⟩, ⟨28, 33, 78346⟩, ⟨28, 35, 734752⟩, ⟨28, 41, 754332⟩, ⟨28, 42, 1504264⟩, ⟨28, 46, 184938⟩, ⟨29, 33, 1502252⟩, ⟨29, 45, 1085220⟩, ⟨31, 45, 45140⟩, ⟨33, 40, 462172⟩, ⟨33, 41, 601442⟩, ⟨34, 45, 437010⟩, ⟨35, 46, 742780⟩, ⟨36, 45, 371892⟩, ⟨40, 40, 237700⟩, ⟨41, 45, 74152⟩, ⟨41, 46, 114226⟩, ⟨45, 45, 45140⟩, ⟨45, 46, 482150⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 3⟩, 745552, leaf52_low0, leaf52_high0⟩, ⟨⟨13831, 7⟩, 280248, leaf52_low1, leaf52_high1⟩, ⟨⟨9247, 9⟩, 420446, leaf52_low2, leaf52_high2⟩, ⟨⟨11576, 6⟩, 1017920, leaf52_low3, leaf52_high3⟩, ⟨⟨11576, 2⟩, 500962, leaf52_low4, leaf52_high4⟩, ⟨⟨9528, 2⟩, 14460, leaf52_low5, leaf52_high5⟩, ⟨⟨9246, 5⟩, 199516, leaf52_low6, leaf52_high6⟩, ⟨⟨6640, 3⟩, 173186, leaf52_low7, leaf52_high7⟩, ⟨⟨6640, 9⟩, 619962, leaf52_low8, leaf52_high8⟩, ⟨⟨6624, 9⟩, 450482, leaf52_low9, leaf52_high9⟩, ⟨⟨4803, 2⟩, 258911, leaf52_low10, leaf52_high10⟩, ⟨⟨7105, 5⟩, 373280, leaf52_low11, leaf52_high11⟩, ⟨⟨7107, 2⟩, 445422, leaf52_low12, leaf52_high12⟩, ⟨⟨5059, 5⟩, 142131, leaf52_low13, leaf52_high13⟩] }

def tree52 : ProofTree 33 := .leaf leaf52_data

theorem checked52 : CheckTree geSystem51 graph tree52 := by decide +kernel

def normal53 : IVec := tab [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta53 : ℤ := 20

def geSystem53 : LinearSystem 34 := leSystem51.append normal53 beta53

def leSystem53 : LinearSystem 34 := leSystem51.append (fun i => -normal53 i) (-beta53)

def leaf54_low0 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_high0 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf54_low1 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf54_high1 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf54_low2 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf54_high2 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf54_low3 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf54_high3 : Dual 34 := { den := 2, massCoeff := 1, terms := 5, row := tab [3, 19, 21, 31, 33], coeff := tab [1, 1, 1, 1, 2] }

def leaf54_low4 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_high4 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_low5 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_high5 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_low6 : Dual 34 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 31, 33], coeff := tab [1, 1, 1] }

def leaf54_high6 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf54_low7 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf54_high7 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_low8 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_high8 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf54_low9 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_high9 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_low10 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf54_high10 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf54_low11 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_high11 : Dual 34 := { den := 1, massCoeff := -1, terms := 3, row := tab [22, 29, 33], coeff := tab [1, 1, 1] }

def leaf54_low12 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf54_high12 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf54_low13 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf54_high13 : Dual 34 := { den := 1, massCoeff := 0, terms := 3, row := tab [22, 27, 33], coeff := tab [1, 1, 1] }

def leaf54_low14 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf54_high14 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf54_low15 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf54_high15 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf54_data : Leaf 34 := {
  den := 15763780571665112381251622536710516023689914539684670051538147639433695728056565361764118212526739494203927639985401600
  productCount := 86
  products := tab [⟨0, 15, 1077285559724827054297156160188786128765905135147301009974870530174067212625633835446750965781111495563402432960320000⟩, ⟨0, 35, 1233668805129424841416068979893209740714531648111008592256936917695342630536506679705037086457056340882100425890496000⟩, ⟨0, 42, 5834666810566551884626997582203193165571239761132565464956280690303478173164831217953020359829611015177874195589120000⟩, ⟨0, 43, 791407526969980530667070662761638990087247932275220106713096485793858802717806823786188977935509162212048713557940000⟩, ⟨0, 47, 2381927979720743869438495757254669250370351144768189575881861790720964313061902634744586791150343642506753038858560000⟩, ⟨5, 42, 185255346449278540407327547431731994539872095781152168709048575603585995682417016836048422883211808074057103365560000⟩, ⟨6, 47, 2801353026373208684406970558425511409219577387025834437236719205677007947854818548125393785679761470175720009928720000⟩, ⟨7, 14, 1696770559524073904185295491249727131808373968177370999766967635641935369545774040566534418680326333041932105825470000⟩, ⟨7, 45, 1098983588205345779813878926653839710924588832013679888527118822831968259591949789715453032718946340945565133690880000⟩, ⟨7, 47, 3421979702642512954738522694326163041167433575128005248984741984038287288736098994911362262355180004463398373911360000⟩, ⟨10, 16, 678001971755717356094852724911441434562347142331020253809069273763270740796646442848646427443543508728513973607680000⟩, ⟨11, 14, 2236350794381098857084492595231251029399852641616072861396177457490788351779941943409938432389473528357979049624640000⟩, ⟨11, 16, 2421082713604146534194091526932924696681296227701661730319885542886163819644078567358353176025276862306613379410160000⟩, ⟨11, 23, 647816952465223090241314761131137535078407029829981680865514819794358002336521772447850524851878900463203419988160000⟩, ⟨11, 27, 3724881721807750468533292589175464787568169044438571077717182654457043454766472327002216456740685744360489985331840000⟩, ⟨11, 33, 3178263042371596025645248069892615660953738237872389016525948594107611854083975612411322044756246128682524850445120000⟩, ⟨11, 34, 100245124599811946131671388579911054712715873190437016858892595325888996651968392980801459065579564883548170978560000⟩, ⟨11, 37, 1280562648599256779832469262754647537876195131811134649857346800531715303627075647062246098515365500038437576582240000⟩, ⟨11, 38, 4284655317716677792388299694881248888771849276519832482589235186124082952664015684184160972418979916885789160014400000⟩, ⟨11, 40, 1620884374849897170799643675402691768559645159759159437284224085835751491345203063793247094761217150951811796226496000⟩, ⟨11, 43, 1433049622120038957200484168562819395779506459926929172823714601363276793047457254202820858005671507085268171488960000⟩, ⟨11, 44, 5457261851438905053519099947378024987357541749325165435201133953530249137939566585404740094849036296542291332583360000⟩, ⟨14, 20, 339244171663997744530961101596650215643642131833491124126130429304075567938063768928931766959735722624202651787200000⟩, ⟨14, 21, 313620283793809572832357268303276705463787277617516436775032828989450104447035147778418386725848528775728845907008000⟩, ⟨14, 27, 1780977535182836877097717103718696220235588557168803803725626079098110822128690866401101883627240791257412607355270000⟩, ⟨14, 42, 607902698745069717216694747036621525603274681804109582620698082227241086412418702248271082052937780266224131256620000⟩, ⟨14, 45, 1440605244029283450823685315321498584157957284847457797636493412969761556455440332871728525095332341041781008948480000⟩, ⟨15, 21, 3048610281019516838195369622744488431587534968995495551620260779315272800303788781346567013964895517431395968592080000⟩, ⟨15, 43, 153940877376176059855520760294834114781001670499963094736922466943320749253144822228818646856077993925175291859165625⟩, ⟨16, 20, 66583086983402021242683530535125716382574745762180447311767098690585194185943103679962109558869637076823441969920000⟩, ⟨16, 21, 3152709168664085705841065170838202670714914211839244180212172122999208944704405959246205887612477315587589977275712000⟩, ⟨16, 25, 2305156629968570789352034356816706531763489711758383854069461153448461488373236262668939312212963472992403306870720000⟩, ⟨16, 35, 541308025837225953656374352953489532432841670086862944573369823407772607571516111629161260620248446484861962799680000⟩, ⟨16, 45, 4321815732087850352471055945964495752473871854542373392909480238909284669366320998615185575285997023125343026845440000⟩, ⟨17, 17, 1625925483210408980370863798797060496846685316797597627530805748968145493495354016718169074114610942630077849915776000⟩, ⟨17, 22, 343866097615485811773709748828506605875909127582925599449088807904620952637105127587129229992176056235156197291840000⟩, ⟨17, 25, 154761319639892005195564208947176849193579239010341579673809290750311799529669296737191032351243626992378189627840000⟩, ⟨17, 33, 30549507448295404126366910570137622778245292750380273064071435300379931634732615884168661701671291817709205206160000⟩, ⟨17, 43, 1595346808239657827052105267171138700843691528882509103239894327300804526235964461305309003370169244032274446332288000⟩, ⟨17, 44, 1285848150361485106611914797773889306787049603016005934527623071313876759924757717517334727576085914212461168979520000⟩, ⟨17, 45, 30549507448295404126366910570137622778245292750380273064071435300379931634732615884168661701671291817709205206160000⟩, ⟨19, 33, 1048450540337531419095336725424606489094224679549806991085728185594836113466459391347921444538571802733329222314560000⟩, ⟨19, 43, 185696220667387247071790487811150680866716151220897890195743122427963877633112916447747728982410313090892079813360000⟩, ⟨20, 47, 1013370804213456119734628090626565144158365282376899915068198182392602875083559058329137606732581994296011064124336000⟩, ⟨21, 21, 2629898100493659433013149841000711775571234970679972532237289308632505953874027081582262197706890625063014754913408000⟩, ⟨21, 25, 992111276852334662677258270543490350924273703026335581185648570174576241340547329832722132465464889520570272569280000⟩, ⟨21, 27, 8759282243931311339197342550874444732076541992773025455554379920469216426109533106431284161170072381321589004065920000⟩, ⟨21, 33, 413840105671896691697514521231744980642769168618516539168662211849538166965972142621817001953905136890972431384640000⟩, ⟨22, 43, 3769160682090024251675910315974164086776489616388817064611200191742071028864485336752447262285308075618682989592192000⟩, ⟨22, 45, 1939242545889602048050837894364546100744252956125235457986780660310110252223781984676411660468088970002110765559360000⟩, ⟨23, 43, 263982825127375597379036557366835151854119611039171163414894794987972040824531599458414368579992119726233610537440000⟩, ⟨25, 33, 5656618828988819751431487147263993416432653730652625287143866218618022253425175118192520387805220416281766918896960000⟩, ⟨25, 47, 339244171663997744530961101596650215643642131833491124126130429304075567938063768928931766959735722624202651787200000⟩, ⟨26, 29, 1295079504457647529998897117674229595158886454157327519470982130115207782163555721384834254218219179702219246120960000⟩, ⟨26, 45, 185255346449278540407327547431731994539872095781152168709048575603585995682417016836048422883211808074057103365560000⟩, ⟨27, 27, 5286322274333848308220187968051949998716896105807933643576099746191167540454724277912827063369589687758852443737120000⟩, ⟨27, 33, 2038078581573465015789704601285565799718451406967017118787044907888504638167035888986391677918821147948499241602720000⟩, ⟨27, 44, 3003514961429670691118822983426183117181705320120824156740114164501114374469328217712761524313256720329397674490560000⟩, ⟨27, 45, 3035942162417267716735840534881232201429176648437790692056165748073312317122761294088939002886089266862123681821056000⟩, ⟨27, 47, 1318947155581466354670351151092905300838897983360547497794565935397779720456634072019330398326407513943526171329920000⟩, ⟨29, 29, 2221226914286060383660750461272370063458235012886740217876757632113079029223558744014372329908790835982165665807888000⟩, ⟨29, 33, 45625313584140169404356948926746782499492246191595429525501767337181026696156381465212820370658137707490448296320000⟩, ⟨30, 33, 2190780332857631440959845605933894827094229524201391722671397561509034969562965802351596742989501010032909968234720000⟩, ⟨33, 39, 134731161054020756659874579950350541483543342386292486333853509529880724132666921335307943915063133144768802447680000⟩, ⟨33, 44, 3189156673504132939434603496512632759393699347236229662064335962571454134816595623514948152209153353918082346955200000⟩, ⟨33, 45, 185255346449278540407327547431731994539872095781152168709048575603585995682417016836048422883211808074057103365560000⟩, ⟨35, 37, 287841331188450359824372222901447075199535669179737653402829893077263974543366816902177766323373331713152683209920000⟩, ⟨35, 40, 672655945076752979910431344427445838835278542414681040305008894517456453879418711156426117023070299244105468249920000⟩, ⟨35, 41, 1285848150361485106611914797773889306787049603016005934527623071313876759924757717517334727576085914212461168979520000⟩, ⟨35, 43, 1518582426791077931609308878100076679087812081095342746489632645633126821533012294506025872567266560387739674918144000⟩, ⟨36, 42, 1109753627369758168456054940135047340091649802567413951434684587295721548535950897654664472439592015086831672001050624⟩, ⟨37, 37, 951470140624560938956928314200762633086882755612169940194538079534834673361036056216228530519263137656939878949440000⟩, ⟨37, 38, 607902698745069717216694747036621525603274681804109582620698082227241086412418702248271082052937780266224131256620000⟩, ⟨37, 44, 678001971755717356094852724911441434562347142331020253809069273763270740796646442848646427443543508728513973607680000⟩, ⟨38, 43, 75243655576708489399548094769408178298685303385184825303393129427188757630176753203966727627982752161994987524480000⟩, ⟨39, 43, 2990801137177770320091738000866483275357229601816116091071461429093400782066233898571650378405559792961123159612480000⟩, ⟨39, 47, 2244591853777147975354236616194589944911161748646418410911926891917915063892810764463331365637144175771599385995208000⟩, ⟨42, 42, 881402563282432562923308542384873864931051285030326329951790055892251963035640375703240355676606561347068165689984000⟩, ⟨42, 47, 422615170062209880139552971962225559077066248235823616650425217560215676233834578987427062682637709864288200707200000⟩, ⟨43, 46, 168594073190592818494174608066214046562294877638462255626319364866267858005583206376802453883020177304149196645760000⟩, ⟨43, 47, 4818154150495863391279597867774646526755780081530563481869813221423243196924265162631168167343174674917597139435200000⟩, ⟨44, 44, 3026600801917522277607422564004674563886317643365674413003685238079240586916229720876357652107978222964086378184683520⟩, ⟨44, 47, 901509974699697710003572557020727887867826776261221783557402159354348962946521311875957565902260670306908898730800000⟩, ⟨45, 47, 1440605244029283450823685315321498584157957284847457797636493412969761556455440332871728525095332341041781008948480000⟩, ⟨46, 47, 3086856235637159633656395402256725852527657518119364406212962261422201969358099829549157200664958207168005852424000000⟩, ⟨47, 47, 1451375064858146872254198799874364400840625468365892461478749314935697212395890211417690689949478048096588736341760000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 7⟩, 1220403549160291240970734904840594582212224856195836456856324692773887333433963597127563569398378315711325152493824000, leaf54_low0, leaf54_high0⟩, ⟨⟨11576, 6⟩, 2343014397338830125170053488944468112209769409203078334131391820429139104507318887811892140945572120279958173202880000, leaf54_low1, leaf54_high1⟩, ⟨⟨5767, 13⟩, 178946340842646763489430943649227189772260352581174850270040729375600094900662876943799095788117907489491691176640000, leaf54_low2, leaf54_high2⟩, ⟨⟨11576, 1⟩, 1301274944223943420906186773752445198466448394646292007506591419628722605181024403241641928533885621376277994800320000, leaf54_low3, leaf54_high3⟩, ⟨⟨9735, 3⟩, 1124835934548492890023696618741268289551552306736614757764141812728360980271421221640606120705959243249843660234048000, leaf54_low4, leaf54_high4⟩, ⟨⟨9231, 9⟩, 2382046927435086977746582573522197573429046293389651158382530048488291202665551169208244448418316193999512427274982400, leaf54_low5, leaf54_high5⟩, ⟨⟨11548, 5⟩, 109773996123401312877474414026399814439934338852341371177304043279916745985529455405508561546395449707088787509600000, leaf54_low6, leaf54_high6⟩, ⟨⟨2544, 3⟩, 1433049622120038957200484168562819395779506459926929172823714601363276793047457254202820858005671507085268171488960000, leaf54_low7, leaf54_high7⟩, ⟨⟨6640, 3⟩, 1097787740992935175048031397897959580662429322947288506711528922045426400767584229552541767177358804121902930063360000, leaf54_low8, leaf54_high8⟩, ⟨⟨6640, 9⟩, 272666738911488493478146176937358068818587175077988685856187859286418070893354028907779968658376416483251025061683200, leaf54_low9, leaf54_high9⟩, ⟨⟨4803, 2⟩, 1265686162602370173877799886102928079484089647088747663588828224561726218676951297507600903786031039104506925183680000, leaf54_low10, leaf54_high10⟩, ⟨⟨9246, 5⟩, 705372673922898552863273335887924722047111156345356188179766136468694608250985769092049955399678776833799313981920000, leaf54_low11, leaf54_high11⟩, ⟨⟨9247, 9⟩, 797673404119828913526052633585569350421845764441254551619947163650402263117982230652654501685084622016137223166144000, leaf54_low12, leaf54_high12⟩, ⟨⟨4803, 5⟩, 167697296205536473714950275044585248442282670842512988309158091648894092803425848896074781255982835935510105174240000, leaf54_low13, leaf54_high13⟩, ⟨⟨9242, 5⟩, 813019556389019236463311935173175473823330312508687610942967023123005171986809559690998652965968362185911455457920000, leaf54_low14, leaf54_high14⟩, ⟨⟨7105, 1⟩, 550531286728303673895413010041595344129496078900915747417725050581934041566543531882340958255962278624142603715200000, leaf54_low15, leaf54_high15⟩] }

def tree54 : ProofTree 34 := .leaf leaf54_data

theorem checked54 : CheckTree geSystem53 graph tree54 := by decide +kernel

def normal55 : IVec := tab [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta55 : ℤ := 20

def geSystem55 : LinearSystem 35 := leSystem53.append normal55 beta55

def leSystem55 : LinearSystem 35 := leSystem53.append (fun i => -normal55 i) (-beta55)

def leaf56_low0 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf56_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf56_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf56_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf56_low2 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf56_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf56_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf56_high3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf56_low4 : Dual 35 := { den := 2, massCoeff := 0, terms := 7, row := tab [0, 11, 13, 19, 30, 31, 34], coeff := tab [1, 1, 3, 1, 2, 1, 1] }

def leaf56_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf56_low5 : Dual 35 := { den := 3, massCoeff := 0, terms := 7, row := tab [0, 3, 11, 19, 30, 31, 34], coeff := tab [1, 3, 1, 1, 2, 2, 1] }

def leaf56_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf56_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf56_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf56_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf56_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf56_low8 : Dual 35 := { den := 2, massCoeff := 0, terms := 6, row := tab [3, 6, 13, 20, 22, 34], coeff := tab [1, 1, 3, 1, 1, 1] }

def leaf56_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf56_low9 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf56_high9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf56_low10 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf56_high10 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf56_data : Leaf 35 := {
  den := 36759223
  productCount := 76
  products := tab [⟨1, 37, 2533052⟩, ⟨3, 46, 1138628⟩, ⟨4, 14, 1166444⟩, ⟨4, 29, 159488⟩, ⟨4, 47, 5150290⟩, ⟨4, 48, 2985468⟩, ⟨5, 27, 6726700⟩, ⟨6, 27, 4928000⟩, ⟨10, 15, 9680664⟩, ⟨10, 17, 7636428⟩, ⟨10, 18, 786764⟩, ⟨10, 21, 1138628⟩, ⟨10, 33, 13414204⟩, ⟨10, 40, 3043288⟩, ⟨10, 42, 1138628⟩, ⟨11, 20, 943584⟩, ⟨11, 22, 2671428⟩, ⟨11, 23, 3093808⟩, ⟨11, 42, 2106770⟩, ⟨11, 44, 8963094⟩, ⟨11, 46, 1138628⟩, ⟨12, 17, 5111524⟩, ⟨13, 20, 2850456⟩, ⟨14, 14, 933974⟩, ⟨14, 15, 5296256⟩, ⟨14, 19, 378936⟩, ⟨14, 29, 1863648⟩, ⟨14, 35, 5027120⟩, ⟨14, 47, 1138628⟩, ⟨15, 36, 362676⟩, ⟨16, 46, 8587884⟩, ⟨16, 48, 12697636⟩, ⟨17, 17, 1529334⟩, ⟨17, 21, 3708376⟩, ⟨17, 22, 3432800⟩, ⟨17, 26, 5278176⟩, ⟨17, 34, 1566164⟩, ⟨17, 42, 1878214⟩, ⟨17, 43, 7156764⟩, ⟨18, 33, 2105954⟩, ⟨19, 27, 2183548⟩, ⟨19, 38, 3936932⟩, ⟨19, 48, 2316896⟩, ⟨20, 23, 3172222⟩, ⟨20, 25, 3387974⟩, ⟨20, 27, 12109546⟩, ⟨20, 37, 887838⟩, ⟨20, 48, 10594072⟩, ⟨21, 22, 1138628⟩, ⟨21, 27, 1138628⟩, ⟨22, 22, 5677384⟩, ⟨22, 27, 836052⟩, ⟨22, 42, 2968790⟩, ⟨22, 45, 899748⟩, ⟨22, 48, 5930360⟩, ⟨25, 35, 3714210⟩, ⟨25, 37, 3287516⟩, ⟨25, 45, 3145640⟩, ⟨27, 35, 133348⟩, ⟨27, 39, 1648822⟩, ⟨27, 42, 10003560⟩, ⟨29, 33, 2949222⟩, ⟨29, 45, 3089160⟩, ⟨33, 33, 1608256⟩, ⟨33, 36, 2245892⟩, ⟨33, 40, 899748⟩, ⟨33, 45, 4282780⟩, ⟨35, 38, 1830162⟩, ⟨35, 40, 899748⟩, ⟨36, 40, 9354520⟩, ⟨37, 46, 7102592⟩, ⟨38, 44, 1166444⟩, ⟨40, 48, 1164570⟩, ⟨42, 44, 6933538⟩, ⟨42, 48, 4236466⟩, ⟨45, 45, 4780478⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨11576, 2⟩, 61802, leaf56_low0, leaf56_high0⟩, ⟨⟨11576, 6⟩, 4208916, leaf56_low1, leaf56_high1⟩, ⟨⟨13831, 7⟩, 5956450, leaf56_low2, leaf56_high2⟩, ⟨⟨9247, 9⟩, 1662172, leaf56_low3, leaf56_high3⟩, ⟨⟨9246, 5⟩, 4239589, leaf56_low4, leaf56_high4⟩, ⟨⟨2544, 3⟩, 5350459, leaf56_low5, leaf56_high5⟩, ⟨⟨9247, 5⟩, 2105954, leaf56_low6, leaf56_high6⟩, ⟨⟨6640, 9⟩, 4031673, leaf56_low7, leaf56_high7⟩, ⟨⟨11278, 5⟩, 1728542, leaf56_low8, leaf56_high8⟩, ⟨⟨4803, 2⟩, 4293942, leaf56_low9, leaf56_high9⟩, ⟨⟨7105, 1⟩, 3119724, leaf56_low10, leaf56_high10⟩] }

def tree56 : ProofTree 35 := .leaf leaf56_data

theorem checked56 : CheckTree geSystem55 graph tree56 := by decide +kernel

def normal57 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0]

def beta57 : ℤ := 20

def geSystem57 : LinearSystem 36 := leSystem55.append normal57 beta57

def leSystem57 : LinearSystem 36 := leSystem55.append (fun i => -normal57 i) (-beta57)

def leaf58_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf58_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf58_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_high1 : Dual 36 := { den := 2, massCoeff := 2, terms := 7, row := tab [0, 3, 6, 13, 21, 30, 35], coeff := tab [1, 2, 1, 1, 1, 1, 1] }

def leaf58_low2 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf58_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [31, 34, 35], coeff := tab [1, 1, 1] }

def leaf58_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf58_high3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf58_low4 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_high4 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf58_low5 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf58_high5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf58_low6 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_high6 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [24, 28, 35], coeff := tab [1, 1, 1] }

def leaf58_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_high7 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf58_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 6, row := tab [19, 24, 28, 30, 34, 35], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf58_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_low9 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf58_high9 : Dual 36 := { den := 1, massCoeff := 0, terms := 6, row := tab [19, 28, 30, 31, 34, 35], coeff := tab [1, 1, 1, 1, 1, 1] }

def leaf58_low10 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf58_high10 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf58_low11 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf58_high11 : Dual 36 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 33, 35], coeff := tab [1, 1, 1] }

def leaf58_low12 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf58_high12 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf58_low13 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf58_high13 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf58_data : Leaf 36 := {
  den := 1805299293
  productCount := 78
  products := tab [⟨0, 20, 56016660⟩, ⟨0, 28, 198320928⟩, ⟨0, 42, 271966612⟩, ⟨1, 49, 43126008⟩, ⟨3, 49, 284926668⟩, ⟨4, 15, 87109152⟩, ⟨4, 49, 694739154⟩, ⟨6, 33, 166728198⟩, ⟨10, 22, 30601578⟩, ⟨10, 27, 130809912⟩, ⟨10, 33, 89494434⟩, ⟨10, 40, 129662022⟩, ⟨11, 14, 61609938⟩, ⟨11, 16, 159960300⟩, ⟨11, 22, 347667840⟩, ⟨11, 24, 25094820⟩, ⟨11, 35, 419583294⟩, ⟨12, 45, 127816806⟩, ⟨12, 48, 225908352⟩, ⟨13, 40, 261106130⟩, ⟨14, 23, 140716590⟩, ⟨14, 25, 74446782⟩, ⟨14, 30, 277613880⟩, ⟨14, 37, 402505866⟩, ⟨14, 42, 31592730⟩, ⟨14, 44, 162323220⟩, ⟨14, 48, 131192610⟩, ⟨15, 15, 250156950⟩, ⟨15, 21, 198320928⟩, ⟨15, 25, 32801700⟩, ⟨15, 27, 255915804⟩, ⟨15, 48, 178695030⟩, ⟨16, 45, 81695454⟩, ⟨17, 17, 195743544⟩, ⟨17, 32, 9385944⟩, ⟨17, 33, 77564742⟩, ⟨17, 39, 119280480⟩, ⟨17, 44, 106627872⟩, ⟨17, 47, 392589372⟩, ⟨19, 20, 172032654⟩, ⟨19, 38, 514017676⟩, ⟨20, 20, 256666986⟩, ⟨20, 29, 174648456⟩, ⟨20, 37, 298410276⟩, ⟨20, 49, 254198124⟩, ⟨21, 27, 140666556⟩, ⟨21, 49, 43126008⟩, ⟨22, 33, 137665068⟩, ⟨22, 43, 198320928⟩, ⟨22, 45, 377014188⟩, ⟨23, 45, 42341826⟩, ⟨25, 33, 339814746⟩, ⟨25, 34, 360741654⟩, ⟨25, 44, 196845222⟩, ⟨26, 45, 69028416⟩, ⟨26, 46, 194268444⟩, ⟨27, 27, 265945992⟩, ⟨27, 34, 52559130⟩, ⟨27, 43, 255975300⟩, ⟨27, 44, 29063130⟩, ⟨27, 45, 81695454⟩, ⟨28, 42, 121906266⟩, ⟨30, 38, 125675886⟩, ⟨30, 48, 53627868⟩, ⟨30, 49, 100659000⟩, ⟨31, 38, 23542960⟩, ⟨33, 34, 233761446⟩, ⟨33, 35, 142969524⟩, ⟨33, 49, 136897290⟩, ⟨37, 45, 197510478⟩, ⟨38, 48, 378151470⟩, ⟨42, 42, 146202042⟩, ⟨42, 44, 355339248⟩, ⟨42, 49, 192344854⟩, ⟨44, 49, 77717136⟩, ⟨45, 46, 24808860⟩, ⟨45, 47, 20756376⟩, ⟨48, 48, 112954176⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨13831, 3⟩, 241298574, leaf58_low0, leaf58_high0⟩, ⟨⟨9247, 9⟩, 154348860, leaf58_low1, leaf58_high1⟩, ⟨⟨6640, 9⟩, 174918519, leaf58_low2, leaf58_high2⟩, ⟨⟨2544, 3⟩, 189059097, leaf58_low3, leaf58_high3⟩, ⟨⟨11576, 6⟩, 3785874, leaf58_low4, leaf58_high4⟩, ⟨⟨13831, 7⟩, 135341553, leaf58_low5, leaf58_high5⟩, ⟨⟨9246, 5⟩, 43972068, leaf58_low6, leaf58_high6⟩, ⟨⟨11576, 2⟩, 352916091, leaf58_low7, leaf58_high7⟩, ⟨⟨6880, 8⟩, 55685121, leaf58_low8, leaf58_high8⟩, ⟨⟨5767, 8⟩, 15796365, leaf58_low9, leaf58_high9⟩, ⟨⟨7105, 5⟩, 167041020, leaf58_low10, leaf58_high10⟩, ⟨⟨2424, 2⟩, 73101021, leaf58_low11, leaf58_high11⟩, ⟨⟨7105, 1⟩, 152878362, leaf58_low12, leaf58_high12⟩, ⟨⟨4803, 2⟩, 45156768, leaf58_low13, leaf58_high13⟩] }

def tree58 : ProofTree 36 := .leaf leaf58_data

theorem checked58 : CheckTree geSystem57 graph tree58 := by decide +kernel

def normal59 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]

def beta59 : ℤ := 20

def geSystem59 : LinearSystem 37 := leSystem57.append normal59 beta59

def leSystem59 : LinearSystem 37 := leSystem57.append (fun i => -normal59 i) (-beta59)

def leaf60_low0 : Dual 37 := { den := 3, massCoeff := 0, terms := 8, row := tab [0, 3, 11, 19, 23, 27, 31, 36], coeff := tab [1, 2, 2, 1, 2, 1, 1, 1] }

def leaf60_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_low1 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [26, 31, 34], coeff := tab [1, 1, 1] }

def leaf60_low2 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_high2 : Dual 37 := { den := 3, massCoeff := 3, terms := 7, row := tab [11, 13, 30, 32, 33, 35, 36], coeff := tab [4, 1, 1, 1, 1, 1, 3] }

def leaf60_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf60_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf60_high4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf60_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_high5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf60_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf60_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf60_low7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf60_high7 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf60_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf60_high8 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf60_low9 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf60_high9 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf60_low10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf60_high10 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf60_low11 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf60_high11 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf60_low12 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf60_high12 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf60_low13 : Dual 37 := { den := 1, massCoeff := -1, terms := 2, row := tab [19, 30], coeff := tab [1, 1] }

def leaf60_high13 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf60_data : Leaf 37 := {
  den := 16054236
  productCount := 81
  products := tab [⟨0, 27, 2413878⟩, ⟨1, 37, 217778⟩, ⟨2, 50, 281134⟩, ⟨3, 50, 1799000⟩, ⟨4, 14, 797026⟩, ⟨4, 21, 1521666⟩, ⟨5, 33, 43670⟩, ⟨5, 42, 2205376⟩, ⟨7, 50, 654724⟩, ⟨8, 22, 131898⟩, ⟨9, 50, 731444⟩, ⟨10, 27, 2410810⟩, ⟨10, 40, 2754562⟩, ⟨10, 42, 2458216⟩, ⟨10, 43, 2002044⟩, ⟨11, 20, 196234⟩, ⟨11, 22, 2112358⟩, ⟨11, 23, 1750996⟩, ⟨11, 35, 3192390⟩, ⟨11, 38, 88110⟩, ⟨11, 44, 1760202⟩, ⟨11, 45, 218146⟩, ⟨11, 49, 2224566⟩, ⟨12, 33, 379308⟩, ⟨12, 45, 379308⟩, ⟨13, 42, 1715382⟩, ⟨14, 14, 866836⟩, ⟨14, 30, 52222⟩, ⟨14, 48, 331626⟩, ⟨15, 15, 399118⟩, ⟨15, 21, 2004434⟩, ⟨15, 33, 687774⟩, ⟨15, 36, 1374108⟩, ⟨16, 20, 253236⟩, ⟨17, 17, 2460098⟩, ⟨17, 21, 2004434⟩, ⟨17, 34, 477088⟩, ⟨17, 37, 126072⟩, ⟨17, 43, 1423664⟩, ⟨17, 44, 1916776⟩, ⟨17, 47, 1572904⟩, ⟨17, 50, 948644⟩, ⟨19, 50, 1283412⟩, ⟨20, 20, 1271264⟩, ⟨20, 28, 2004434⟩, ⟨20, 38, 1968618⟩, ⟨20, 40, 228966⟩, ⟨20, 44, 1663540⟩, ⟨22, 29, 2341196⟩, ⟨22, 33, 1157294⟩, ⟨22, 39, 2175342⟩, ⟨22, 45, 425850⟩, ⟨24, 50, 449614⟩, ⟨25, 25, 2199482⟩, ⟨25, 33, 1990900⟩, ⟨25, 37, 126072⟩, ⟨25, 38, 88110⟩, ⟨25, 45, 1303126⟩, ⟨25, 46, 5001002⟩, ⟨25, 50, 1828448⟩, ⟨27, 27, 631550⟩, ⟨27, 38, 4209810⟩, ⟨27, 45, 1082000⟩, ⟨27, 49, 1425130⟩, ⟨28, 44, 4330654⟩, ⟨28, 49, 1916324⟩, ⟨28, 50, 3280092⟩, ⟨29, 45, 1089568⟩, ⟨30, 33, 1089568⟩, ⟨33, 34, 644104⟩, ⟨35, 38, 88110⟩, ⟨36, 46, 2004434⟩, ⟨36, 48, 3338052⟩, ⟨37, 38, 200942⟩, ⟨38, 43, 1916324⟩, ⟨40, 40, 236116⟩, ⟨40, 42, 710934⟩, ⟨44, 46, 670348⟩, ⟨44, 49, 2553782⟩, ⟨45, 45, 687774⟩, ⟨45, 48, 1331878⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨9735, 3⟩, 1537527, leaf60_low0, leaf60_high0⟩, ⟨⟨6640, 9⟩, 315775, leaf60_low1, leaf60_high1⟩, ⟨⟨6640, 3⟩, 747318, leaf60_low2, leaf60_high2⟩, ⟨⟨9247, 9⟩, 907997, leaf60_low3, leaf60_high3⟩, ⟨⟨13831, 7⟩, 2653445, leaf60_low4, leaf60_high4⟩, ⟨⟨9246, 5⟩, 1812020, leaf60_low5, leaf60_high5⟩, ⟨⟨9262, 4⟩, 541317, leaf60_low6, leaf60_high6⟩, ⟨⟨2544, 3⟩, 1802645, leaf60_low7, leaf60_high7⟩, ⟨⟨4803, 2⟩, 425056, leaf60_low8, leaf60_high8⟩, ⟨⟨7105, 1⟩, 1829572, leaf60_low9, leaf60_high9⟩, ⟨⟨4743, 6⟩, 533106, leaf60_low10, leaf60_high10⟩, ⟨⟨11576, 2⟩, 1517736, leaf60_low11, leaf60_high11⟩, ⟨⟨11576, 6⟩, 1086835, leaf60_low12, leaf60_high12⟩, ⟨⟨6880, 8⟩, 343887, leaf60_low13, leaf60_high13⟩] }

def tree60 : ProofTree 37 := .leaf leaf60_data

theorem checked60 : CheckTree geSystem59 graph tree60 := by decide +kernel

def normal61 : IVec := tab [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta61 : ℤ := 20

def geSystem61 : LinearSystem 38 := leSystem59.append normal61 beta61

def leSystem61 : LinearSystem 38 := leSystem59.append (fun i => -normal61 i) (-beta61)

def leaf62_low0 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf62_high0 : Dual 38 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf62_low1 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf62_high1 : Dual 38 := { den := 4, massCoeff := 4, terms := 6, row := tab [2, 13, 15, 35, 36, 37], coeff := tab [4, 1, 1, 1, 1, 3] }

def leaf62_low2 : Dual 38 := { den := 1, massCoeff := -1, terms := 3, row := tab [23, 32, 37], coeff := tab [1, 1, 1] }

def leaf62_high2 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf62_low3 : Dual 38 := { den := 2, massCoeff := 0, terms := 4, row := tab [12, 31, 34, 37], coeff := tab [1, 1, 1, 1] }

def leaf62_high3 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf62_low4 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf62_high4 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 33, 37], coeff := tab [1, 1, 1] }

def leaf62_low5 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf62_high5 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf62_low6 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf62_high6 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 25, 37], coeff := tab [1, 1, 1] }

def leaf62_low7 : Dual 38 := { den := 4, massCoeff := 0, terms := 9, row := tab [0, 2, 13, 19, 30, 31, 34, 36, 37], coeff := tab [1, 4, 1, 1, 1, 1, 1, 1, 3] }

def leaf62_high7 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf62_low8 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf62_high8 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 36, 37], coeff := tab [1, 1, 1] }

def leaf62_low9 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf62_high9 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf62_low10 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf62_high10 : Dual 38 := { den := 2, massCoeff := 2, terms := 5, row := tab [11, 24, 30, 36, 37], coeff := tab [1, 2, 1, 1, 1] }

def leaf62_low11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf62_high11 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf62_low12 : Dual 38 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf62_high12 : Dual 38 := { den := 1, massCoeff := 0, terms := 5, row := tab [23, 30, 31, 34, 37], coeff := tab [1, 1, 1, 1, 1] }

def leaf62_low13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf62_high13 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf62_low14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf62_high14 : Dual 38 := { den := 1, massCoeff := 0, terms := 1, row := tab [37], coeff := tab [1] }

def leaf62_low15 : Dual 38 := { den := 4, massCoeff := 0, terms := 6, row := tab [3, 13, 15, 35, 36, 37], coeff := tab [4, 1, 1, 1, 1, 3] }

def leaf62_high15 : Dual 38 := { den := 1, massCoeff := 0, terms := 3, row := tab [23, 30, 31], coeff := tab [1, 1, 1] }

def leaf62_data : Leaf 38 := {
  den := 674382364508192038537670275276924306129242743452910214391311946846877068926158628704635840196612200403335503846340434000
  productCount := 80
  products := tab [⟨0, 19, 31554199168323644293933986174423449814404921589247055416556737603488055973071657637905734254285925653209834326591864000⟩, ⟨0, 20, 164985756550398572540361756883835575731103750461663005065447076922583164436400559671348380796181015149988409052772480000⟩, ⟨0, 27, 69905169257901346398770655984545881515945560123200049173690571693036570968136487135139150064479440794114753500332486000⟩, ⟨0, 50, 177323162153477593862308767688960269413584618450034296878157875879787910264742433947862187677584810066943434668418324000⟩, ⟨0, 51, 77052435418273226162018544977434382695146798322913418859622534622931882066347789186248660500501575970768727286514104000⟩, ⟨1, 45, 3838971232825925039423502929389058344217570664205204173842589716818170880268238829164913699265976657071599366242168000⟩, ⟨2, 27, 125076080593262244799420042222714642127506688835886444973014240748265186251390758896163940976913614233806939453749768000⟩, ⟨3, 21, 27015193705183030359029190495685910573626020267544930855393773036897009621828274134613035127030455911707115421493476000⟩, ⟨3, 46, 9154469862892590478625276216235446820826514660797025337624637017027945945255031054162486513634252028401506181039016000⟩, ⟨7, 45, 98430111859135716428295704957471727355553465327202204057536695448044068368639564667832547300443496168624741673051984000⟩, ⟨9, 38, 109945531613978612612274561742721113998690750843085631062499837514648196767917553647032119959698041754741107637075368000⟩, ⟨10, 33, 200146591577053693659017774968318398451302822423235279230977965078650687121936869871629360153476775443885986114373496000⟩, ⟨11, 32, 674379279899754165258728681262677915800886580012047533205014926921058684633787287656636506504389899425577622003207512⟩, ⟨11, 44, 189419560851707599717341727731987367213108582541454975485672551385610391961436023267346294551148431987556489428988912000⟩, ⟨12, 17, 43030477064733267866927248490610201740433139519597175235884843663372991383536636555496680854359606553305685085978722000⟩, ⟨12, 28, 88773378659370293878084859590994106172904317501585903154199973787174760477235273485774053400467254459782894931838157000⟩, ⟨12, 35, 40423319409195790607613853701417828286310452895458989563458497081525447470738711687020609308011675257965910090835538000⟩, ⟨14, 16, 156249625506828287469781945822609528032555142035578226272637338259305400155587874298586818993366840085489022802928953600⟩, ⟨14, 21, 36874576818914002727080853234131705175232494385516794665258439747523713565675014677334488263121214269327062401857824000⟩, ⟨14, 33, 44553586059443218125201294257594336779638152433228365557088073250039913098928889875213222651941675037125248300512208000⟩, ⟨14, 37, 127833529788035125537125641056602964743187353986392665204582852208645630344883628874754025637040991151045928347940584000⟩, ⟨14, 38, 113028698205920551882509081561461202985750394175247561808264594050886101249082458786095432473739139498775102000537592000⟩, ⟨14, 47, 88200067857259514669255024285512273710069656876575661171489220766295869633817087390277691244208401198021147322178760250⟩, ⟨15, 45, 3838971232825925039423502929389058344217570664205204173842589716818170880268238829164913699265976657071599366242168000⟩, ⟨15, 51, 184921535466905066722322135840632374465278786975780618177521932050728630139132293964969643475719554480612008479982488000⟩, ⟨16, 16, 84599551241904644387295712703203322770720538711188758645790403018770802731837114939004579669009485591022282330151480000⟩, ⟨16, 25, 444823621063820897140997590606879359716121515346929658201612953209229386615789072507979164601059439310373939937143938000⟩, ⟨16, 36, 16101752469516602260390993794193152484009932387928101214164682243901682076930314452475871644065489171678117379290067000⟩, ⟨16, 38, 84599551241904644387295712703203322770720538711188758645790403018770802731837114939004579669009485591022282330151480000⟩, ⟨16, 44, 223339062942221301819190869861895920368728285230380554334390454452511026217657885692236669683213213781303843768203264000⟩, ⟨16, 45, 11516913698477775118270508788167175032652711992615612521527769150454512640804716487494741097797929971214798098726504000⟩, ⟨17, 36, 49307821364998898472235505379160927477005205512691889379444285995352997189197045779169148394584188371948870000234520000⟩, ⟨17, 38, 170978989146301308565596867673668845319214678366690839226726006724430030144525867880621982962224105813959578911924328800⟩, ⟨17, 47, 159462600559629370326803552756904048840417972565348739622435821261542001470697619060475507267183861635006375202841776275⟩, ⟨18, 44, 101065014698873240025150074848630205365255482018154262469416405941848031757107086706035443754063881385304548256611480000⟩, ⟨18, 45, 3838971232825925039423502929389058344217570664205204173842589716818170880268238829164913699265976657071599366242168000⟩, ⟨20, 38, 90946824006837075721915063885297530629636103665746868345714481238717837876821186376085839299574210355103343425368952000⟩, ⟨21, 25, 125076080593262244799420042222714642127506688835886444973014240748265186251390758896163940976913614233806939453749768000⟩, ⟨22, 38, 6344966343142848329047178452740249207804040403339156898434280226407810204887783620425343475175711419326671174761361000⟩, ⟨22, 43, 90690034607348133447331561787599760163314373247322873525042452255309206325878371343106830500590350478869386983242264000⟩, ⟨24, 38, 28791233624620046464247858313349139262435223448790206672135284236367037439209309489445893545343411141321868919677168000⟩, ⟨24, 51, 179974532641990467779328422725346027373653012526579663586385084339264882607355485906288247322563036502983851354957768000⟩, ⟨25, 25, 115773266935580114207507069744665736618177953650136915571676382304044409379190950670667211417062643678210750558490560000⟩, ⟨25, 33, 94357594718484121888052572686959049947449151112796774193294269610353890031064887984879181980038092923743370979872656000⟩, ⟨25, 36, 135474638914379027649089779476742178423929490546260381254281577994130545969717535034241074003656572470621031723174872000⟩, ⟨25, 38, 235150052572375012598069791476933765404916472402106626761539236298128316212619022816397860383206111527452720551903771200⟩, ⟨25, 51, 170046435891081923589224329223676473233925890408941874916393677759922546555875023332854223657318486325022647614584920000⟩, ⟨27, 51, 163290194996246904583850857159362504920324110344914382185072013768847314883967646942851794324592355948464075368765704000⟩, ⟨28, 33, 3838971232825925039423502929389058344217570664205204173842589716818170880268238829164913699265976657071599366242168000⟩, ⟨28, 37, 187074089823341818508848957589782101135563936268565283230078565654691516035083077090135972710960662222250896496153640000⟩, ⟨29, 33, 47946594861497204948843151990854998650449432272881277476708943799642503080609297113145717618550131952977698009501616000⟩, ⟨29, 36, 136041929662774615470060540888724651602484324498107571539916555863037774998170346213154338487917270777494044784508720000⟩, ⟨29, 37, 80925513587970499831047441751521349896106389601445703984601791230527042156054474518796380780526787931069314640384901440⟩, ⟨30, 38, 22446777768009183503546685483417644085991883271023289817243622748457814394467594234591374312012977839056852830786936000⟩, ⟨31, 33, 40819931191914501806329100505181008774832983405521162161211496207075431100153581093970431667352730356150978381026432000⟩, ⟨31, 51, 30209348506708355228981258449184517967365143241646398061884726634144921314293501686858552333529982319459340116085712000⟩, ⟨32, 51, 20921797721812435323435222789948642682550772906268279210083193182659524859372925159978381794345084780524641840844080000⟩, ⟨33, 33, 1865502848961975560881683765595236281606878506257392899598934790929622917382537448566076089915324756363976824351888000⟩, ⟨33, 39, 70394496858011917041620947939736734425979810022134398038101766901989424283276334828458925522378903906636494989896400000⟩, ⟨33, 40, 110079092079856779552541623230162202751003823197842810402880443397767311065652564136392556903637526538539302560661020000⟩, ⟨33, 44, 38152956202279669899958656279386976887817742294259569921384636538347356775917629423999313059116859753434819593453636000⟩, ⟨34, 43, 5763925469228668079134433173185281331631509230872201138504401084795373372938352885954158175251195721586133521394936000⟩, ⟨35, 37, 15063454705664611938768853705180090902768944227073226686709955412326053093194561408137928839445135210536957192511508000⟩, ⟨35, 43, 32462356641137234663075448942768657437620316739710362623222768221355309353489760741235608232354172177318177456676138000⟩, ⟨36, 48, 40759187246688438559593491724667346559394243846881993765138264813910140280064066836390118524990598316930515615578476000⟩, ⟨37, 37, 57354616397509956441757446143053540164135758519543137254747497214136678254176696618259894929042762365412637262275536000⟩, ⟨37, 38, 51239602149246027262305365488095625955459519559738905709204565525864752999135798817048362013813938436747319318871159000⟩, ⟨37, 43, 143462672897929069317462467908364711901741399785171602560694169236312173594454749082234784768791018977180332631117126000⟩, ⟨38, 48, 6344966343142848329047178452740249207804040403339156898434280226407810204887783620425343475175711419326671174761361000⟩, ⟨39, 48, 49586711757334865092553579504608670279476954412650553912133450508901373870131418210046801948852198487174825147294670000⟩, ⟨39, 51, 198960516832303162568044815355950280131311289351620653442805508826433888173725089286543588106820003476938370248460116800⟩, ⟨40, 44, 155783663441888500181347658893506144683487477449591527427298280990882857240631713865970743143871222967610636085847328000⟩, ⟨40, 49, 18554350558088474388070842024158334191347144000331466522042738730103201905268221670976242506999087179962982192680841600⟩, ⟨41, 45, 7677942465651850078847005858778116688435141328410408347685179433636341760536477658329827398531953314143198732484336000⟩, ⟨41, 49, 177323162153477593862308767688960269413584618450034296878157875879787910264742433947862187677584810066943434668418324000⟩, ⟨43, 51, 56086989615425098892805157649569252403242052199021775038832924615216761890334784319957887669672031239354970542841020800⟩, ⟨44, 44, 99201478231364120490675789040054460032945126338405860612901771428274544840047917844823474789896109675049607762848064000⟩, ⟨44, 51, 11251374847128328096078893535143739992506971095091512545651969583667298179500100732540337960448632315755205372316288000⟩, ⟨47, 48, 21700323363110901357335328852511913132206746386526282009072262499935056683760482028555135110289773991417101698123014000⟩, ⟨49, 51, 89917237319967222034497157501690388773451544001606337760668656922807824617838305020884867533918653256743682933761001600⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 3⟩, 22997889184144073840317728347974974059408368826890286989940328500818450629437079017377774544783607402677672164602864000, leaf62_low0, leaf62_high0⟩, ⟨⟨13831, 7⟩, 40919162841058595791661483577198660001920772649505801314656681680157586465527350009504198761059830536907860378257632000, leaf62_low1, leaf62_high1⟩, ⟨⟨9741, 1⟩, 85122955895942854374333544098444655313278393124480428565594920046618941694797960139466631941794590134240483299643168000, leaf62_low2, leaf62_high2⟩, ⟨⟨9231, 9⟩, 139982122067964637436211305901783013854231026399367568902868633655937768742522426550137342733939939959095093862284588000, leaf62_low3, leaf62_high3⟩, ⟨⟨6640, 2⟩, 26708090293059570901335789356937739239639072475724654780396630769150838995397516342837089366510491066359509782305248000, leaf62_low4, leaf62_high4⟩, ⟨⟨6640, 3⟩, 86190097949191378634103492942034828617039044768379132050381873216162940695855370097739380796761403380816483641169872000, leaf62_low5, leaf62_high5⟩, ⟨⟨9247, 5⟩, 13686664352209032874254641132637374674925742398768492371319491136774253747180184804839486294369536704209139929954396000, leaf62_low6, leaf62_high6⟩, ⟨⟨2424, 7⟩, 4722543976889034770719388524248444788521614705966719420203185762752511797155373162861600185604971284492840490218540000, leaf62_low7, leaf62_high7⟩, ⟨⟨2544, 10⟩, 14514785825656960510535551086779491565250870099597049555737076241678415397747077383338202954564683265782299811327314000, leaf62_low8, leaf62_high8⟩, ⟨⟨11576, 2⟩, 43114718739067515993621978416069878814773207166029576911780206425592412889735496074549740464092478491623177281266584000, leaf62_low9, leaf62_high9⟩, ⟨⟨11576, 6⟩, 102270731636449205241939334545841545789623940812637839119679440869409800522541315395375806541957026789764774507993932000, leaf62_low10, leaf62_high10⟩, ⟨⟨9246, 5⟩, 48711183941394763140678636688315419279357778652555600311758702586593323930209354646145494049273748754656489550793480000, leaf62_low11, leaf62_high11⟩, ⟨⟨2544, 9⟩, 11498944592072036920158864173987487029704184413445143494970164250409225314718539508688887272391803701338836082301432000, leaf62_low12, leaf62_high12⟩, ⟨⟨9276, 1⟩, 26926214442458424021219656965115996638147921524981934175154860965995083596993321830210532020138979650386039354030064000, leaf62_low13, leaf62_high13⟩, ⟨⟨9239, 5⟩, 3177287537808029047155376590165738119203234770374782253027161022007343626072024912398758570103132623913204343949152000, leaf62_low14, leaf62_high14⟩, ⟨⟨2536, 9⟩, 3838971232825925039423502929389058344217570664205204173842589716818170880268238829164913699265976657071599366242168000, leaf62_low15, leaf62_high15⟩] }

def tree62 : ProofTree 38 := .leaf leaf62_data

theorem checked62 : CheckTree geSystem61 graph tree62 := by decide +kernel

def normal63 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]

def beta63 : ℤ := 20

def geSystem63 : LinearSystem 39 := leSystem61.append normal63 beta63

def leSystem63 : LinearSystem 39 := leSystem61.append (fun i => -normal63 i) (-beta63)

def leaf64_low0 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf64_high0 : Dual 39 := { den := 3, massCoeff := 0, terms := 8, row := tab [1, 3, 13, 20, 23, 26, 30, 38], coeff := tab [1, 1, 3, 1, 1, 1, 3, 2] }

def leaf64_low1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf64_high1 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf64_low2 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf64_high2 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf64_low3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_high3 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf64_low4 : Dual 39 := { den := 1, massCoeff := 0, terms := 3, row := tab [26, 31, 34], coeff := tab [1, 1, 1] }

def leaf64_high4 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_low5 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf64_high5 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf64_low6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf64_high6 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf64_low7 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf64_high7 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf64_low8 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf64_high8 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf64_low9 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf64_high9 : Dual 39 := { den := 1, massCoeff := 1, terms := 3, row := tab [24, 26, 36], coeff := tab [1, 1, 1] }

def leaf64_low10 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf64_high10 : Dual 39 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf64_low11 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf64_high11 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf64_low12 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf64_high12 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [36], coeff := tab [1] }

def leaf64_low13 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf64_high13 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf64_low14 : Dual 39 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf64_high14 : Dual 39 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf64_data : Leaf 39 := {
  den := 25333360564170095175794676622904924405080895301928893960548181022417174841414019680071781020664237704458798404600844
  productCount := 81
  products := tab [⟨0, 20, 5349778847813231149104918118692537790424102502060610839265801576804499367780534492694204332853313068278167723364000⟩, ⟨0, 35, 2410023050045319558926807047714010670867850283292559943711980413764106819722800171078353451834875022783426077222000⟩, ⟨0, 42, 191073452564579856813300136899189492384928152045709654378118769965065145419145336380891100432066164453069684864125⟩, ⟨0, 44, 589852328892763246758337735495113894067240778372118659532821277674449859375605932157901486161011497139914251704000⟩, ⟨2, 52, 5240871841771333215450518040663483219700886456110893377228400547613215417210843512161584468993814796427054213416000⟩, ⟨5, 40, 779411709801890580759307811175594940365772857575466194562172389132221779995458778731722818465746815878895241995200⟩, ⟨5, 42, 1068339025089161894825466311655782187959744149950833241159026526723966590781788670070674451504103571154756519272000⟩, ⟨11, 44, 7944210137045404681466947566452762734677272179689414720365470981388945515497042022561301354650871947266318766416000⟩, ⟨12, 17, 4407995903468379982959374927328007141877940654583536463882607850336582057304471877332568264147757617813299074216000⟩, ⟨13, 41, 799922544270361385516131700943373754585924774880083725998019030951490774205865588698347103162213837349392485205600⟩, ⟨13, 44, 4267070233601468340297894984613708900164836088563999457212505805739192746529502502244883730497771618326264150280000⟩, ⟨13, 50, 219631912444174368855585293611619961519256802351468075057259560521363073842650956434517268209278365746220480042000⟩, ⟨13, 52, 6189091437885631132266565376886618585739551995335080787232095698238080680840228085753706195084963762172361444812400⟩, ⟨14, 15, 2877437085069363270680312356900590259357811341049090746218820784831712623540031711053334241356318552104115115932000⟩, ⟨14, 20, 5247110974916299088326054371664273080676720844749120631248910548265135911755142135390348260028331242613276897003400⟩, ⟨14, 27, 8534094286789153114921111420580398171445471258988512291054262558385249787509800139744072170046078975054927366965300⟩, ⟨14, 34, 2613169043678551614359409716337477212707208499192286825362358342930826766540514873784395140113943151407610503528000⟩, ⟨14, 38, 212151428547415777844870216609772492143112377480759223812986621832472427553202766405200934674512324255143177260000⟩, ⟨14, 40, 2944364346530204730820447866018506716603173294992190098461343112081594270370298615227310831750215139321103335766000⟩, ⟨14, 52, 1776073235266951811902675558224847091120855965682024977838513518913367446943674745788092514492348347678057261213200⟩, ⟨15, 21, 1678365092886279716849797801979348613916480202509132725713635021996379415818441910029660793137896517628786686750400⟩, ⟨15, 25, 1604451168450149036207980091143619143075415335412068126042091914288498769760325413032193325920371324434002201612000⟩, ⟨15, 43, 212151428547415777844870216609772492143112377480759223812986621832472427553202766405200934674512324255143177260000⟩, ⟨16, 45, 10111503766051275949974147632638119545280242524718753820400199410449914244591291357826157140795336778017354939876000⟩, ⟨17, 21, 1890364221534436110050559989791554892678180438149451591288850943790836406705403754386641164189311307168962340660000⟩, ⟨19, 38, 136187529938502386422997332597886212698320526189261566254143024982780687364797904885919309678154685570237071854000⟩, ⟨20, 20, 839182546443139858424898900989674306958240101254566362856817510998189707909220955014830396568948258814393343375200⟩, ⟨20, 25, 3568863469935033935733165268862827467935437687362237951265879398330538817828782384605796486036218868259030385089250⟩, ⟨20, 40, 11135555418258694138967140312142410880671388450310868502507076807106891371618287304058178485604679755576691427713600⟩, ⟨20, 45, 5280893772598147520264954986373017264906696967421400390418384515139853182901647968153654606214080659706374978696000⟩, ⟨21, 27, 5671531264190671308367468962411739284738178943320315203470100128575244913017999059854676773580506847564234809066000⟩, ⟨21, 33, 820177951161391707025672603291877614706199333314158075224203821689573355038807805763768096642037433894976935848000⟩, ⟨21, 34, 1115715783607110904757410447482193409740563919286250547680760638602813396323026228934888700169156331050131443476000⟩, ⟨21, 38, 45395843312834128807665777532628737566106842063087188751381008327593562454932634961973103226051561856745690618000⟩, ⟨21, 40, 3080161521041046714343725515126783997543503443503770669072831900790223096080057151884439994934961327724672213148000⟩, ⟨22, 33, 2790947320128925552659078269958118409213965082815142421246581369467476793037630836416588296062973628117241644988800⟩, ⟨22, 40, 4268079876620626844637442431745809279605721915284830291455183733638433651413488312301454749064140954076553054624400⟩, ⟨22, 45, 3917763110367826620522730821818294520197494617624022813870659913495199797320738784474982171921980010158673545212000⟩, ⟨23, 52, 444401413483534103064517611635207641436624874933379847776677239417494874558814215943526168423452131860773602892000⟩, ⟨25, 25, 312405515747931476357790386802139801379908956273825093401076291635731237613801565987021479138377449324531494736000⟩, ⟨25, 33, 5687598963419201535270624568038125240506991122847996554913149866640537313480374871826085432047341629386532846992000⟩, ⟨25, 34, 5642145091837351767909606428927740635594457808898966420032431215991953488598216681306206945738120801721933074304000⟩, ⟨26, 52, 2313149273476419275981029544394636181549617799615810974130998145890164189881732079095270191030453686347170385113000⟩, ⟨27, 27, 3564776238953183326734416934391690435033853508364611527281458981751262694101746483851629612602029104081867725185000⟩, ⟨27, 40, 122766787892866448504091294975154291899293786128607356978694358546674674555019759170182511793877729480116778828000⟩, ⟨27, 45, 8117220121156515585476514462777368465915157303589862835025676331374486747409470241369290288955323527528168911420000⟩, ⟨28, 33, 820177951161391707025672603291877614706199333314158075224203821689573355038807805763768096642037433894976935848000⟩, ⟨28, 38, 45395843312834128807665777532628737566106842063087188751381008327593562454932634961973103226051561856745690618000⟩, ⟨28, 40, 1189651893827055210609138211215899493742717448704820967072273434729307585159162454364284828872402785977809747948000⟩, ⟨28, 52, 1459993116343599070586599646294342107313407370098135522955077962351424083564980421255388564849381643577181289040000⟩, ⟨29, 33, 67101670380295215562059612882667114071225477804510334631180404362376709536032874990148322119567606665070451297600⟩, ⟨30, 33, 1983402281654699184818149072063175043995674777387232206520069558474054305916855393304999342292588373741036549820000⟩, ⟨31, 40, 388851236798092340181452910180806686257046765566707366804592584490308015238962438950585397370520615378176902530500⟩, ⟨33, 33, 947630064435392144951964173299824064185723834030602783316598084628384754095198083493965153386411596284412200699200⟩, ⟨33, 37, 839182546443139858424898900989674306958240101254566362856817510998189707909220955014830396568948258814393343375200⟩, ⟨33, 40, 3750649719543904396913575157646094989273967728995751687644487021735719173348312686604036325324118655417225170043200⟩, ⟨33, 41, 1785661268680061501739602487839353967101846174203610868709911566239480915900975550467945027199973822884679431560000⟩, ⟨33, 44, 1404484467167763224734594273603547318282877822561731162478370047743211524348252452764094583769959608811474594486400⟩, ⟨33, 45, 3178399462975390296062196302227473663658902622622385907482623145795847372795169354333736588610317338517548087604000⟩, ⟨33, 52, 3815268431314192781124266013964486343889246148502127730171621633221307848990116120581828364465044598715826709272800⟩, ⟨34, 43, 25330880568561443874677503863206835561887617871202651323270602646797207849852410308780991600136771516064095364844⟩, ⟨34, 47, 759127335650895005708000904417870466365717254815221411896122161339348500232170025026559685177600408210122731754000⟩, ⟨35, 40, 786043340966371131246248868628039942360877031038320511532921603654367811156581300873083823427667584582569525836000⟩, ⟨36, 36, 4157223792893255044801036795352443110295881653410170870856649669432643291074526309368785825891709372594663773368000⟩, ⟨36, 38, 45395843312834128807665777532628737566106842063087188751381008327593562454932634961973103226051561856745690618000⟩, ⟨36, 52, 300582185818959959677942332788862126408590934825489929402348035722512714507418029554035499030749176566024864092000⟩, ⟨37, 37, 839182546443139858424898900989674306958240101254566362856817510998189707909220955014830396568948258814393343375200⟩, ⟨37, 38, 1890364221534436110050559989791554892678180438149451591288850943790836406705403754386641164189311307168962340660000⟩, ⟨37, 45, 3317988581515794761049306844053853108810631636650488131076290205848084971882076279882580589877070071822480097085200⟩, ⟨37, 52, 8154281387595065006386320039038545196453957985537717456089186729498581966203787326814234056118794569034132464280000⟩, ⟨38, 44, 683933775351158984616292604306584560170965682522471585728306271463524611946015078337086773203692830933730574850788⟩, ⟨38, 45, 10740601335301888816162649814338460671377880525935470697860939420146536459131949051899538991547354487814411256522000⟩, ⟨38, 50, 257602175273506208895025463015662734527670690215620182948514603187768215422227901445230423052238354400651817269600⟩, ⟨38, 52, 2657843999699166487921194195497076964737672967213982687024110341955167418935263608415992694661031700828995016868000⟩, ⟨40, 44, 1527225647584785597433778819195422518284284653357332408263716167894218352693804363731078495642341733816754190396000⟩, ⟨41, 45, 1514696420766396771132115370955116121385137455402703068948751048854285965576416392509804841229552495235384837338000⟩, ⟨44, 44, 702242233583881612367297136801773659141438911280865581239185023871605762174126226382047291884979804405737297243200⟩, ⟨44, 52, 1994323146996024370861801126715461789243796001610549516638226060323634460564173314557375366873282833814682008748000⟩, ⟨45, 45, 7083167227591505615684250040751183748594354685398662376257580157992150635769540928338967505651550455115635814078000⟩, ⟨45, 52, 10954584439428285707899847940842472233921157325348727235567629572052421539905931474261134472236567520555944467256125⟩, ⟨52, 52, 4334531747775683963992145685330295891051157912426667277404314287862143576249016812546261912159326193889608551508500⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨9247, 9⟩, 259139443156638812017161164840990645134400182825602571082052200990252765727390386790598379541041140829300208336000, leaf64_low0, leaf64_high0⟩, ⟨⟨9247, 5⟩, 2426172002508320111373332350534420938557417945456098097521047980780901401203396441912465104558554414687957185918500, leaf64_low1, leaf64_high1⟩, ⟨⟨13831, 3⟩, 839182546443139858424898900989674306958240101254566362856817510998189707909220955014830396568948258814393343375200, leaf64_low2, leaf64_high2⟩, ⟨⟨8254, 10⟩, 150480478625117488364420815028951498387451195274471195979825362258201234751598477081867276832495672372657992266400, leaf64_low3, leaf64_high3⟩, ⟨⟨9231, 9⟩, 2133535116800734170148947492306854450082418044281999728606252902869596373264751251122441865248885809163132075140000, leaf64_low4, leaf64_high4⟩, ⟨⟨9735, 3⟩, 3122616520672824112075016416718377178723659588798626518065239008531855590417512854217422981525893194328836410544000, leaf64_low5, leaf64_high5⟩, ⟨⟨2544, 3⟩, 2203997951734189991479687463664003570938970327291768231941303925168291028652235938666284132073878808906649537108000, leaf64_low6, leaf64_high6⟩, ⟨⟨2424, 7⟩, 267042415632424860124612239521758808634357417316895420576647919469247673115913964098594790965297290078988957159500, leaf64_low7, leaf64_high7⟩, ⟨⟨13831, 7⟩, 945182110767218055025279994895777446339090219074725795644425471895418203352701877193320582094655653584481170330000, leaf64_low8, leaf64_high8⟩, ⟨⟨11576, 6⟩, 2133535116800734170148947492306854450082418044281999728606252902869596373264751251122441865248885809163132075140000, leaf64_low9, leaf64_high9⟩, ⟨⟨11576, 2⟩, 3981689603331271426009287060193835579531455963208689763326919961027068865747224784834240665171447022173466903264000, leaf64_low10, leaf64_high10⟩, ⟨⟨7105, 5⟩, 6022357424016693642780470157258767995944084332256730450162353913941359113416422888844698732879232435518888157648000, leaf64_low11, leaf64_high11⟩, ⟨⟨7105, 10⟩, 481145217503401727228511246563705256482781568503290583793966754184974897706693827094164086259581134941999576762400, leaf64_low12, leaf64_high12⟩, ⟨⟨2424, 13⟩, 25330880568561443874677503863206835561887617871202651323270602646797207849852410308780991600136771516064095364844, leaf64_low13, leaf64_high13⟩, ⟨⟨10552, 6⟩, 341953735608825306719426324217745443722262754232226861061804604785424405034352371769629170095304288378850716244000, leaf64_low14, leaf64_high14⟩] }

def tree64 : ProofTree 39 := .leaf leaf64_data

theorem checked64 : CheckTree geSystem63 graph tree64 := by decide +kernel

def normal65 : IVec := tab [0, 766111, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def beta65 : ℤ := 1613240

def geSystem65 : LinearSystem 40 := leSystem63.append normal65 beta65

def leSystem65 : LinearSystem 40 := leSystem63.append (fun i => -normal65 i) (-beta65)

def leaf66_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high0 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf66_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high1 : Dual 40 := { den := 1, massCoeff := 1, terms := 3, row := tab [26, 31, 34], coeff := tab [1, 1, 1] }

def leaf66_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf66_high2 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf66_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high4 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf66_low5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_high5 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_low6 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf66_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf66_low7 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf66_high7 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf66_low8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [38], coeff := tab [1] }

def leaf66_high8 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf66_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_high9 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf66_low10 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf66_high10 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [38], coeff := tab [1] }

def leaf66_low11 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf66_high11 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf66_low12 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf66_high12 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf66_low13 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf66_high13 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf66_data : Leaf 40 := {
  den := 8878484328492584756760565804023280135213043509075177568963886892710189964278700197735443655911280738834118939622094335211979059180
  productCount := 84
  products := tab [⟨0, 28, 204103087050907591222191649198218169095049375443111389350939983479728579306365291343771499470275545179103583401585511174665808000⟩, ⟨0, 42, 544374219039427984179480500854225686038912713773086873495134817251772429770407864649737999317070687652879192517805443673159753600⟩, ⟨0, 44, 84023510599821579351722429717247542797804238155602638202831759760582270029907477982215081012211226012217721242608546398403432000⟩, ⟨4, 36, 904460977232868047172768191821210036228893438164224379213157120139379348838913967773906343286678429416339476134053050039085592000⟩, ⟨5, 42, 744200437287958380859862533772450458659434418647835972282520933915852451447478123700827660349221066778778270473032550978971528000⟩, ⟨7, 38, 287562244104112719616691068505991590465899524915800661919542972675892897160385106832520169294153399685538651918023311290622272000⟩, ⟨10, 33, 340824732695373520850876650292609994458143870701548769165677131722387454887788490343725920420613674291401377273280987950017760000⟩, ⟨10, 38, 204663194315042902943438058773405375925716360556841113251463968066665265857699993021443759348075423184534712884026744739909128000⟩, ⟨11, 22, 242024679264813664483703584020555691186597286662455614488596694900998092965151955947815128137995320072495138710775358659772296000⟩, ⟨11, 35, 817504977149299035077322226606567634458864789649550008096216786078870037671426718326605117257281385990392404181296999255272792000⟩, ⟨11, 44, 1428128286428879569976207266337532363406348391545259052813117849522403169739596675187377904723701271064250945487256759876222674000⟩, ⟨11, 53, 12791425172840403042946817777690158397404674426490888930238403284894213408090669293779592372968152986498143657389841828000⟩, ⟨12, 22, 749550992100746843626324504814146034780095120161771136754314077261761851590617363038333265296011915916363159733408860003514088000⟩, ⟨13, 50, 496613718629322904426710513431135204066876618148416320473944693773664285392772847355547707101277537280943030009178389058685496000⟩, ⟨14, 14, 901233078349912062346431166585298015999094905536994863430507354189133179077905434692321691379553374617478988617955721955672590400⟩, ⟨14, 15, 178461995712853873731966567640653072475068298126137596718912347364184787936218897958875582451396707845045344280783311278351008000⟩, ⟨14, 20, 474731241724209977535575457094149086137461260629625978985206821643122958352518587204028248767893460885867208492083706025715864000⟩, ⟨14, 35, 1100324975703931309088866519075009488518823876587542810539362346836229071773418012949434814451934189074526369491880864730089388000⟩, ⟨14, 40, 2163553377446024897145787853462241334805471388426681503164347462324492845128692404823872031531865883072399649311903472095194464000⟩, ⟨14, 45, 1777474331674570614247314662687185256383312879234303390743921778051690330295673708399211256648045288346547723317111058277870400000⟩, ⟨14, 48, 1168738528892724718984153840790460566726242358386356313025598257171255520773672489647160582973320088074811614467154201986346853000⟩, ⟨14, 53, 35260744036288250984512627504829463006233169463693951432442170515560316473823974787518186683293549510448229676253133964000⟩, ⟨15, 15, 696742040437234994699073510996159557056530659444253565665484584860732650210630394777784995389001160392791941096219598124279580000⟩, ⟨15, 21, 267842542727699403229568817858443843130877644087077460103551967147420353514330765009228632545071092528332020899622550697927364800⟩, ⟨15, 25, 1411240557919122627270107537396013127516001121408735462942726228365623301824335938064457103976187623726811119491981300645200853000⟩, ⟨15, 27, 1240711265707536338179515005991476216364328991876298272573694784191196229206578242187810980433732689059896975254638078505997344400⟩, ⟨16, 16, 339971415986121481107951038649756626283506397093017645590446423145173819139173997805310111783330841822630563810299282972823312000⟩, ⟨16, 25, 492236295156654960760706554380507678854487662131281985200572917036840280072538058897863708681393486268700531222098938140954808000⟩, ⟨16, 44, 417706467943524094348118945731488535250078526620061296824821617842147227619483321473814645312290642761438714979521098695299544000⟩, ⟨16, 45, 832724417908491539616563947884672146961770140100461725244885256244572942123790227629112650084472947537201343904619354376427144000⟩, ⟨16, 53, 4481369980966874296287069487259471140702259948806043623599170100475798254967592575063537407069184388920815473062890808770000⟩, ⟨17, 17, 1877442107013293906979027550776242844643070141780598284718571403290682054533653447319753526846293128745028528083479275709664680000⟩, ⟨17, 21, 1781912832339428935267722192883393630302403065420489399210890264171912754224300011475027256752160593967389744469851568971819808000⟩, ⟨17, 33, 740617282208343575987661255708710250771533437223471026383486241561366869935308426529333667173296337556938178765250741805156683200⟩, ⟨17, 43, 2133023945678838163296395068982199941702779869235555269202482640492974546980998255224076070952705107164368968629095398610804168000⟩, ⟨17, 45, 1173537468016431838154031508445226244190061793582440025227994032856900942989036404291869282436351374068800343566862738682504272000⟩, ⟨20, 20, 417288761475580570253770826785757046714828448093441235527996796224305080391863838152340830666978352118677276264541577596604244456⟩, ⟨20, 38, 287562244104112719616691068505991590465899524915800661919542972675892897160385106832520169294153399685538651918023311290622272000⟩, ⟨20, 40, 368362645938153966498349077515720344542288580254509012801989023375914398716222039111391860480130279145052371532755127348745258800⟩, ⟨20, 52, 105810755312956969013888086827028595787628522372187215389409298044474675187536069239430836940982500940629539174061394471373336000⟩, ⟨21, 27, 732108899204342446775252654732739084797459716263334331367502114655548164903266805907006465491205759881567201331774116169996920000⟩, ⟨21, 33, 267842542727699403229568817858443843130877644087077460103551967147420353514330765009228632545071092528332020899622550697927364800⟩, ⟨21, 40, 437521461244343376135551449933920798775265097479313897725242140067422982203007809028385179453409176474676972351836249014442870875⟩, ⟨22, 22, 1773914029172873055637451818558610020854713773617764801120895549189026552977460988471242956992409896428624668389382507513548762000⟩, ⟨22, 33, 210935911779393698487729382594702794626309127752761986618628039082181695892215533278606182497898160622464502500342693514206456000⟩, ⟨22, 45, 881421397646939090945059283404094182151940219080075658665486422969334588607426532214674024599659438126097791401262765941473024000⟩, ⟨23, 45, 433096794473877083812943255615731236860226723501236362769067769822838692674482447485563913510096888550780774535071694443803056000⟩, ⟨25, 25, 146421779840868489355050530946547816959491943252666866273500422931109632980653361181401293098241151976313440266354823233999384000⟩, ⟨25, 33, 721095170494577073556575572801826627868803884814241253747483393410614676128072298351598800158943042866274589073621907500342144000⟩, ⟨25, 36, 285340656927783047802594258644233311800371870984127294630300520785627964394930957366879562300224526078573736498384688675583472000⟩, ⟨25, 37, 740617282208343575987661255708710250771533437223471026383486241561366869935308426529333667173296337556938178765250741805156683200⟩, ⟨25, 53, 314375692410671903146752123236646408356436461983744017456858020067215119173937386391633582217017540477041922785566371536000⟩, ⟨27, 27, 1304942058624243658439136031858662730841905656593354343041140320201094330194336879889539071819227369555134105690494178245167587000⟩, ⟨27, 28, 9546757297542451847489609397981172425413599819113274663189128259535691612717086208015118523609662597087103094590290038815013600⟩, ⟨27, 33, 74483928579819464917494435739282637211700065702813300644009138266511687918010823602802518682525052141703069446048403826325190000⟩, ⟨27, 38, 987486729283875054325002382919435300075597103534131606694402515262394233648080971195792269731688847592486625705967575858591036000⟩, ⟨27, 40, 530058763385939117502408163589402409291620766076140026075575479484668250735933741698749864295939475539761544953371327528236576000⟩, ⟨27, 45, 823170728569554457313342479216654734959503772482482358375645363835461621176003062439449292565548390821682664182553485466036272000⟩, ⟨28, 52, 277732606345256192495585710336828658955271526523749453622343660668429857915876483730651732629330547602443170753822463994991768000⟩, ⟨30, 33, 964850956967926794868542341664304072085687956640162931477170830995080556720999559079647088404938940846671485171131507371147456000⟩, ⟨33, 33, 51719325942026098358244680039548487508551346592866089922908092901173940969865379651188700351205744943442752687197881957852209600⟩, ⟨33, 45, 1173537468016431838154031508445226244190061793582440025227994032856900942989036404291869282436351374068800343566862738682504272000⟩, ⟨33, 53, 35260744036288250984512627504829463006233169463693951432442170515560316473823974787518186683293549510448229676253133964000⟩, ⟨35, 40, 782395167028479099685067988593169648197689272531926992511936603338959554007733616817790747969389589853230403039411126169552264000⟩, ⟨36, 36, 719877104328201098770162438388310028835241716089892873251288320110934583769747851901680558942458341780351827943429978602537512000⟩, ⟨36, 48, 588042933213445486762307862266527591415541278760364898634874317224169147871270684669595737073155438797775633611408419003230968000⟩, ⟨37, 37, 193947472282597868843417550148306828157067549723247837210905348379402278636995173691957626317021543537910322576992057341945786000⟩, ⟨37, 38, 760108048327517925930920624600260767664321811995035518962121317786575398796119016038873170441026168253213345081766731271169216000⟩, ⟨37, 53, 1258808562095490560147100801922411829322524149853874066138185487405503298115515899914399264593579717523001799442236882514800⟩, ⟨38, 44, 193392727037345113663007334933361176063328962672334257038464915039703218214051073085137945537676927461784286450809241776391265600⟩, ⟨38, 45, 556217100704335049128561285137697386345905833432734406795026160653090117719651512048540416109598427199081928525242784885569764000⟩, ⟨39, 42, 446716190526514727958004364282892596509919387762281531409604492144311607538459882941084791293433268693887088199696590495494976000⟩, ⟨40, 40, 901820292355834185249984132401569120529413442140271138784518081512362971656236340937393814183041518291361112068378900233126392000⟩, ⟨40, 42, 613889006408534751926808629089996753175976681866819550323338061766428219183077029537071243762763752760059229952446823858166664000⟩, ⟨40, 43, 17173083726720464638617672611455493918055411666876877053705781975567104835255106718479807015390689004431345992203036240034744000⟩, ⟨40, 44, 1181706389162233527270533629721839116827697532379992973326908702938287198563531907656429688629139508042265800012359929539540376000⟩, ⟨40, 45, 105226480435134580363441028031081367177892122450670760732040169260660067553503883537233306393564281070115625220372974650049927680⟩, ⟨40, 52, 357372952421211782366403491426314077207935510209825225127683593715449286030767906352867833034746614955109670559757272396395980800⟩, ⟨42, 52, 215453612619967164040412620589423426223692161741767735573691954249582039227346172055508033818976409673391446988124644758696768000⟩, ⟨43, 45, 36802007406070384324001395813979234634755016919276043261205758679246396683220270149032373997749165659237330064120081807659948800⟩, ⟨43, 50, 213827370255950832479374602118133275580729738356893136173419323006773239367558611507270560439801762253081816956320737099741508800⟩, ⟨44, 49, 726172325919548536362288344485327143284932615870514364426839709741534320356211696285594432143086835509912517796844746933938303000⟩, ⟨45, 45, 688766581222271047742900724791649092413739948692455065763985034580104254609312415156372366172008494916305450681971084734485944000⟩, ⟨50, 52, 29562100843666415820750288812838480651391724190150983696223826686020621087103962841689434717947789840036645542626980253378344000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 14
  halves := tab [⟨⟨6640, 3⟩, 459618504741532435536336876698260233056844142806551973367931137040525153021341536757091501648025801549155607319100706035374329000, leaf66_low0, leaf66_high0⟩, ⟨⟨6640, 9⟩, 166928024192046631598878246582796528425563296484612840174211784373550048410376313484447665841729470557762742711519995038269568000, leaf66_low1, leaf66_high1⟩, ⟨⟨13831, 3⟩, 361859621583705161730173840936578937347554787903507528718260407392007874228752437928258640982235246038061374939055535095695712000, leaf66_low2, leaf66_high2⟩, ⟨⟨9231, 9⟩, 864406886000254674705866118262750711192152181641494027671926514192612869290076766062358998994162024261005522772556459455082172000, leaf66_low3, leaf66_high3⟩, ⟨⟨2544, 3⟩, 882467529103742276229766803260659647469140754188579788866427783117808293800975750573615683164209538974378766052673355587918711680, leaf66_low4, leaf66_high4⟩, ⟨⟨9247, 9⟩, 784139637857974036362180737731615957335253797108363841993568569009726464941976055205344350528964594512880861017202455324891288000, leaf66_low5, leaf66_high5⟩, ⟨⟨13831, 7⟩, 723058379410459563221798257244824025174791395390795177615403861929606643167720222459326874543845468290744796880048671689796200500, leaf66_low6, leaf66_high6⟩, ⟨⟨6624, 9⟩, 51025771762726897805547912299554542273762343860777847337734995869932144826591322835942874867568886294775895850396377793666452000, leaf66_low7, leaf66_high7⟩, ⟨⟨9246, 5⟩, 1293750213080752957263247066691931297650877492728109290563216346895698897861315475775841924061585310570769488335856546639413912000, leaf66_low8, leaf66_high8⟩, ⟨⟨11576, 6⟩, 712313925581677496013264838749082320795902977907477570858008309106903752421641618500612281818898607530510500238198145016455456000, leaf66_low9, leaf66_high9⟩, ⟨⟨7105, 5⟩, 268070177738963774703059684182442341655635502167129995071433855113773949270135572869989741152082917128351626750270825365276650000, leaf66_low10, leaf66_high10⟩, ⟨⟨7105, 1⟩, 568025420290495257351328915223413847509309875190077733089333667514515837541080595241845299638416364260620682039739371155085232000, leaf66_low11, leaf66_high11⟩, ⟨⟨4803, 2⟩, 1716630018013402620144233506925970068760961015291283005445379840264536315143244877611699794401246815014685128172794564359897144000, leaf66_low12, leaf66_high12⟩, ⟨⟨2424, 13⟩, 26190219134850974094882999233399676565293946406416948191049820888991720353471652429068024268309693850415946542681326655156232000, leaf66_low13, leaf66_high13⟩] }

def tree66 : ProofTree 40 := .leaf leaf66_data

theorem checked66 : CheckTree geSystem65 graph tree66 := by decide +kernel

def leaf67_low0 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf67_high0 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf67_low1 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf67_high1 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf67_low2 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf67_high2 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf67_low3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf67_high3 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf67_low4 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_high4 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf67_low5 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_high5 : Dual 40 := { den := 766111, massCoeff := 766111, terms := 2, row := tab [8, 39], coeff := tab [766111, 1] }

def leaf67_low6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf67_high6 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf67_low7 : Dual 40 := { den := 766111, massCoeff := 0, terms := 2, row := tab [14, 39], coeff := tab [766111, 1] }

def leaf67_high7 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf67_low8 : Dual 40 := { den := 1, massCoeff := -1, terms := 3, row := tab [26, 30, 34], coeff := tab [1, 1, 1] }

def leaf67_high8 : Dual 40 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf67_low9 : Dual 40 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf67_high9 : Dual 40 := { den := 766111, massCoeff := 766111, terms := 2, row := tab [15, 39], coeff := tab [766111, 1] }

def leaf67_low10 : Dual 40 := { den := 766111, massCoeff := 0, terms := 2, row := tab [8, 39], coeff := tab [766111, 1] }

def leaf67_high10 : Dual 40 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf67_data : Leaf 40 := {
  den := 4472868876050240656173967895428063588803028
  productCount := 78
  products := tab [⟨0, 49, 36879821009252312649598438069580840538772⟩, ⟨1, 37, 598059582210497417132661273590004288830644⟩, ⟨4, 21, 356001905946928202484428670067332832963334⟩, ⟨10, 17, 603829357379518282899631729628000308931136⟩, ⟨10, 42, 318330103043297942075679897493392426956636⟩, ⟨10, 53, 1233147737099957350667019606382028648⟩, ⟨11, 20, 790570310363574320180290362972021189249256⟩, ⟨11, 23, 417052187907748383656814956146171923599208⟩, ⟨11, 44, 1100270021151042129725352354141210555757296⟩, ⟨12, 22, 732402930233920170224075318882633808504864⟩, ⟨14, 20, 314688630082134949740982192495179664243516⟩, ⟨14, 30, 554781354914121892480237247410406172514076⟩, ⟨14, 35, 115116244102776685376543112829035067620348⟩, ⟨14, 36, 218882745553935548219917783551375211008792⟩, ⟨14, 37, 170336517264322523969847738645666373409300⟩, ⟨14, 40, 442981895029515075142569735159933095012232⟩, ⟨14, 48, 1100270021151042129725352354141210555757296⟩, ⟨15, 15, 377527214937148852242999725709688971364670⟩, ⟨15, 27, 29895636703762780321940014595574570925724⟩, ⟨15, 40, 1800179829521443271328113199269899167787996⟩, ⟨15, 50, 179551328678346152398122200672723464525316⟩, ⟨16, 20, 151747749878442576599584196190059380108730⟩, ⟨16, 28, 30454415552919810107421462109563207935924⟩, ⟨17, 17, 700479733384812473570712008070306433715908⟩, ⟨17, 30, 390852270320049315295399625271871639118624⟩, ⟨17, 39, 230453600205863261275943196278662172536660⟩, ⟨17, 49, 354853187956958108934918342577945265997328⟩, ⟨17, 52, 56632168663027191176081758270869323193520⟩, ⟨17, 53, 39751962252101601605278428464756684⟩, ⟨18, 28, 199999184652943451168521734169098964600736⟩, ⟨19, 33, 36879821009252312649598438069580840538772⟩, ⟨19, 38, 449856028824470824385674586229061477073180⟩, ⟨19, 40, 231803351016198515062350038256097347926300⟩, ⟨20, 20, 479341272668238195917275036102972787464232⟩, ⟨20, 25, 41826029318168372026760562019021951889158⟩, ⟨20, 28, 1292142757087531888495691314024375109024694⟩, ⟨20, 37, 166582353164855365476095701303333046847906⟩, ⟨20, 38, 151747749878442576599584196190059380108730⟩, ⟨20, 44, 78705850327420684676359000088602792427930⟩, ⟨20, 53, 192420584506948746918277537054465730⟩, ⟨21, 27, 575280014428016583916778230780373678912504⟩, ⟨21, 48, 23117059228078117759277805255359963292120⟩, ⟨22, 22, 930533156132480804290865796819209404616750⟩, ⟨22, 39, 504542950778552079774810119874004998094778⟩, ⟨22, 42, 144035448189069536703831289120080218005400⟩, ⟨25, 25, 355579818403182858929447557632793494887048⟩, ⟨25, 30, 30840955549674627525798529606004009185736⟩, ⟨25, 32, 36879821009252312649598438069580840538772⟩, ⟨25, 34, 1161418119819135232909889092753138988137116⟩, ⟨25, 36, 155544185775223435397037132832355270385184⟩, ⟨27, 27, 680309629030334085661617782507723649609840⟩, ⟨27, 40, 957439792347682011875058290329604207264792⟩, ⟨27, 50, 419960392120708044063734571633486906147456⟩, ⟨28, 28, 156457301483189591457634473077355845077852⟩, ⟨28, 40, 280867220697164931248327063486568065334892⟩, ⟨28, 42, 994681627699567598195031354899871948049760⟩, ⟨28, 44, 199999184652943451168521734169098964600736⟩, ⟨28, 45, 199999184652943451168521734169098964600736⟩, ⟨28, 49, 460441581408432640465239341819283873704864⟩, ⟨28, 52, 262365411461637401001509284625661988756800⟩, ⟨29, 45, 492371455547235089714208813377939415668436⟩, ⟨30, 33, 603010918574992027663004127586681937284752⟩, ⟨33, 40, 752919498636703510381105471339740109613452⟩, ⟨33, 50, 716039677627451197731507033270159269074680⟩, ⟨34, 38, 144035448189069536703831289120080218005400⟩, ⟨34, 45, 73759642018504625299196876139161681077544⟩, ⟨36, 45, 73759642018504625299196876139161681077544⟩, ⟨36, 46, 199999184652943451168521734169098964600736⟩, ⟨36, 48, 622694867608215437685713536654878293989664⟩, ⟨38, 40, 35626581635974772153114405639771131180976⟩, ⟨38, 50, 318330103043297942075679897493392426956636⟩, ⟨38, 53, 1834159315589801042332116885783164872⟩, ⟨40, 44, 537479400226973967811323718696117301117336⟩, ⟨40, 49, 64621048842494957242431412561155212748972⟩, ⟨42, 44, 449856028824470824385674586229061477073180⟩, ⟨42, 53, 2191292657656869889382354393209413212⟩, ⟨46, 53, 204222758168450252584331086588439332⟩, ⟨50, 50, 139230422706287887888101016242487266805564⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨13831, 3⟩, 245650974195103056986857884493179571335922, leaf67_low0, leaf67_high0⟩, ⟨⟨13831, 7⟩, 410854891176329713148497741703452616167276, leaf67_low1, leaf67_high1⟩, ⟨⟨6640, 3⟩, 159349998696965273139924559781606327174138, leaf67_low2, leaf67_high2⟩, ⟨⟨2544, 3⟩, 542777505516781591133155086384457648946431, leaf67_low3, leaf67_high3⟩, ⟨⟨11576, 6⟩, 426574233907039349480828366466770233263162, leaf67_low4, leaf67_high4⟩, ⟨⟨11576, 2⟩, 330147305546322646278645941646816952694960, leaf67_low5, leaf67_high5⟩, ⟨⟨9231, 9⟩, 340154814515167042830808891253861824804920, leaf67_low6, leaf67_high6⟩, ⟨⟨9246, 5⟩, 592426289904443082718213951190864323852309, leaf67_low7, leaf67_high7⟩, ⟨⟨6624, 9⟩, 631334731159777863011147870835776954478888, leaf67_low8, leaf67_high8⟩, ⟨⟨7105, 2⟩, 417832000718239424035913446692474829095050, leaf67_low9, leaf67_high9⟩, ⟨⟨4803, 2⟩, 375766130714071613409974154978802306989972, leaf67_low10, leaf67_high10⟩] }

def tree67 : ProofTree 40 := .leaf leaf67_data

theorem checked67 : CheckTree leSystem65 graph tree67 := by decide +kernel

def tree65 : ProofTree 39 := .split normal65 beta65 tree66 tree67

theorem checked65 : CheckTree leSystem63 graph tree65 := ⟨checked66, checked67⟩

def tree63 : ProofTree 38 := .split normal63 beta63 tree64 tree65

theorem checked63 : CheckTree leSystem61 graph tree63 := ⟨checked64, checked65⟩

def tree61 : ProofTree 37 := .split normal61 beta61 tree62 tree63

theorem checked61 : CheckTree leSystem59 graph tree61 := ⟨checked62, checked63⟩

def tree59 : ProofTree 36 := .split normal59 beta59 tree60 tree61

theorem checked59 : CheckTree leSystem57 graph tree59 := ⟨checked60, checked61⟩

def tree57 : ProofTree 35 := .split normal57 beta57 tree58 tree59

theorem checked57 : CheckTree leSystem55 graph tree57 := ⟨checked58, checked59⟩

def tree55 : ProofTree 34 := .split normal55 beta55 tree56 tree57

theorem checked55 : CheckTree leSystem53 graph tree55 := ⟨checked56, checked57⟩

def tree53 : ProofTree 33 := .split normal53 beta53 tree54 tree55

theorem checked53 : CheckTree leSystem51 graph tree53 := ⟨checked54, checked55⟩

def tree51 : ProofTree 32 := .split normal51 beta51 tree52 tree53

theorem checked51 : CheckTree leSystem15 graph tree51 := ⟨checked52, checked53⟩

def tree15 : ProofTree 31 := .split normal15 beta15 tree16 tree51

theorem checked15 : CheckTree geSystem14 graph tree15 := ⟨checked16, checked51⟩

def normal68 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta68 : ℤ := 20

def geSystem68 : LinearSystem 32 := leSystem14.append normal68 beta68

def leSystem68 : LinearSystem 32 := leSystem14.append (fun i => -normal68 i) (-beta68)

def normal69 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]

def beta69 : ℤ := 20

def geSystem69 : LinearSystem 33 := geSystem68.append normal69 beta69

def leSystem69 : LinearSystem 33 := geSystem68.append (fun i => -normal69 i) (-beta69)

def leaf70_low0 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf70_high0 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf70_low1 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf70_high1 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf70_low2 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf70_high2 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf70_low3 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf70_high3 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf70_low4 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf70_high4 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf70_low5 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf70_high5 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf70_low6 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf70_high6 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf70_low7 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf70_high7 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf70_low8 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf70_high8 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf70_low9 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf70_high9 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf70_low10 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf70_high10 : Dual 33 := { den := 2, massCoeff := 1, terms := 3, row := tab [15, 20, 22], coeff := tab [1, 1, 1] }

def leaf70_data : Leaf 33 := {
  den := 30837853437311023261489017914671198968949788866766662752050137062700551180298133163362070705095512
  productCount := 67
  products := tab [⟨0, 38, 6045179348243395620805845990531927592962031766157055628018621489750183143016429302395351417936000⟩, ⟨1, 36, 7334635338694167285526936671280575567905267085881807732365302320002915092100178325724549600200000⟩, ⟨1, 46, 8661620948701898427647261189532852911816705983989104357052177440892525673450295348666928708681600⟩, ⟨10, 15, 1826752953118591043616244727223802073837860674392714041830597874558869714192232722320348109708000⟩, ⟨10, 27, 10572155149751906494678686400712512952184175234602880382925389895881403129611036738318697238128000⟩, ⟨10, 33, 13393574575455718009329719539295372974708672912087404455689942880017104891547792828306117445347200⟩, ⟨10, 40, 4692749295925872054566123153354586609726442380938099594562611783870464129457717958738934053384000⟩, ⟨10, 42, 2261137503408008776904826890473059115272691871537368246811759901209704356560638784665383423984000⟩, ⟨10, 46, 390355275972134022622136826499658199000752892446930526853309479309297197025415960401430319088000⟩, ⟨13, 46, 2168301572001463203783900653447320152261994582263809410880492498350861774102115217542319975559125⟩, ⟨14, 35, 1875717465264037813857504895170007077878875496592931119240490188722303335397385351990790430174400⟩, ⟨14, 45, 502248644980433025849329141587508106206180431649959472661424248622711377280258320386205133680000⟩, ⟨15, 15, 2644173083212068994146023937353573151702413962576987050183006462635394339768236004496052275062000⟩, ⟨15, 19, 3814181946538246384199984307350607612867882867514350121595626570198474980408867002553975723088800⟩, ⟨15, 45, 4237291621621180001287622651011556938771531397401032131186305950975729879161385463288808501856000⟩, ⟨15, 46, 7290644280601428243364109098750591238018467017668883070553954871270119014634751248672235284112000⟩, ⟨16, 16, 5476415311353887141510909236599515112532976354897713270698929712309916021027258051355928459343200⟩, ⟨16, 20, 1137469677115521680673521654267446637252193879220359035215996064708648799528978474776299003572000⟩, ⟨16, 28, 3934732589856043877405916538482550539097838024799609885304572832415395086614073534461305405164000⟩, ⟨16, 35, 5687348385577608403367608271337233186260969396101795176079980323543243997644892373881495017860000⟩, ⟨17, 17, 4449492495688081952145756769486818242610010469762940962517937622012689050093991354347160737147360⟩, ⟨17, 21, 5139677800299764631191468215578832953509913083884585270235241477572413094167976811952165867992000⟩, ⟨17, 28, 9183891427104980888435557804187578883352019875437565504770708859195085587243216960334964996236800⟩, ⟨17, 29, 4369149497454165650238546291991231967069382456811278417531111371379514261269647504064773620896000⟩, ⟨17, 34, 4369149497454165650238546291991231967069382456811278417531111371379514261269647504064773620896000⟩, ⟨17, 35, 1709950166830132018790278144379955896578823855823934678816313608217208180468887122905691894896000⟩, ⟨17, 36, 1541903340089929389357440464673649886052973925165375581070572443271723928250393043585649760397600⟩, ⟨17, 38, 1275618068326725451381543300660723794045893629919648877824672135074849165046860842676856058240000⟩, ⟨17, 39, 4783462507209681933980178339251587105246849800843079360416957414770364661898909112113896946448000⟩, ⟨17, 46, 8236020279992549665104377116183642074282958283200420786694033294548964397239904305981885305538400⟩, ⟨19, 46, 763318485193034351167049734986955389135135606517512663896322991718675212005145071082004831880000⟩, ⟨20, 20, 826019646476747887155771677503741010385521745624308347002092380324137818705567701920883800213000⟩, ⟨20, 28, 9161359221078130309374520384264385022872654741667387641809040700204603400480683743358845504880000⟩, ⟨20, 46, 1436293522275550664058985638326139619884962012482815609764368851266811330425023657038687448041600⟩, ⟨21, 44, 719395026480526931270967557390505390071371971305773988057809849115889857659592399806679514960000⟩, ⟨22, 22, 6831217329512345395887394463744018482513175617821284219932915887912700947944779307025030584040000⟩, ⟨22, 37, 8553624368382090043150764621547254842337665570260477676011934721799344419491231482664918378848000⟩, ⟨23, 38, 6045179348243395620805845990531927592962031766157055628018621489750183143016429302395351417936000⟩, ⟨25, 25, 1954806304383092886895590757283540605862761250533076415846262605958977295841377985399659463376000⟩, ⟨25, 26, 689321493216674315242149854795278772588388343015109083302138268756770697335469831250055187001280⟩, ⟨25, 33, 689321493216674315242149854795278772588388343015109083302138268756770697335469831250055187001280⟩, ⟨25, 38, 3398626851706340881414311929095051953016995890735746640410774526933034180598314133193427546120000⟩, ⟨27, 27, 6831217329512345395887394463744018482513175617821284219932915887912700947944779307025030584040000⟩, ⟨27, 35, 1875717465264037813857504895170007077878875496592931119240490188722303335397385351990790430174400⟩, ⟨27, 38, 282486108108078666752508176734103795918102093160068808745753730065048658610759030885920566790400⟩, ⟨27, 45, 502248644980433025849329141587508106206180431649959472661424248622711377280258320386205133680000⟩, ⟨27, 46, 8661620948701898427647261189532852911816705983989104357052177440892525673450295348666928708681600⟩, ⟨28, 28, 4734474986168247917529070306466808778751870143661319211585990074776247746494982789433115446864000⟩, ⟨28, 35, 1709950166830132018790278144379955896578823855823934678816313608217208180468887122905691894896000⟩, ⟨28, 38, 1777804294560450737174875923792234901879260401521053885048110134149216059180054063557733648352000⟩, ⟨28, 39, 346495132604478514462346171836775255292803129250646197993387065903758186123683830019247137168000⟩, ⟨28, 42, 4739520883592907324212961590098984482913084663804592281551607914606714602508791559656597847936000⟩, ⟨30, 30, 5178911981981442223795983240125236258498538374601261493672151717859225407863915566241877057824000⟩, ⟨35, 36, 5687348385577608403367608271337233186260969396101795176079980323543243997644892373881495017860000⟩, ⟨35, 37, 1875717465264037813857504895170007077878875496592931119240490188722303335397385351990790430174400⟩, ⟨35, 38, 5687348385577608403367608271337233186260969396101795176079980323543243997644892373881495017860000⟩, ⟨35, 40, 1875717465264037813857504895170007077878875496592931119240490188722303335397385351990790430174400⟩, ⟨35, 44, 1737800895593158123251213638464154584690851759919992970468882876638213443724828225352679033235000⟩, ⟨35, 46, 1666039625944627094432827620727884410777577758123604971072016834891057634338348415738731732633000⟩, ⟨36, 44, 12215894079327546485947949913605902355898306657623851344937936465024452303246494785230504211704000⟩, ⟨37, 38, 1509096886045462806605154497340167973583761713991644185728645370010623419138682553296593382516800⟩, ⟨38, 42, 4907720844941818008881164424376937879598539334255589735474031054594085662364671445141973109104000⟩, ⟨38, 44, 1020718359537967298872528291559286785150414032707269692584330804974260574368364502273348888528000⟩, ⟨39, 44, 1571843210771287241577973289230419786753031671285091611770971908189621480255255044431973056716000⟩, ⟨40, 45, 502248644980433025849329141587508106206180431649959472661424248622711377280258320386205133680000⟩, ⟨42, 46, 568734838557760840336760827133723318626096939610179517607998032354324399764489237388149501786000⟩, ⟨46, 46, 3927185960145540407131685525891133321471040059920163275378075951548023366316241154852803147568000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨11576, 6⟩, 1390444235829888016167740193586544180659686631389066546537070158183841223543027543330054534336000, leaf70_low0, leaf70_high0⟩, ⟨⟨11576, 2⟩, 955980070855756221401613088097662929352843833602532860263754914828468835515243687023102851446512, leaf70_low1, leaf70_high1⟩, ⟨⟨9246, 5⟩, 6831217329512345395887394463744018482513175617821284219932915887912700947944779307025030584040000, leaf70_low2, leaf70_high2⟩, ⟨⟨2544, 3⟩, 835514125171882920341470202532519642688803604769415339496369304235909517771148939873997407112000, leaf70_low3, leaf70_high3⟩, ⟨⟨13831, 3⟩, 4276812184191045021575382310773627421168832785130238838005967360899672209745615741332459189424000, leaf70_low4, leaf70_high4⟩, ⟨⟨2544, 12⟩, 5367841067135501846127538066270416659390026047888807513540076963726328628722162698464061081758000, leaf70_low5, leaf70_high5⟩, ⟨⟨6624, 4⟩, 453025115661259421846887020051019903562258865735892090975614149124955613756673716898197201376000, leaf70_low6, leaf70_high6⟩, ⟨⟨2424, 13⟩, 284367419278880420168380413566861659313048469805089758803999016177162199882244618694074750893000, leaf70_low7, leaf70_high7⟩, ⟨⟨10552, 6⟩, 4634622756339672152981901974741606593916453416682053769691894049140441865261297009621606216224000, leaf70_low8, leaf70_high8⟩, ⟨⟨13831, 7⟩, 2644173083212068994146023937353573151702413962576987050183006462635394339768236004496052275062000, leaf70_low9, leaf70_high9⟩, ⟨⟨5059, 2⟩, 3163856050122722850844686243953348344682245631365294764619468795835675798387703896603434613424000, leaf70_low10, leaf70_high10⟩] }

def tree70 : ProofTree 33 := .leaf leaf70_data

theorem checked70 : CheckTree geSystem69 graph tree70 := by decide +kernel

def normal71 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta71 : ℤ := 20

def geSystem71 : LinearSystem 34 := leSystem69.append normal71 beta71

def leSystem71 : LinearSystem 34 := leSystem69.append (fun i => -normal71 i) (-beta71)

def normal72 : IVec := tab [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]

def beta72 : ℤ := 20

def geSystem72 : LinearSystem 35 := geSystem71.append normal72 beta72

def leSystem72 : LinearSystem 35 := geSystem71.append (fun i => -normal72 i) (-beta72)

def leaf73_low0 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf73_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf73_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf73_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf73_low2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_high2 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf73_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf73_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf73_low4 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf73_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf73_low5 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf73_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf73_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf73_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf73_low7 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf73_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf73_low8 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf73_high8 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf73_low9 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf73_high9 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf73_low10 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf73_high10 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf73_low11 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf73_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf73_low12 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf73_high12 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf73_low13 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf73_high13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf73_low14 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf73_high14 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf73_data : Leaf 35 := {
  den := 224147381993524762977796237629246634600461822252428645619583771081831123839187893451005272634454344575777033473334741086255120
  productCount := 86
  products := tab [⟨2, 44, 8874476693801924414049046811629392806306956475958566917946002361168276561257235996262085373148908262044993195672490135510000⟩, ⟨8, 48, 7878521112047101362811305429555996224730453954052094557332931044210651750089276043882182746536414665978181255309546853920000⟩, ⟨10, 41, 30995157111477879488119731804559634347001796833063025567440435778370216910558647492871280084718041831837742922544217990440000⟩, ⟨11, 23, 4422361980391547914504310643765829448886860731944817978158168095480859609045439424216525320498711264480276092998520822312000⟩, ⟨11, 35, 26356622411673953719921459113659866164270377441362316128910814995288227083351425832631585526892901183827410085915701643518400⟩, ⟨11, 37, 16646267361697446376848377370029927429229707849204887524547912250319690532766348615342432233118001522667371396689005429608000⟩, ⟨11, 38, 22414392563774003377198163947086809259358141499278209015612188820779304229003990344844809913896099724707925671355660799402400⟩, ⟨11, 40, 6019663089797125709516094582945904540427936895540751236420335070351471909843093773497026359182206877093755709526796739176000⟩, ⟨14, 14, 12181735089007610531085958666895005032259859510477287508484885228684404472284777361328701040160923763428220473562859130110000⟩, ⟨14, 23, 15475415801269356451963097602665725769267313730013908229041823016573684434278924291540960074182162393450906365523952890456000⟩, ⟨14, 35, 18886531095071894737543762944286182682766001581267807278655739387938046488667909193589426477527715189340541503686009894568000⟩, ⟨14, 36, 18422788408581372638793011463359021309061486163790308779955223688311756900551224940968336915531040869622952606593693807728000⟩, ⟨14, 38, 2642640066468532016604285138456108272807497925959917461647739303628856875873996718041724641509722368400720068434215099608000⟩, ⟨14, 40, 13003769731655146997458476793729751936726860717138502940355162979994100163391627986322179797374836481509941610862826112630400⟩, ⟨15, 15, 8561052715330348512124298729790100758782623489307649276796322119047650920800135201156003786557538089298166055031675999771750⟩, ⟨15, 21, 19777405203330002979880732894488361111198360146421949131422519547746444907944697363098361688731852698271699121784406587708000⟩, ⟨15, 27, 42389123351899135638510813450953285538105873039451306845851622395759500514715029359638484054851127370536077119978732668257600⟩, ⟨15, 47, 15260863022144002299368962687378253112754479318657504010629575367339100751662291298617742920099472152992630244327258416614400⟩, ⟨16, 16, 46437225334670678293037862807043273812790594078365733955955807857864530752218915182028020539206039938920355268202121332095250⟩, ⟨16, 22, 47982906236821594055978105455590025809703805904143471395696751517536534502209141007676763737831470967563373817423046322074000⟩, ⟨16, 33, 3045433772251902632771489666723751258064964877619321877121221307171101118071194340332175260040230940857055118390714782527500⟩, ⟨16, 34, 5472486485560285666864251624924551599436372288735269749488225144442556475036579534855294383860695761881894365336071812672000⟩, ⟨16, 35, 1157369667664750604674603990383139892910058941442936782217496841004094882736866971334499651319936302480615783374646857112000⟩, ⟨16, 44, 6393963013437909045793454057806062863208344643217238704928992056640689003519363331334494111729473772499883709736955537072000⟩, ⟨16, 46, 42165688981357036056115357920262314448297493909533264484815008672753146569413447183371424590497613343509959183738371800856000⟩, ⟨16, 48, 13769163609166306203515488426709923109978314516172917924998424149723439657293488530065794609744834674795402476865008144648000⟩, ⟨17, 17, 21246976284410774034635759574842704610433238296190802296049053986363715467076699181050809397547344530712721209305886799433525⟩, ⟨17, 21, 41858202980541813535731510985523559460247131715519546956866135749648098258983355463264404056071029606382270832049727998884000⟩, ⟨17, 29, 4568538611724637631021281823610050294901022471190462984073821925254380479796991662643528135316402491660214149575676086502400⟩, ⟨17, 34, 1522716886125951316385744833361875629032482438809660938560610653585550559035597170166087630020115470428527559195357391263750⟩, ⟨17, 36, 33366879839254482300147266784867863783817233368243697511877235630932827886358212899712160212731693908372025715313540508201300⟩, ⟨19, 35, 16366945065132007416518461297996556266115474609621464503974246787450234523653903840913908229206310442546628893687920633227000⟩, ⟨19, 38, 5603598140943500844299540986771702314839535374819552253903047205194826057250997586211202478474024931176981417838915199850600⟩, ⟨20, 40, 47552676293897473694158823615858730251573400091156653524367774429253724728885911545190842865732199209987978252309640830864000⟩, ⟨20, 41, 56357657536928894829005716468564996874849976904040502576567960410455426247438276527221737900611318481182958921089434156936000⟩, ⟨20, 48, 7479018752320951581876030437349491461666518397130241633116301628773680885309723775327388545587171798941977220978127465928000⟩, ⟨21, 21, 13577506789144416830130304649672707867578340333238340163461182139897114471367920229423447483776898190531495016529609724484000⟩, ⟨21, 48, 16036919804364095594334792840677750385231282603476921591868953732005159431733304240071993781988889986063906886327677443832000⟩, ⟨22, 22, 11027675975312152691298867845820741397624714925274176060312632943861671417015693190255455678461467827945546955014798791468000⟩, ⟨22, 26, 7694492969653762353366533892283531536794585887811922497896721535491402944284951909424337731635974532362422245390749229645600⟩, ⟨22, 29, 2387049261317785237188302869764303435501399520689905113483726178996731014803406852486135241096496243312878133264713610160000⟩, ⟨22, 33, 7570879781008619359749635724195135164368666013062240506808620584295977886971665111360068855256615055428470288175402317096000⟩, ⟨22, 37, 18800743217980373203096499171303750685953996682401112137278197594771311826070885147636714197930279725517541140461719842636000⟩, ⟨22, 43, 224143925637740033771981639470868092593581414992782090156121888207793042290039903448448099138960997247079256713556607994024⟩, ⟨22, 44, 6927185339797705237986187533316011691633862715008718018069992130042169077396376707016056044029699694170219854282102675312000⟩, ⟨23, 37, 1354343961557341593788408697709172764915899788476024713934271227841649802356736576727783076368344394242170735429345063408000⟩, ⟨25, 48, 374822618123311093264183343596769385607995677245455000261073391651827829916454688040883108928028423490099091494241819388000⟩, ⟨26, 26, 2582964572009808327718098278153409517723729494154979271965553129155105480935158938586469772408001248685932535751612640136000⟩, ⟨26, 29, 1658570274275031962371957163103675103758002013688662400732402978281766697706426346870123355150874186817711201897353336108000⟩, ⟨27, 27, 41550489616519836192425167861096296076021044616008924875879737780016057159208077339933406132902633843421154730914405223382000⟩, ⟨27, 38, 32949590615992732237273896711384864675265353074374156386586583179482149350179947122015581304760223966688633482070217035872000⟩, ⟨27, 40, 38282007101495203787788943374974996012270093154707832229634678926578514648546419153324056536109675272397199785236153345514000⟩, ⟨27, 47, 3045433772251902632771489666723751258064964877619321877121221307171101118071194340332175260040230940857055118390714782527500⟩, ⟨28, 28, 23531123865883740200261417666870493706443600506359685621372226697971155685253299472345974820638254159390882822241707956668000⟩, ⟨28, 35, 246854543653898715607909294571440630609671161886323887837138643400653130275374343004898787597974666571673190213168070478000⟩, ⟨28, 40, 224143925637740033771981639470868092593581414992782090156121888207793042290039903448448099138960997247079256713556607994024⟩, ⟨29, 29, 582949091385539749732071884189513894911785214545597113539978903011165259531963337967355264340600773074328365965036691792000⟩, ⟨29, 44, 24810899944806443989854571413127537293377565433163300545583303348787154366696240884859663804061091519173552944393687425753600⟩, ⟨29, 48, 27253231653223974329595782466681232101949105048750179696401916928490965439731898930456468629799227953118817813807130996792000⟩, ⟨30, 30, 224143925637740033771981639470868092593581414992782090156121888207793042290039903448448099138960997247079256713556607994024⟩, ⟨30, 34, 22180909307901357508685683072637988329573160858660727671699561853896186476618532112086009810626348685908884778945705999408625⟩, ⟨33, 33, 677171980778670796894204348854586382457949894238012356967135613920824901178368288363891538184172197121085367714672531704000⟩, ⟨33, 34, 2120280377654297616761988481481184659669013385066857609584936780343988237878755843431265802665847271256155131074184129673200⟩, ⟨33, 42, 19442926446481541391022957269977101321538158747328070013542487847811835092262053817950489778011346733380033724743862886552000⟩, ⟨33, 48, 4731270198158100976717290542920698524402773931246059950525000278792465272612979492315527158606036881204839191842883546048000⟩, ⟨34, 39, 7996980017656372254861730256351053252574260473748596488750526082846846564884196351371746656333980533789779801197228623640000⟩, ⟨34, 43, 224143925637740033771981639470868092593581414992782090156121888207793042290039903448448099138960997247079256713556607994024⟩, ⟨35, 38, 24261581126840249657975872415050912851457766936488098319481827997891497812452043669696719217993318275206610812783495084224000⟩, ⟨35, 39, 8281837538462385038058916357088094005245558837635571865124885023172329333720187135759107357935388456089936779642735217896000⟩, ⟨35, 40, 15604956848197090958808848317592082395755668132408879694413549179023566235382524923626133484358044112138429264867865113508000⟩, ⟨35, 41, 4150813437735926551332993323534594307288544722088557225113368300144315597963701915712001835906685134205171420621418666556000⟩, ⟨35, 47, 1354343961557341593788408697709172764915899788476024713934271227841649802356736576727783076368344394242170735429345063408000⟩, ⟨36, 47, 1658570274275031962371957163103675103758002013688662400732402978281766697706426346870123355150874186817711201897353336108000⟩, ⟨37, 37, 7126992866064865938695759601617427427458868521233134822134241278467187354214305356071481689633100071449260944787173545120000⟩, ⟨37, 44, 9440186932906977664262725636462047096273947283713284574609885140501002861027598525366604607364448048203122043011563403636000⟩, ⟨38, 48, 19777405203330002979880732894488361111198360146421949131422519547746444907944697363098361688731852698271699121784406587708000⟩, ⟨40, 40, 29846062002362188251928314177212795285430281623539559275116096965085624805597856650925179645667243308532524196212597602400000⟩, ⟨40, 42, 28448154328638448503301661509096871526718623806658115843765725831900038120742014357837834486418795965852433810113632949088000⟩, ⟨40, 47, 3169130054004036467213108013084253237184313065450646518916890450238719106928584753127158214047006387812174580782934046188000⟩, ⟨41, 42, 27744199264606258251906522149488558692365126285751529074699126227674708817659662316094552987884423112016324935228505224016000⟩, ⟨41, 44, 3045433772251902632771489666723751258064964877619321877121221307171101118071194340332175260040230940857055118390714782527500⟩, ⟨43, 43, 9888702601665001489940366447244180555599180073210974565711259773873222453972348681549180844365926349135849560892203293854000⟩, ⟨43, 44, 37879800952764924122304589421067451545535320715563406844566053368449873114284132867161974796211357343620620307069589929060000⟩, ⟨44, 48, 46718523142292419217110927196504122343861231696387836121533601991788245348509488072393163520767046264613709244745990893368000⟩, ⟨46, 48, 16036919804364095594334792840677750385231282603476921591868953732005159431733304240071993781988889986063906886327677443832000⟩, ⟨47, 48, 32295179680223263871091694194773447303363359964654709387846035350694023245906263961697496273881172845205244535057898921952000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 15
  halves := tab [⟨⟨11576, 2⟩, 25904711600468738696275250303810789290012450637851944726072480997251020702620183488567602698541721093032274194389145692740000, leaf73_low0, leaf73_high0⟩, ⟨⟨2544, 12⟩, 40796566359461678104529991522740012620207410982813248155399962721418416162843241685855103758625705319045113391250514894150400, leaf73_low1, leaf73_high1⟩, ⟨⟨9246, 5⟩, 22071064887742454091332984192973882202869067121827558111653139976697345520901084584639309543223730582316338188424611290440000, leaf73_low2, leaf73_high2⟩, ⟨⟨6624, 4⟩, 8521600859499333081192850348546828405055514625301623243262698514812408289828706006680630497218563259393566211460101455994000, leaf73_low3, leaf73_high3⟩, ⟨⟨2424, 10⟩, 31324461657448141365649608000587155797239638741227310736103990588045611500160856071988088388985232534529709789161637763140000, leaf73_low4, leaf73_high4⟩, ⟨⟨11576, 6⟩, 368052423050476245931004334106515751385191157623615911586407041392106801789884898930128241607489322244793524981209536936000, leaf73_low5, leaf73_high5⟩, ⟨⟨9246, 0⟩, 22389236118696815943553721563307811718101847288841308668793319921990550801137543666567767478526968299652136753654924928696000, leaf73_low6, leaf73_high6⟩, ⟨⟨13831, 3⟩, 10723338332727352840899938411091705713345201884135432551226368047280647297423145905935089923800934524072636552223828387112000, leaf73_low7, leaf73_high7⟩, ⟨⟨7136, 4⟩, 1630137641001745700159866468879040673407864836311142473862704641511222125745744752352349811919716343615121867007684421774720, leaf73_low8, leaf73_high8⟩, ⟨⟨13831, 7⟩, 9888702601665001489940366447244180555599180073210974565711259773873222453972348681549180844365926349135849560892203293854000, leaf73_low9, leaf73_high9⟩, ⟨⟨2424, 13⟩, 4067947833715790086605837376966753041625797005313649549112919931175917282940833093438259512503829351126665276108105408240000, leaf73_low10, leaf73_high10⟩, ⟨⟨7105, 1⟩, 11797048717775791251156928393203583820714811315409583692427467800410160120528415970970952586261105118267329300713505683896000, leaf73_low11, leaf73_high11⟩, ⟨⟨12935, 10⟩, 5638840896546919088603311684801713021222173962082568305814387124724353265158236564740832682741157163448534760089474414944000, leaf73_low12, leaf73_high12⟩, ⟨⟨12935, 6⟩, 5524674223465423367619265761605903690686865862498150109481877526248420056444645507532171457650447115244911257024282591402000, leaf73_low13, leaf73_high13⟩, ⟨⟨4803, 8⟩, 23500997840259101624345312819380758298988806757980534819074786474999721457693022571257805208481818200652052845953511322936000, leaf73_low14, leaf73_high14⟩] }

def tree73 : ProofTree 35 := .leaf leaf73_data

theorem checked73 : CheckTree geSystem72 graph tree73 := by decide +kernel

def leaf74_low0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_high0 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf74_low1 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf74_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf74_low2 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf74_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_low3 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf74_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf74_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_high4 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf74_low5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf74_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf74_high6 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_low7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf74_high7 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_low8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf74_high8 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [33], coeff := tab [1] }

def leaf74_low9 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf74_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf74_high10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf74_low11 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_high11 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf74_low12 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf74_high12 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf74_low13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf74_high13 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf74_low14 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf74_high14 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf74_low15 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf74_high15 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf74_low16 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf74_high16 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf74_low17 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf74_high17 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf74_low18 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf74_high18 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf74_data : Leaf 35 := {
  den := 472401735001897483966685017118202934248680258985322144005015360932483263538115445524936824152245654192740849173179001417148349949361902428725401257841900147297860177827016296294831563211388917974556058527345012828900656743126945136736
  productCount := 72
  products := tab [⟨1, 37, 21441007797362212710663488471521532621601103710852533970882619357243998450826594390032249502848236491759660457434037586357281470191482141654746407303519575498240808696850227322803786322516094290302741889154639138010389049563993452800⟩, ⟨2, 44, 4827034137109558623038093476222197846835583355314710514849836624621109104850685338120649948206418976449166985416647375484425658456283084329495132814420744218741175618191300072662690552001599534236142711077667397069329471077050617600⟩, ⟨4, 36, 50040146054234003506427332783608755467214270297237298508782156447353317057915876131261687924449837496700670597924905292914478852584555794546379432674719214221787643245759870590101780614507690481362029797316498106875367408092631048000⟩, ⟨6, 47, 39639638587409520667303799138635029114856125565344354177502116359391952551475324468085078544872533307826613899911835402391886161277120754431724904945232601768317411800710467973172805737051481268061313195818049758974351774664517800320⟩, ⟨9, 36, 28926892433687100685711010647429787394486510378228574771247488588740573450233598116921135330158219544487430791223931223821683182987596612717248893578151741374478560208290460619264160563425966308627157828068813545826390839111203570000⟩, ⟨9, 38, 33104501588157547176885775424500784289059343882072185799016942474976942862568229728812709842537859882133129159282715174419795466204115130645225674725725743751064675784783703943112314973579176933148443069158439840416903039404935038400⟩, ⟨10, 27, 100823933456160305015458602478297492031652815597957334473500667547713219224475129218132379264155547349017679244829765631736511542689230902529423018565555888101332419881976493616870039937404423807248005980696880331605940605526175424000⟩, ⟨10, 33, 52322512671477722161115493718967893021036522715028432600812175926263837361066290399465905281882080321771441746381920919883511616709620360446356669954372936149637429636917173418744732360899620638361367288882609077140390987355916505600⟩, ⟨10, 38, 8623941541665371173296492985667770272442907536964044134711872701975962662293154128722942723754884652078740462038411008301597629147971296556392062836130677429783174477496544611781371187752156162720827448186412899907790658438025030400⟩, ⟨10, 47, 998565827028611665403040229631305603213480839428611011260907628609005545640683725674142589823994972455003905172100708919114195343133732868056870135085367723367928692353347089204390048584851961186955481377614213521751829562464828800⟩, ⟨10, 48, 8623941541665371173296492985667770272442907536964044134711872701975962662293154128722942723754884652078740462038411008301597629147971296556392062836130677429783174477496544611781371187752156162720827448186412899907790658438025030400⟩, ⟨11, 16, 369997744042633535091880034644119889265857476299119062211830465220284803274550005116702121371431262587418521906323291672309798702612096990866030490696323773691267917747485086701452468822478346653049380668303006410281654191616790400⟩, ⟨11, 35, 12700276105771300548048785864092118562535706906232381200501308576044847226932218630163077558663936424836436737511837566128301181309621074735698492457311240549982525601605467556108364724950180180648023225139446927350821006973045856000⟩, ⟨11, 37, 52987283578494775963207970410584446547613513607889291790619437986950225747065206487463530870118998173170528129728307678134867725330462167501896904829481706271455288620836839459005602714320429919517817440517208750736453377587335449600⟩, ⟨11, 40, 59137119334057270309293377294153235664581068906612548273898089418191238122106788931947109612001364883934374432587384583092024189849476087817900203268170098886238127067624122059526473746947624869347468707707331336966381628366530239200⟩, ⟨11, 48, 2808515627443478547620230666037564512925367470948725554710076663564887780933954239034388984886080596209979199423295595140993198426254035632966179367947674139774384861208284552772602671943166439856564039070369806651630491163606796800⟩, ⟨14, 19, 12700276105771300548048785864092118562535706906232381200501308576044847226932218630163077558663936424836436737511837566128301181309621074735698492457311240549982525601605467556108364724950180180648023225139446927350821006973045856000⟩, ⟨14, 23, 13070273934582568933189486251058498783293556599352347378132140320136158346412611598625462851732094897877260529864224432931981601928559788080794421997603687785351250660204579945403287692046561578051019068433102502918885851803092344320⟩, ⟨14, 36, 17247883083330742346592985971335540544885815073928088269423745403951925324586308257445885447509769304157480924076822016603195258295942593112784125672261354859566348954993089223562742375504312325441654896372825799815581316876050060800⟩, ⟨15, 15, 37233974583708543067027276284131719573868590042567673375122384590305665117752754493795476469445117586218291750192878593488247455849517840456674232783699942021667047771818114361888984356453024754481718790774111381988220415980264537600⟩, ⟨15, 19, 28460495227239940234215740785502907358984484485775388845932058766712203209469783458099167774442766002990903717323337049449032510270007955926067795260001874229664806937612906785001149723087517567702889013005661520114070218472362957600⟩, ⟨15, 41, 30981825744537774521568133930709352016035356695607511371247458766491345631143927173512619777239288327677685034249872247698279284631381064570328525757943941192806542526600081336780568414379706094056765550273322857819358521108524582400⟩, ⟨16, 16, 84200983218389066409392549334833539180502826458914564554307774767354502213447017514225616967435495198360802019942488255833153942577911518654554200687717932870791949277860708962566636249788737386253213265304047300407933856748694571220⟩, ⟨16, 22, 104746321110391919358467737739249699811817769794428331533200766342300766400686071433588099649448018497072514900576899482836810801532675458647253866215613827189973083011141758951939910808398300831379160009748288828476595471893607451200⟩, ⟨16, 28, 39311990377357745382042639758750184814587111415379303884459518112970343647010850472840427735043055984400954364872350594368425288610820196414403823225282416464021115346977561346240967480738054081171275554251915004706866569037496793600⟩, ⟨17, 17, 56928334555545519659948669169632938596262465447952075384064927550553921956637288173530545564682789692271467606108742924068392280422403194450524282093408517037457291918409287064142330886593853516036129892373519126052074350574045056800⟩, ⟨17, 21, 98211184187862247466560200262230566108666637217455446121868757250129601715104901920393276744089695493798276013904083461709543250358686084647855626561927685100499126990708443438434881931720814748116274559731372020587532969528777740800⟩, ⟨17, 30, 20415351363868894539201087518051285863741183056772281590062185439059168773428077491446612899303416478261834011894056574612363020582612307053649639399832703967243107123867690078858944517446177866496674578608211203487264054094749589760⟩, ⟨19, 20, 10712745919644968499232966533734753628227997194330039083478450162761610000942768886670346529557226022043103186322248063566191951749279850462127534668286270466289536639430994483322021068012708075394689569070636495369008724676519854400⟩, ⟨19, 23, 2357527757753548475845918842330430650428825478379385904847415833740763869656706822515543255735898049619051259220865723593963827115820471718642197762546495455492889766213118612763999351383664497723919864032256976947363782630691404800⟩, ⟨19, 28, 3181904766239185092262058319587550612465097621382919615323254276480802167912978248704174903615126391495772432019500991819402004537159549821860789777054717633453704217957052011139635868103518479736890131697679188987155352956017299200⟩, ⟨19, 38, 61915239745112146084370898445764821116629507245393033509265296043094098980272805725259844368246241881862678845671256493562995221948712880361251349249544961115179508085081402896946585925119078085672202697837203586097022949414683910400⟩, ⟨19, 48, 89151367652149104195897296828296936832398209748226434246098991361087648191184138155243705684813880318317208942383978549489204711672411111438918926534851400987382553254726730628910310084838130877802020015221257108774890514943119699600⟩, ⟨20, 20, 24556897647300866417561553282844689369428948257820029844126127950543886733604778988056314196433791123498600867443042537617918399003769229847485626016635102407127207815188916502515504150692181633759398827937861350491495466282399846400⟩, ⟨20, 41, 18713609325262489461722294472068208560957535425129880301885103471654785692983134994836194497047785083874221019650499790287912860317927746197926415617167938996116709113967261342121702864951287905134703583577715355371148371101495340800⟩, ⟨21, 21, 60900533154597297104609046856314498304361391816841491841921480644853003947426407178304717106287609407348768868169456000378949455500065436273677285037508680258183137256837417841625158959441717242948735723130587482743197267751697398080⟩, ⟨21, 27, 3181904766239185092262058319587550612465097621382919615323254276480802167912978248704174903615126391495772432019500991819402004537159549821860789777054717633453704217957052011139635868103518479736890131697679188987155352956017299200⟩, ⟨21, 34, 6535136967291284466594743125529249391646778299676173689066070160068079173206305799312731425866047448938630264932112216465990800964279894040397210998801843892675625330102289972701643846023280789025509534216551251459442925901546172160⟩, ⟨21, 35, 15700297599337265850034782838795101341329685392891240903213567100277812073052645571782177165983467027885400973159173843521136319527019121404898183190856285813521550782125429479144230538835482770541471067715863702412321813053036715360⟩, ⟨21, 44, 74667869870238687974794700619816403150421927985455909742989702663065513341917664980670073925757982593157317454576872345731260308616126658612172034634891365795049477594368226058373363237551790737638102760873210892815448875443789391840⟩, ⟨22, 22, 30839631801240179266063849443011078573485220560921907152270826941659955660423441986944158571470084994239028765818648518588359939118692216365255425370622796936740998096024670483630985067598907237938045017850951012297846848844188761600⟩, ⟨22, 25, 91913972649372366465441012461810088128243099373658057864519135215234128122000607753913137243445945013887604851082047697221961927959638169651143668274811095469378765329729992103151028342422369918619597989150213560571725606195236952400⟩, ⟨22, 29, 59877114968305576924160243949165198968809165926855597647086282420330063073182348009170925599822102404239482408788666957399010726466755405076511885547428457659314364502553909160504307080633309916939733034282847676783741902113241296640⟩, ⟨22, 43, 9717041679639483391030998434533671957525052799521987804516419844266878553806002585484982161796872331744041261411903789634755544159344839635210056243441702838596370548118457873949836614561886294071523010808689646528631227639593577600⟩, ⟨25, 25, 36719017083060542914969156529023849696610218963869605973241229676013196806945303349277935958520283197907168569377678545809091440252241019040890105541493976951032377645925101527236256288496581877631340462073756327481411565727617580800⟩, ⟨25, 34, 44449313121827510973908918482738394973581350438234998678743514152142908227925555087257294031680630600808016715583833092540960507491080839251360982300360774977118805933972959016707161154443294298914652151374053034508180753953551635200⟩, ⟨25, 35, 13070273934582568933189486251058498783293556599352347378132140320136158346412611598625462851732094897877260529864224432931981601928559788080794421997603687785351250660204579945403287692046561578051019068433102502918885851803092344320⟩, ⟨26, 26, 6535136967291284466594743125529249391646778299676173689066070160068079173206305799312731425866047448938630264932112216465990800964279894040397210998801843892675625330102289972701643846023280789025509534216551251459442925901546172160⟩, ⟨26, 29, 4177609160915147159367466058114825973898920970057884782416176290801634341802455257860545719131228868072027519038462317652352131651906169436484496363116704567033877706946053598831626397823967309008992063871911523047501653578576403200⟩, ⟨27, 27, 62131470930414959493066475620460972179127362775163379571012988267045774801029113581572438067945149712136091016275930471665765881248116734682414012184505137616100970206585408260569733582757536661578716594346655581367497196607090327065⟩, ⟨27, 41, 6535136967291284466594743125529249391646778299676173689066070160068079173206305799312731425866047448938630264932112216465990800964279894040397210998801843892675625330102289972701643846023280789025509534216551251459442925901546172160⟩, ⟨28, 28, 38028454387639776856265938024062432980059473284634736270542747103938883608827104204866210822811294429058354050104280446093601260583260670055137576288666425665627842379481621044512641082235341851033632180300772015576809095421956027200⟩, ⟨28, 35, 31952476427213471695348154181638130660630072772218257769572100291326677090877177886515508132755399453474707391854620944210166371446429483683761417339179350146230910371380022488876863589748807491838739815469976778248423941889033216000⟩, ⟨28, 40, 6535136967291284466594743125529249391646778299676173689066070160068079173206305799312731425866047448938630264932112216465990800964279894040397210998801843892675625330102289972701643846023280789025509534216551251459442925901546172160⟩, ⟨30, 30, 6400775216865683714939442771004732923446936080108711365503625553719967821596373229013565775031136942976493774141394863679840809723382365963239355074486930172644126097890113025454622014498828155871775390536645169421172606614865808000⟩, ⟨34, 47, 4177609160915147159367466058114825973898920970057884782416176290801634341802455257860545719131228868072027519038462317652352131651906169436484496363116704567033877706946053598831626397823967309008992063871911523047501653578576403200⟩, ⟨35, 36, 45708378230032752248761876651156067740708855719996614322666938581992975635827856810251005752817485456186787613047618194760286316487893532693036489077448546104459779837531276111673802185431834110154205750679942301060093922818349443200⟩, ⟨35, 38, 82510886513424342131370841127720542189915780832360503423733481508807384475416640352508817951776148505495334408347135563843885211911184152387874818773886773517720091903306372645716413505912421014094837050525351161119567803525455968000⟩, ⟨35, 40, 59137119334057270309293377294153235664581068906612548273898089418191238122106788931947109612001364883934374432587384583092024189849476087817900203268170098886238127067624122059526473746947624869347468707707331336966381628366530239200⟩, ⟨36, 36, 9448498715623168513518381621114351397522974350100033886530108857923911635061029605690715820526666296194278236956699822008853251812566371826173108925193361784816713027509328424417295327600488788919485952487284247182281819599045321600⟩, ⟨36, 40, 3807611467511558270949628902383397667906832962022276732947650395356065253899976716566565544870960858877807051878756126917546467280782253896677641736033252249165275984787701657720564209567577667237947341263987486570010805181159171200⟩, ⟨36, 44, 86362925172538937346913502513395760651882929892384698520765244534092548369767360203406454681977938698447496846498972798469666572603487831657684884574396456873169579739922741428035066062188360286568442211950024610885312190812274415040⟩, ⟨37, 40, 19620714464706058705721164759229821958222523599790222080104430601927528330939072135879109326461638707141728477376077714986300057906601515018953196334699212636569780389721402705191231731087693449002881516072717719335249806240723468800⟩, ⟨38, 41, 76615021643780523669849643070633058529665869354011996208953974234202903820831875371984651068049908105484064086635286944366948213577360742429049968292566124792413298837868486958334549289900449142487543842397961430038448504027222873600⟩, ⟨39, 46, 52279293978444720182581581245754153926788069862522208739244838821072827469437782746254281015917560782965924468724261646272245866285304672783276516524737519798992634215555765955539879088111982159594501763564567501724614862000805982400⟩, ⟨40, 40, 59507117039540963852059879680317577300624531962243128664852806619584266382957189664345456263986816159766480783176953453061782274903890867657818143876956476982789705304850367011221104830677538536518616069259320995637187460743597944000⟩, ⟨40, 42, 9713650323606155534981134532185394947370852599268356171501288781886549223266813539887819558381023239024884930217956592772241088504734473048497682859523611628581756949469937603426936561586721816489982000634245402286840527119641418240⟩, ⟨40, 47, 2357527757753548475845918842330430650428825478379385904847415833740763869656706822515543255735898049619051259220865723593963827115820471718642197762546495455492889766213118612763999351383664497723919864032256976947363782630691404800⟩, ⟨41, 44, 32776853411569543192913644608665674434877168549473008594995217649060040396539419340490670280794890600225377016880968859440912600397552346607366303312205729997496793924107287485819347814981531214715172116446211316145105471152967494400⟩, ⟨41, 47, 2357527757753548475845918842330430650428825478379385904847415833740763869656706822515543255735898049619051259220865723593963827115820471718642197762546495455492889766213118612763999351383664497723919864032256976947363782630691404800⟩, ⟨41, 48, 36549258116537508507851468407509257162247261472451202347728830091817357877165129618655283603730992439650829892830241952747636243192100363094727218471078264393878225341904483237329274617564040040776679908834236194973922335533782480000⟩, ⟨45, 47, 2357527757753548475845918842330430650428825478379385904847415833740763869656706822515543255735898049619051259220865723593963827115820471718642197762546495455492889766213118612763999351383664497723919864032256976947363782630691404800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 19
  halves := tab [⟨⟨9743, 12⟩, 50411966728080152507729301239148746015826407798978667236750333773856609612237564609066189632077773674508839622414882815868255771344615451264711509282777944050666209940988246808435019968702211903624002990348440165802970302763087712000, leaf74_low0, leaf74_high0⟩, ⟨⟨13831, 3⟩, 40742616040998655478196862502680451702424789758717329316501781054461242048448881096869683510688937147790442031286627727944457733682916119457220269354345266154977349904016260607675860112645109270662074774366917926778923896948175417600, leaf74_low1, leaf74_high1⟩, ⟨⟨13831, 7⟩, 10720503898681106355331744235760766310800551855426266985441309678621999225413297195016124751424118245879830228717018793178640735095741070827373203651759787749120404348425113661401893161258047145151370944577319569005194524781996726400, leaf74_low2, leaf74_high2⟩, ⟨⟨11576, 6⟩, 20203085330425951382688277140343543475365509135032553855217854681991176157558741721843204398571831600051874566773967053067215220425440085054487274384887394403441184312584307624126937061599508839666215773765398661910732970835382860800, leaf74_low3, leaf74_high3⟩, ⟨⟨3448, 13⟩, 35107494218023685108056689231827465813022941130777767385840520476274292838176840561767030451255433455127111828818738147812730311160841914803256055580943515774731954626700591692705521428831102395798680945826056016301075838270860576000, leaf74_low4, leaf74_high4⟩, ⟨⟨3448, 7⟩, 19471091629125789907705996646614872863281030647763423237624439623074535342408524018595305727082559672578720854243975931260895372394815962492176004801466935493751948104901473373972047089959757237958290166568265605900990495832863014400, leaf74_low5, leaf74_high5⟩, ⟨⟨2544, 12⟩, 22754260372435927096523680327358493073228822572733393117486934516788345710796322234499433655875015938956984826870594271752704735382522476312307620666148103774581540579442167334524502828849793182169475847160618370963242805722514220800, leaf74_low6, leaf74_high6⟩, ⟨⟨4743, 13⟩, 1702708415252284671784056451332498438484252787249634929695020129506690617080102858860992387027243435204872166563071595631074014077365159185803470702040964626916328088978167079256594882105097005236367132662145375492288512148709657600, leaf74_low7, leaf74_high7⟩, ⟨⟨9246, 0⟩, 4241981566919429699964998440540484736319112593610602504908872249147337963851214725262119959989001363945897182952165831010639281988095125472778556978566722444843181135736761359543855017363992632914161956907171050713684152091052478400, leaf74_low8, leaf74_high8⟩, ⟨⟨6624, 4⟩, 13003135420405379088636352914736310948263803435231280441206548937698504347182275270905358257474292308277997996290363879656003826161597272420920810318985649857703200369235347730932945111305016736071543071681035135476725538287343201600, leaf74_low9, leaf74_high9⟩, ⟨⟨9246, 5⟩, 79506678667847438225241809514499032705449847737646505839344933628247361689484162205597800786264645235682613720171800351564355159154788702374216905132570701952122576507694876093089184672733804161236100519537798727645164827243079024000, leaf74_low10, leaf74_high10⟩, ⟨⟨2424, 13⟩, 35740555689897261195712798746984619643319120803002225906246653473522654363239154821593663032711958918187147812946763341760709046514000328483609032320799853455658721654742336553473188786266776141960811673959340521206366552377429718400, leaf74_low11, leaf74_high11⟩, ⟨⟨2424, 7⟩, 10052468862856370005055167661056243199198224981384870072817360766960870725492845462553305979112433858801414078863399496502904091261109764643693150375774416990074950570726033969685055452864607829622679352003138900902533667289479350240, leaf74_low12, leaf74_high12⟩, ⟨⟨11324, 1⟩, 3200387767421775254532103693653729713764500186627778687619299516022426174873345033910354216180801306951822164218030632070795636760964262420068380959173954960995092791032305974406627573122400149430715737811971324730461721283987524736, leaf74_low13, leaf74_high13⟩, ⟨⟨9276, 1⟩, 184998872021316767545940017322059944632928738149559531105915232610142401637275002558351060685715631293709260953161645836154899351306048495433015245348161886845633958873742543350726234411239173326524690334151503205140827095808395200, leaf74_low14, leaf74_high14⟩, ⟨⟨7136, 0⟩, 43236413059555789750351263756907234772568422299590971777009186153257207126602014593494436467625597441926704713536282558337208801389388346789375119642152938882808605354319526410123167870810736983581791299900624726805737253695655816320, leaf74_low15, leaf74_high15⟩, ⟨⟨7136, 4⟩, 3267568483645642233297371562764624695823389149838086844533035080034039586603152899656365712933023724469315132466056108232995400482139947020198605499400921946337812665051144986350821923011640394512754767108275625729721462950773086080, leaf74_low16, leaf74_high16⟩, ⟨⟨4803, 2⟩, 29389326132883539358973675218311491647644550771544190290930835305812486235149244719738410653322479845126456007574014343492768021380059454336406393019037011437437333494185889778678460297846452145188295793226722979577800936329997073600, leaf74_low17, leaf74_high17⟩, ⟨⟨4803, 8⟩, 49464493845419989879356927816360264549262052602017036044734526654595341371880486493148693511942791387979094977518086892167841891354194936871365879925719901454846149419382002713099153737701624646444201089599620640751900457178749282560, leaf74_low18, leaf74_high18⟩] }

def tree74 : ProofTree 35 := .leaf leaf74_data

theorem checked74 : CheckTree leSystem72 graph tree74 := by decide +kernel

def tree72 : ProofTree 34 := .split normal72 beta72 tree73 tree74

theorem checked72 : CheckTree geSystem71 graph tree72 := ⟨checked73, checked74⟩

def leaf75_low0 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_high0 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_low1 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_high1 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf75_low2 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high2 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf75_low3 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf75_high3 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf75_low4 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_high4 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_low5 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf75_high5 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf75_low6 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_high6 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf75_low7 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf75_high7 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf75_low8 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf75_high8 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf75_low9 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf75_high9 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf75_low10 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf75_high10 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_low11 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf75_high11 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf75_low12 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf75_high12 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf75_low13 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf75_high13 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf75_low14 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf75_high14 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf75_low15 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf75_high15 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf75_data : Leaf 34 := {
  den := 38273590778769847355585895542689572432645735690748086531572075386933358314556592077462077938510826354420830500436412735116992112
  productCount := 82
  products := tab [⟨0, 15, 3234942899660230855898980882562715999509214296835599405647955130237416910001572779480522117034414960646902052965529227422143200⟩, ⟨0, 27, 6529627337232790549031779076431020530900709881004848055608543653766382739316332748766458803096060049270839516832360325913272000⟩, ⟨0, 35, 3609721221658532754599708360443292007139135636339989404133279611261697300975302440094770397324500666947805616176097115624902400⟩, ⟨0, 38, 210680707027722783275746605063109568576415282822541745308696270889342991419578499134511288974983673572803657522636213197427520⟩, ⟨0, 40, 5051081894340392262073625522295368409429566406536811503738879075086220971154656397617206027964858006089009231262659143166442560⟩, ⟨0, 47, 1118645646918249712173936392923817681446102023615861876621678877443066822916759880581991047236691321753995759845312669934844800⟩, ⟨3, 46, 1567521984028790674201800679309142865176059100863962473627842561565760140937478252946193208073257366514375335833948616963795200⟩, ⟨5, 47, 1118645646918249712173936392923817681446102023615861876621678877443066822916759880581991047236691321753995759845312669934844800⟩, ⟨7, 40, 1494311731836010253334902977557194022291576911539396636016130771064420587755574619176141153330121395891065404636834098224407200⟩, ⟨10, 33, 1063157271575082563752610182957358471056910454984122696233698774395295651145095203965820856401537982381277716202192001783314800⟩, ⟨10, 38, 1814929568211856426824539559190804419210123287169548368465895815704103036264430306351694181639445593353813005064829860784905600⟩, ⟨10, 40, 3118594663286908853674323203341584848433604001286759908952183071559533910025612598299741178777844748318414634193096538564390080⟩, ⟨10, 41, 5180215967540335176405335522329142617364543559184383070239364498060299615646571262276415716426285739656426993038868411373735200⟩, ⟨10, 43, 153401450006825540260897661669198015863922951420554777813279181876675925616125961293665534390602674812529049231578805868534400⟩, ⟨10, 44, 8119849975284049735107473858714490650214261518189756864334819887657582439641633401246681226646555795406339385535999881797180800⟩, ⟨11, 16, 2005957116179401063684170156523317869918698971668156030629620329047727643669990950878907276229316947889203238117343399591160000⟩, ⟨11, 23, 2806121836993847728366264377132643272164633845126362308809137630495275540762775322005940625790597847727507049014439466245383775⟩, ⟨11, 35, 11235833685117896692527585365195461375084024165006465599338446564788888624166126793654868139235556907632699081150243622063879200⟩, ⟨11, 40, 8751854826401445524808138967802150039641350397484178519105415293818604463036866865031549369327321421703209558758525844001816800⟩, ⟨14, 14, 104430182201099515129860754669754174510365010585070715046147765015636134901018901344528105949400729510848561482343552699043200⟩, ⟨14, 19, 8751854826401445524808138967802150039641350397484178519105415293818604463036866865031549369327321421703209558758525844001816800⟩, ⟨14, 20, 2180145291078017409214213286570785725458474603891492111264040524709340449183612949904594667557584217035025190186773472011354400⟩, ⟨14, 37, 1814929568211856426824539559190804419210123287169548368465895815704103036264430306351694181639445593353813005064829860784905600⟩, ⟨15, 15, 5054283964463799768807771797204538860387489622686615559917463125048603115726077602724608022973440650110993658880582137510194150⟩, ⟨15, 21, 365090573386673821574823210681700206277094846226662165956246319983122194987822836338024332245997144983077880285649399658499200⟩, ⟨15, 47, 607518440900047179287205818832776269175377402848070112133542156797311800654340116551897632229450275646444409258395429590465600⟩, ⟨16, 16, 3550271793766565303391069298744482134117646677729785293305292739835874165362354120030659692417805570123904771752116277448354400⟩, ⟨16, 22, 4460671372536605404176419127343391800866116383789498967219375001635513839912370668725659880959546412408353698482866010359922240⟩, ⟨16, 25, 1814929568211856426824539559190804419210123287169548368465895815704103036264430306351694181639445593353813005064829860784905600⟩, ⟨16, 28, 6529627337232790549031779076431020530900709881004848055608543653766382739316332748766458803096060049270839516832360325913272000⟩, ⟨16, 40, 511679970276777704479865863455413167888352625393428035620496736339981864187478975170715920193253574408101574642766204066836000⟩, ⟨17, 17, 7211563640031402148233494756818124197358664180965985952136794633898194922083151046690262735422642903647319582323079220517558496⟩, ⟨17, 21, 7005776240436960246693500627580281254363456177352022391366569958442988683846292095497316625998573987945991887112710300768664000⟩, ⟨17, 25, 1677968470377374568260904589385726522169153035423792814932518316164600234375139820872986570855036982630993639767969004902267200⟩, ⟨17, 29, 4053614424626176868692218136004903727083983705210398851649669218630339083676372846648006615048228563365068730741362607784658400⟩, ⟨17, 30, 904477081787756807968638513859245266421550685583507368437624330455699285302543680985847594252054701428848206321267822412670800⟩, ⟨17, 36, 1870976027341484299228823021229952845983255806008190419726891785758352389262781782962167203189104037006796916079521737463516800⟩, ⟨19, 28, 157073851340778272072889055758405902700610573376587210934664114411343269936621452843103491780254585632254436867081718457726400⟩, ⟨19, 38, 552910041718020466542288441859043570822534490232513248121538367422272537674174712816895597871746880082719069100337413447502400⟩, ⟨20, 20, 1858508614346730065922620532271436963061549080639923135146010604102246722487328793579098067639714348563326144256335638929254400⟩, ⟨20, 28, 522150911005497575649303773348770872551825052925353575230738825078180674505094506722640529747003647554242807411717763495216000⟩, ⟨20, 47, 210680707027722783275746605063109568576415282822541745308696270889342991419578499134511288974983673572803657522636213197427520⟩, ⟨21, 21, 2728419453388726737868084746757894214831199900315689137265096260626342898780283929385552138408699455774526574649585810517180160⟩, ⟨21, 44, 1484172548332782709445476965162563882039494266182300544213436126887909792667888486852403263695684045909468774204705168176942400⟩, ⟨21, 47, 210680707027722783275746605063109568576415282822541745308696270889342991419578499134511288974983673572803657522636213197427520⟩, ⟨22, 25, 5794612915302358400911173058256137010188046296631019886342449808536191564256473096424397644814489461223147247086756406666311200⟩, ⟨22, 33, 1334627126071757189142759239797988811810474766886705206970537494066535373091030649747869601511941944136677088055845077604251200⟩, ⟨25, 25, 1892978635014675600375590310304292053566554627730617227297095808505997820895130873212713487750497304023542394227086840887756800⟩, ⟨25, 33, 2627067908933458453391065162147886967534708911250707916847293539570860733243738208142762068835989712677050735420327691980545920⟩, ⟨25, 35, 1101400338897927260290473858603306617497806514515925670918364197934694775287005103389051822459147262323050295921695311199980800⟩, ⟨25, 44, 1526584800210374963337081288349027548184281678951560794591977727336834781131418754412460716884259667009014156598019284611939200⟩, ⟨25, 46, 153401450006825540260897661669198015863922951420554777813279181876675925616125961293665534390602674812529049231578805868534400⟩, ⟨27, 27, 285624341617186360411149004376603768343647584921107590032933999091273458516592741363951871869069905714373117785663522867159200⟩, ⟨27, 38, 4241540092594201623315498252737310197436956965125704629041875162515781867671435885443822451875757791508096234131300554702664000⟩, ⟨27, 47, 615027939551469270502128016840597978312279472104535750107998796559948534902230600069226403950457077570380681313505385456849600⟩, ⟨28, 28, 2463787328577993777042674874600404536700143207554770465855674851206856070578200650255975525156949286583915506581772363733142400⟩, ⟨28, 35, 1941417626354498594678679464530828512364793004753615358339797761939235536873652111589759824733243272174507133934437568473879200⟩, ⟨29, 29, 3240098351466918289531764367108140102268679481856373931378891502918996270156480621610120705223734803447703516044775624482483200⟩, ⟨33, 33, 2379500574104821249115431010117417694968259016213147109378689353862600593289970719940361958900807876267475099276560391767924800⟩, ⟨33, 40, 144066480966259619680403889284058613392906310085677855951366960645786612702221181967764934117146928603736503575704813290587200⟩, ⟨33, 43, 1773753635377583679999205454573553782813794991837568247063431528857238882445987878913109976694635974724685788102524246023656000⟩, ⟨34, 47, 3887957726657162093301102146646171084128965410575182208390254620875672222921113331653371258502722014724144893552079457708903200⟩, ⟨35, 36, 5070178135201363050400170048610859784426493801475169950374602232657371182843814284502589932305880652648678220078951194288118400⟩, ⟨35, 38, 4815073578359406191963434506039133204399684770315187953264880900809661594218431181832298330283094604075206172735088937108948320⟩, ⟨35, 39, 288313836359344424068504456395215856557806225080440053215918311700419159632568190905985316990247588442380397614153763195475200⟩, ⟨35, 40, 10882926192097650269212022447908551250052207980093064277101504387100726090315926624621373878308395193449245376076112376082238400⟩, ⟨35, 47, 2138193395346534765089048412651670668047417674828403187956042227834114158727565773339081051980746780208156300741838662804432000⟩, ⟨36, 36, 1217557705206318620729130334009257004197955541807543004815356272751458919983594507446334258783504079407604355484668018639812800⟩, ⟨36, 44, 13965258292866384212826084548373629884798028815627403492483033743160918269300241101935892889766574632920001294214282319954961600⟩, ⟨36, 46, 522150911005497575649303773348770872551825052925353575230738825078180674505094506722640529747003647554242807411717763495216000⟩, ⟨37, 37, 2285788133886427512068111893358320712772357478215863796902452364949885649961954688526514841263306662119747089834712803834126820⟩, ⟨37, 38, 2180145291078017409214213286570785725458474603891492111264040524709340449183612949904594667557584217035025190186773472011354400⟩, ⟨37, 40, 1606161855521823811769552333720635724953940462186862947431872457530661597840491833217555357265783072666085884456945132683902400⟩, ⟨37, 44, 288313836359344424068504456395215856557806225080440053215918311700419159632568190905985316990247588442380397614153763195475200⟩, ⟨38, 41, 4213252891056808678575158873201383570484793284566708462852065513344319802686118030531215986480169041288767245690168303363506800⟩, ⟨38, 45, 1615571652885954609441152358423644229384973475312556298196334217975564848775260249644543854149874803377378800902225433865700480⟩, ⟨39, 46, 578443251033294291613510830022139621532223320595895472006244169444291840421512755810119156127788927441702737278774489635254400⟩, ⟨40, 40, 6901157667509136973415906928543931049430556569969476237521128624675784413236141303255856833677962613094635869731119895513662080⟩, ⟨40, 47, 1733650185007451706746416604961824963256564783737175685844498349885011723818482771623707877337699567088634045932494274684987200⟩, ⟨41, 42, 3145220871724790679532801950008321965602727621361780271035019213045634519716332876620336621072639580748027565968491172831748800⟩, ⟨43, 47, 1563052412514359795715758017328036957447908086135597606383318727918911487113981028347100861729413457540686443687990890039045600⟩, ⟨44, 47, 5914630823275487319958530110786289903931389854827683712081764290252887788229376229901677507953908954613871997863930419775484800⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 16
  halves := tab [⟨⟨13831, 3⟩, 5189649054468199633233080215113885418040512051447920957886529610607544873386227436307735705824456591962847157054767737518553600, leaf75_low0, leaf75_high0⟩, ⟨⟨13831, 7⟩, 1045940149768198635594673175945903273145057654093691559452586243635857664891733338314552502451715504933807631729282009851601200, leaf75_low1, leaf75_high1⟩, ⟨⟨11576, 6⟩, 3066799821851199703132529373915457128048780158608046239135669541524891301380082319132175547312128795330608796737092312836485000, leaf75_low2, leaf75_high2⟩, ⟨⟨6624, 4⟩, 3662551366191671989961145127891378464885050371237169097073029270644080712078796874906177112962236111552727060600852829109984000, leaf75_low3, leaf75_high3⟩, ⟨⟨2544, 3⟩, 344032914846768290292979474934515999622910349478008243275623873062747356775042043530512816453531392051469642995765501700668160, leaf75_low4, leaf75_high4⟩, ⟨⟨6624, 9⟩, 5396991084846482579801734418772959571052706422481092888048858643228762882428685406736011867984305621488977360744382429734336000, leaf75_low5, leaf75_high5⟩, ⟨⟨2544, 12⟩, 214218256212889770308361753282452826257735688690830692524700499318455093887444556022963903901802429285779838339247642150369400, leaf75_low6, leaf75_high6⟩, ⟨⟨2424, 7⟩, 2715534235830331367657269382975421636916445981405229055440290845443405759551327508924747247676217497166637058251381980458587200, leaf75_low7, leaf75_high7⟩, ⟨⟨9743, 12⟩, 1703693019045784481044555448465829102687471412334805314461455178844635267052388587721625968643458381704159321615935009068914400, leaf75_low8, leaf75_high8⟩, ⟨⟨7104, 5⟩, 630389723380990131919194743777069022838450434484703339884451979170857656678974097410322013678088403670781139959887963410341952, leaf75_low9, leaf75_high9⟩, ⟨⟨4803, 2⟩, 3397070571896713517316032537260198664915571867996605064888741645996802672297937338115640606253434973289289744078009946526568000, leaf75_low10, leaf75_high10⟩, ⟨⟨9246, 5⟩, 4332867370947506297557807538090366599024389778803217026159979910743091710327180453898439716655324607440678994333461743116905600, leaf75_low11, leaf75_high11⟩, ⟨⟨2424, 13⟩, 3139375398787154795583623786324346479979568045084006286260764967324328519611694738412162110002447235932149905434744968616699200, leaf75_low12, leaf75_high12⟩, ⟨⟨9276, 1⟩, 747083488133841801555888236672738385067018157556410543299355895521018565669526359543549790984864528159816773547486271523410400, leaf75_low13, leaf75_high13⟩, ⟨⟨4803, 8⟩, 2596157941687971399256116952422079884101972498501824795736144180846066256033654886559907867225132832618618554672567519257097600, leaf75_low14, leaf75_high14⟩, ⟨⟨10552, 6⟩, 91236380874142961370903376844969976062094818544525428043893101020812022505896131925553160501681447832481520341546870236470400, leaf75_low15, leaf75_high15⟩] }

def tree75 : ProofTree 34 := .leaf leaf75_data

theorem checked75 : CheckTree leSystem71 graph tree75 := by decide +kernel

def tree71 : ProofTree 33 := .split normal71 beta71 tree72 tree75

theorem checked71 : CheckTree leSystem69 graph tree71 := ⟨checked72, checked75⟩

def tree69 : ProofTree 32 := .split normal69 beta69 tree70 tree71

theorem checked69 : CheckTree geSystem68 graph tree69 := ⟨checked70, checked71⟩

def leaf76_low0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf76_high0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf76_low1 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf76_high1 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf76_low2 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [3], coeff := tab [1] }

def leaf76_high2 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf76_low3 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf76_high3 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf76_low4 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf76_high4 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf76_low5 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf76_high5 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf76_data : Leaf 32 := {
  den := 877511640
  productCount := 39
  products := tab [⟨3, 35, 274065240⟩, ⟨7, 45, 68674824⟩, ⟨8, 45, 274699296⟩, ⟨10, 15, 137349648⟩, ⟨10, 27, 68674824⟩, ⟨10, 32, 68674824⟩, ⟨10, 33, 110642772⟩, ⟨10, 34, 53413752⟩, ⟨10, 40, 68674824⟩, ⟨10, 45, 665764266⟩, ⟨13, 35, 234003104⟩, ⟨14, 36, 68674824⟩, ⟨14, 45, 150703086⟩, ⟨15, 15, 139257282⟩, ⟨15, 19, 167871792⟩, ⟨15, 20, 80120628⟩, ⟨15, 35, 17168706⟩, ⟨17, 17, 396787872⟩, ⟨17, 25, 324297780⟩, ⟨17, 30, 156425988⟩, ⟨17, 35, 406326042⟩, ⟨17, 45, 135442014⟩, ⟨18, 45, 34337412⟩, ⟨19, 19, 219377910⟩, ⟨19, 20, 270884028⟩, ⟨19, 35, 617436840⟩, ⟨20, 35, 175502328⟩, ⟨20, 37, 11445804⟩, ⟨22, 37, 179317596⟩, ⟨23, 45, 150703086⟩, ⟨25, 37, 68674824⟩, ⟨27, 36, 68674824⟩, ⟨30, 35, 398059628⟩, ⟨31, 45, 116365674⟩, ⟨35, 44, 274065240⟩, ⟨36, 40, 68674824⟩, ⟨37, 37, 150703086⟩, ⟨38, 44, 68674824⟩, ⟨45, 45, 26706876⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 6
  halves := tab [⟨⟨2544, 3⟩, 74397726, leaf76_low0, leaf76_high0⟩, ⟨⟨2424, 7⟩, 179317596, leaf76_low1, leaf76_high1⟩, ⟨⟨2528, 12⟩, 144026367, leaf76_low2, leaf76_high2⟩, ⟨⟨6592, 5⟩, 294729453, leaf76_low3, leaf76_high3⟩, ⟨⟨13831, 3⟩, 89658798, leaf76_low4, leaf76_high4⟩, ⟨⟨11576, 2⟩, 95381700, leaf76_low5, leaf76_high5⟩] }

def tree76 : ProofTree 32 := .leaf leaf76_data

theorem checked76 : CheckTree leSystem68 graph tree76 := by decide +kernel

def tree68 : ProofTree 31 := .split normal68 beta68 tree69 tree76

theorem checked68 : CheckTree leSystem14 graph tree68 := ⟨checked69, checked76⟩

def tree14 : ProofTree 30 := .split normal14 beta14 tree15 tree68

theorem checked14 : CheckTree geSystem13 graph tree14 := ⟨checked15, checked68⟩

def leaf77_low0 : Dual 30 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf77_high0 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf77_low1 : Dual 30 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_high1 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf77_low2 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf77_high2 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf77_low3 : Dual 30 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_high3 : Dual 30 := { den := 1, massCoeff := 1, terms := 2, row := tab [19, 29], coeff := tab [1, 1] }

def leaf77_low4 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf77_high4 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [8], coeff := tab [1] }

def leaf77_low5 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [7], coeff := tab [1] }

def leaf77_high5 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf77_low6 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf77_high6 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_low7 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf77_high7 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf77_low8 : Dual 30 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 29], coeff := tab [1, 1] }

def leaf77_high8 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_low9 : Dual 30 := { den := 1, massCoeff := 0, terms := 2, row := tab [19, 29], coeff := tab [1, 1] }

def leaf77_high9 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_low10 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf77_high10 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf77_low11 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf77_high11 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf77_low12 : Dual 30 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf77_high12 : Dual 30 := { den := 1, massCoeff := 1, terms := 2, row := tab [21, 29], coeff := tab [1, 1] }

def leaf77_data : Leaf 30 := {
  den := 3470135965277356416863438139144388442129065518092250240522071170382429049738551613072066452980031168823382404868
  productCount := 74
  products := tab [⟨0, 20, 36231055575583138462510460560726318907774743541720171484994025269734513476054353947643545199557668117198177520⟩, ⟨0, 25, 40507353963881537425011695205377544615436872805399205992302010094048184975822118161956855981866031020784473440⟩, ⟨0, 27, 36231055575583138462510460560726318907774743541720171484994025269734513476054353947643545199557668117198177520⟩, ⟨2, 17, 749346910791746721070518282366918993216871579873020190851797522962022776463360565592180621310915906221690744656⟩, ⟨2, 42, 23526305014050972018594363091032833821846952115226205514173144845582787658274088966379462118281514061788948416⟩, ⟨7, 40, 618952990084856556703237774647569808115047114769112915498024768736635768512418134630437805154443170584177023200⟩, ⟨7, 43, 570092784001199446950581262759492062432969893220749301477374242061711479504963191560302323116214546104421482152⟩, ⟨10, 14, 255258070803545089048665480257080895790715191190550728814313992037312253767456939431443170001036506942769753440⟩, ⟨10, 33, 458158971728400958748420787335150419048926585813635029145205620281337172856120094418612263501496966997919252160⟩, ⟨10, 40, 644029009053751883585940928572596012558984940687877323110820399802156409399884096002719829904605061374002714880⟩, ⟨11, 14, 131444317786837817149343505906338749572819145340752473990171926694070499227099550096248888729034974398252647400⟩, ⟨11, 16, 49494722513712623383017459593258457842316686106121692266346830083218939170140813158270579971503502245681187040⟩, ⟨11, 26, 531059612890186807043562594423460200376913238605675649588330129998567073045562014080452285958521676937987097860⟩, ⟨11, 40, 366360105660681061890981615038592557528227596551164902594671362942334572934748639271822525454022035404667165280⟩, ⟨11, 42, 616991252000046946027216505832919154212723124974598868661781319215990528335055565467202389109196850022301635360⟩, ⟨12, 27, 13734023705432130762833780564356238741645483259878094907680232973839556119770823703988010537387295478023231760⟩, ⟨12, 30, 482377983464283265176513193658003497354733708375502829117380941324705271732554124792871999413363694839104758605⟩, ⟨12, 35, 13321036428301414098820224782830491319471882675607928266182490843468181111690702965608332677337901436137696320⟩, ⟨12, 39, 29760977612114222750794756054265377261770372529981692224189870194883886617456501908584654051856975335453429600⟩, ⟨14, 15, 256413546027525988133694720881330762713479712093290540394621098378580875339563654374948571116738176658660336800⟩, ⟨14, 19, 89713805314697993090555029884367709118987213986449465184605451518186690268754605029497690342464408586191052000⟩, ⟨14, 35, 824425292553719427064640200398887387072253248230384150529662183699828510059162271349019427568816876691649213320⟩, ⟨14, 36, 255258070803545089048665480257080895790715191190550728814313992037312253767456939431443170001036506942769753440⟩, ⟨14, 37, 42392512961618898096332774679740664783694551586336923548662778452119072002038388931565086626746358235247974240⟩, ⟨14, 42, 65027989583130667973031267657922952088495195582546028018306520463301657539266966521210693844824116806222434080⟩, ⟨15, 20, 35265548674517463137628745487066493787829526798738468631509541308165255890197440269725311610228895570262905400⟩, ⟨15, 21, 247368704075952614924427176175543526304510247014765499244154878911009782882806623193181643608135698807314018360⟩, ⟨15, 43, 100099903545361106906038516036365663136223810682573037884823236482407534026791195842527999878265095887900093020⟩, ⟨16, 20, 15755414254585781488048438392405643535629627409742861808583604380129222154803305891218936038349708622537434240⟩, ⟨16, 22, 411274665430816992325057014035833243107843014755065518618137939522780584248347036745596522956624986561643838976⟩, ⟨16, 25, 65027989583130667973031267657922952088495195582546028018306520463301657539266966521210693844824116806222434080⟩, ⟨16, 27, 549229206982700749642724519643176588143117695064093790600660827510188100367621717236700392617435346262626889280⟩, ⟨16, 35, 52247879391305169978559626939934900708493231171832351016419656683414722904824513764732306084514780287787250560⟩, ⟨16, 41, 1498680118112381913023741052083062298944153765024099869657971144574028874566417867636904223427176966953810293680⟩, ⟨17, 27, 793172569045147056626895669926249825993697242741912071620694597651076841050383570866507579987776759797455975168⟩, ⟨17, 39, 845123908899580120298952489635441465888118372109694135352308358198333719015860723570863703769263982994521818560⟩, ⟨19, 38, 555470447971140530888664571002758140281107668871640310948395609640985692417253782205299260715360747924702194840⟩, ⟨20, 20, 62359629833755615577828081871844430029895594533752336497662960571140422889135600510778542559821243668008232720⟩, ⟨20, 41, 749346910791746721070518282366918993216871579873020190851797522962022776463360565592180621310915906221690744656⟩, ⟨20, 42, 7763154339088407992712905046817322122421533416098132692036999697367922102003194905013357186681260232916934880⟩, ⟨21, 21, 749346910791746721070518282366918993216871579873020190851797522962022776463360565592180621310915906221690744656⟩, ⟨21, 27, 2047945567616568219979279803498104058918152716915592643938678674263026269925170695270081046689751469968841247360⟩, ⟨21, 42, 458014051418733015035911222443826326151251804572435639183145657611015838921756817416121904204898264828694007400⟩, ⟨22, 22, 378351177277179866631634567221153035114008940817831129978759193400465481035184343757220369583927102519023259080⟩, ⟨22, 26, 206597042769705937428675524520396807603050555784819428342171335033990120682270695489321159520025102041088116640⟩, ⟨22, 37, 135817220726908742573098573617508531848235829236628779387105239323814527577120474463443078765030267088605475200⟩, ⟨22, 41, 749346910791746721070518282366918993216871579873020190851797522962022776463360565592180621310915906221690744656⟩, ⟨23, 37, 279041380604800446467967162229209023835411529985234530351094877781886569080869477895047125433844143588537991264⟩, ⟨25, 27, 65027989583130667973031267657922952088495195582546028018306520463301657539266966521210693844824116806222434080⟩, ⟨25, 30, 255258070803545089048665480257080895790715191190550728814313992037312253767456939431443170001036506942769753440⟩, ⟨25, 33, 331731008670197782141887756689080049405258715244502699127076218002565032206222452101123940878346483185966079840⟩, ⟨25, 35, 39358752244678847327894161314865894011974579625661988431083616613120542679721301956986434734743175698834063040⟩, ⟨26, 26, 93182867603988141051092066485696643091364807652950196384010173596226132642197318005933691257962495276956764000⟩, ⟨26, 29, 259538808084371180232831166232792965915527664262848652244306230879594049443425372046000575861651328950344839520⟩, ⟨26, 33, 93182867603988141051092066485696643091364807652950196384010173596226132642197318005933691257962495276956764000⟩, ⟨27, 27, 549229206982700749642724519643176588143117695064093790600660827510188100367621717236700392617435346262626889280⟩, ⟨27, 41, 1542279995365563721218963802634374661654411305331495694818017273210427190931301387795986961087343699606164396160⟩, ⟨27, 43, 549229206982700749642724519643176588143117695064093790600660827510188100367621717236700392617435346262626889280⟩, ⟨28, 43, 147273421308117490620378506352354079096972962843325848842038784709749015579646816871765333154229106593692090880⟩, ⟨30, 33, 295773384465364711242172229856952403600590883585481917463599351014844830433703957623540116487038602655563940320⟩, ⟨33, 34, 20717193967597124613389066005536376052074181713408151124421127550587827937883152970393854701173273576799223232⟩, ⟨33, 35, 279041380604800446467967162229209023835411529985234530351094877781886569080869477895047125433844143588537991264⟩, ⟨33, 39, 36231055575583138462510460560726318907774743541720171484994025269734513476054353947643545199557668117198177520⟩, ⟨33, 40, 242807929299534813253131327528443824283784870227115940292049366627880665627668440061175789792176559121670196480⟩, ⟨35, 38, 75784448048135458715069773060482203201984003796461426383299124631891680933693257848595911018947061101337388432⟩, ⟨35, 40, 123543894916717931595026943352387080226766978908753320056102954346175581263083304886275395312232243999865524928⟩, ⟨36, 40, 205760912843242275306856949630307196446682277514177911207692208324948819943959680342974221971989363769572413430⟩, ⟨37, 37, 295723461161972271445447120611651066948382460676079067981084537073637171097346737473531454589317566901847767040⟩, ⟨37, 43, 391845807571260975965855757586912585705177236527508697640691570685965606241192799188247958831703040667995481120⟩, ⟨39, 41, 95778534744039785234935650163599700325672039662306261302392792444596593067389735866311292169436949497835050080⟩, ⟨40, 40, 183174017044883667769407724359801096178896357378080866979852491393027276342280663359933935261106803032403689280⟩, ⟨40, 42, 236868941267748694385165089141798156226786719248864526507886611926516121474090656828735198801810465809820470400⟩, ⟨41, 43, 602073026581982682967970885097803988579600627869945085910819045929938059551257245235815099162646002606507394400⟩, ⟨42, 42, 352688445201879787883892715380465934601461463806822759650265048166987292785983933015262205178560197661105935220⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 13
  halves := tab [⟨⟨13831, 7⟩, 510313233760664466579804199401079851282709623087627251961843950694626644058151194491319215065665194722627925200, leaf77_low0, leaf77_high0⟩, ⟨⟨7105, 5⟩, 497689695872900661353882727100105770750979437674406998886998337177443774441975875469691845008777687274226076524, leaf77_low1, leaf77_high1⟩, ⟨⟨5767, 13⟩, 322009878945048102274155924949589687818128997974507152438805462337875764482108504820941600772876072652487926600, leaf77_low2, leaf77_high2⟩, ⟨⟨7105, 1⟩, 62162497178854386023841270232628904961307937227533941334867397998207418391066678696729716819379237629015582880, leaf77_low3, leaf77_high3⟩, ⟨⟨11580, 1⟩, 232731440742100831805564357604736716961363868146869845839655759696168067099993677888133167551468531246876158880, leaf77_low4, leaf77_high4⟩, ⟨⟨4739, 6⟩, 448314930329865727658680161262662945126872354593254649176914337802782562332825496576721675645265125102909899008, leaf77_low5, leaf77_high5⟩, ⟨⟨9246, 5⟩, 472373715858039150216279489288538836161167860533468576685099531323612516594142048094582393840887991764191712960, leaf77_low6, leaf77_high6⟩, ⟨⟨2544, 3⟩, 749346910791746721070518282366918993216871579873020190851797522962022776463360565592180621310915906221690744656, leaf77_low7, leaf77_high7⟩, ⟨⟨9276, 1⟩, 24751283805795423486039005391778480661358241348044688397578736552949081166871812571618906294197741256161696800, leaf77_low8, leaf77_high8⟩, ⟨⟨11324, 1⟩, 19495112300969204341250946943412039262485536162898119737868195869232927975255214171578486867677097326482415120, leaf77_low9, leaf77_high9⟩, ⟨⟨11576, 6⟩, 7877707127292890744024219196202821767814813704871430904291802190064611077401652945609468019174854311268717120, leaf77_low10, leaf77_high10⟩, ⟨⟨4743, 6⟩, 23289463017265223978138715140451966367264600248294398076110999092103766306009584715040071560043780698750804640, leaf77_low11, leaf77_high11⟩, ⟨⟨5057, 1⟩, 99780095546813627331258840266281427790740667517452996230239136685339139349389307037919284223701948616692744480, leaf77_low12, leaf77_high12⟩] }

def tree77 : ProofTree 30 := .leaf leaf77_data

theorem checked77 : CheckTree leSystem13 graph tree77 := by decide +kernel

def tree13 : ProofTree 29 := .split normal13 beta13 tree14 tree77

theorem checked13 : CheckTree geSystem12 graph tree13 := ⟨checked14, checked77⟩

def normal78 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]

def beta78 : ℤ := 20

def geSystem78 : LinearSystem 30 := leSystem12.append normal78 beta78

def leSystem78 : LinearSystem 30 := leSystem12.append (fun i => -normal78 i) (-beta78)

def normal79 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]

def beta79 : ℤ := 20

def geSystem79 : LinearSystem 31 := geSystem78.append normal79 beta79

def leSystem79 : LinearSystem 31 := geSystem78.append (fun i => -normal79 i) (-beta79)

def normal80 : IVec := tab [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta80 : ℤ := 20

def geSystem80 : LinearSystem 32 := geSystem79.append normal80 beta80

def leSystem80 : LinearSystem 32 := geSystem79.append (fun i => -normal80 i) (-beta80)

def normal81 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]

def beta81 : ℤ := 20

def geSystem81 : LinearSystem 33 := geSystem80.append normal81 beta81

def leSystem81 : LinearSystem 33 := geSystem80.append (fun i => -normal81 i) (-beta81)

def normal82 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]

def beta82 : ℤ := 20

def geSystem82 : LinearSystem 34 := geSystem81.append normal82 beta82

def leSystem82 : LinearSystem 34 := geSystem81.append (fun i => -normal82 i) (-beta82)

def normal83 : IVec := tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1]

def beta83 : ℤ := 20

def geSystem83 : LinearSystem 35 := geSystem82.append normal83 beta83

def leSystem83 : LinearSystem 35 := geSystem82.append (fun i => -normal83 i) (-beta83)

def leaf84_low0 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf84_high0 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf84_low1 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf84_high1 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf84_low2 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf84_high2 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf84_low3 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf84_high3 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf84_low4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf84_high4 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf84_low5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf84_high5 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf84_low6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf84_high6 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf84_low7 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf84_high7 : Dual 35 := { den := 1, massCoeff := 0, terms := 2, row := tab [20, 34], coeff := tab [1, 1] }

def leaf84_low8 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf84_high8 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf84_low9 : Dual 35 := { den := 1, massCoeff := -1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf84_high9 : Dual 35 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf84_low10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf84_high10 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf84_low11 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [24], coeff := tab [1] }

def leaf84_high11 : Dual 35 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf84_data : Leaf 35 := {
  den := 62080357669789561302926706949819033876232017986609896113249436465760736303851322281519636087331519462252138436099472312
  productCount := 82
  products := tab [⟨7, 23, 267585327808873946699341533595413419085939013028647940292746064595708162108474955507205985110017707941369783014181600⟩, ⟨7, 37, 326306418142752986250971016000714392788109598016537829949629892174529795580374190158590215745198992075678263649356800⟩, ⟨7, 40, 8670769636323229953609649130871095861648596563022197576997809097838393121468047619299228681827897747471052781051086400⟩, ⟨9, 43, 2429573664639816347359203560094387967085287017080625293238320543319736187133359650003349349285019081011519433359532800⟩, ⟨9, 46, 838916162860253454516854537758593421999160148954680029025906580894652616340083644292862007371947408681051211612028800⟩, ⟨10, 17, 2423535581596287757493135331302603219108684874757964528297063455917885336093574972401601354630070291745259055768083200⟩, ⟨10, 22, 323669426755259414151445442096641883357340203454881763023551027039646994834026015003502547161231012734086494573984000⟩, ⟨10, 33, 12434111197481358950134314771632485544192230394886763354188071516242672842771590622574612618036261446211253191992321600⟩, ⟨10, 39, 2671466633370561205572114655075520856120276375974534354725940218668627388919036850883417130032799739939249145174370400⟩, ⟨10, 40, 4138653070110583708949815719609060881862523401509754809861139132413619573944412645178119236368273882826519310619342080⟩, ⟨10, 43, 8830025279877629737335926046722914910814178592797685343514808246680523846689219161536378175313418219059837617119443200⟩, ⟨11, 23, 1825876354460551636301389288062820977292289735960185945526973146653067459093123225813876133691885536541111460567356800⟩, ⟨12, 22, 6469009826224038521301814333209775235818021038922925708283864640244323100041083750689747618089349487781853767055827200⟩, ⟨12, 30, 6705724072395210797908665781771919357583487248548656178561199819222512784063608461842052882979775611929382624667196800⟩, ⟨13, 19, 5496179331133794040187345984676764451239780714631967563168276206325779260027775864060927578050755591852344222375468800⟩, ⟨13, 35, 652708136057159813911477946433671984873178340191374882396324512705418974862728629788605253399202072642032835202816800⟩, ⟨13, 43, 10471290900279790106981461459251840785435300172494560362299267684420001331666586210691626983582379703536976569036889600⟩, ⟨14, 23, 267585327808873946699341533595413419085939013028647940292746064595708162108474955507205985110017707941369783014181600⟩, ⟨14, 35, 1588656198172369730797665482920800929061401699398429503785279785080031135667638712223884352542939777856636349548763200⟩, ⟨15, 15, 20119678038064244896387163839464091280696275811177486069260974886786892598279873840098319528613357042312290038831769600⟩, ⟨15, 27, 34670486730641876170865158030444714447636523753427345351313020129281639212706091179310904034908089956239018460931264000⟩, ⟨15, 40, 8833967079475807331968904898580743987601292640649476640931671247549538856664974359590722346634034896091693265357075200⟩, ⟨15, 42, 666628682433919523589232062218909135333560816350564533131995564952529327346751030095804440757305860321050090301102080⟩, ⟨15, 43, 1021049277165440059773803220298288046512135707609314509011794193852044302782338646014338627393488622407858382554114000⟩, ⟨16, 16, 10764900804702528902534361100472504102291350762437606925649452317820531764142647784532448439277052812245574164323714240⟩, ⟨16, 25, 4317886077083876704219295927938587140525861029134193010288196338935469240532556499890557471014144011610344950055612800⟩, ⟨16, 26, 799310678776722175548247671169131929973448725613471958986056913985463007843341497995774101444516415138168965570259200⟩, ⟨16, 27, 37145583425348853783210755918015412549363430941459848782636279648799891438646298869956034134860460235667472494384723200⟩, ⟨16, 28, 7390451910911756623124670927873323003325934645553133589037748450738606382043594009246641493514774790761641626105968000⟩, ⟨16, 33, 512526695988926775102144361561493607660993610094087282954939830639457532377017045842491546299476641836101462615398400⟩, ⟨16, 34, 3439323880978324411869652952583707104040878172999796240881833074027938704108930176048298534378066938636996657024384000⟩, ⟨16, 40, 3951691329777046046533191600858754230115140414172558494015256050456536143499285174554056355053896007216286405416825600⟩, ⟨16, 48, 7390451910911756623124670927873323003325934645553133589037748450738606382043594009246641493514774790761641626105968000⟩, ⟨17, 17, 7737481826728482586297481562747374692177761141953019861914303595381984420852597554028657702775468563545231754636161280⟩, ⟨17, 43, 8412073204478970038674257791432282359668049140673713820463554854223060793679032004642500758794758364778692086185322400⟩, ⟨20, 20, 5228645924137034231226705688543532798609738789340532480372695829051965905584852873921554382844944945549546455261067200⟩, ⟨20, 28, 8830025279877629737335926046722914910814178592797685343514808246680523846689219161536378175313418219059837617119443200⟩, ⟨20, 35, 1588656198172369730797665482920800929061401699398429503785279785080031135667638712223884352542939777856636349548763200⟩, ⟨20, 40, 2034069333278465125630643374644033854126404030886183556615894069010625609736768993370635273444433428649993108102560000⟩, ⟨20, 42, 267585327808873946699341533595413419085939013028647940292746064595708162108474955507205985110017707941369783014181600⟩, ⟨21, 27, 19567365359622271944753350118977173400175532780121167206097693459066268904952945339303678190709287400980916815686195200⟩, ⟨21, 40, 8131180576242319929314842957090694784980470236451397547847910026666849390722223021562933579425139462273059010043696000⟩, ⟨21, 42, 6689633195221848667483538339885335477148475325716198507318651614892704052711873887680149627750442698534244575354540000⟩, ⟨21, 48, 7334009318752048696647346472099588794231321302198073857570157054456115832109132193424232775664542620521934577887497600⟩, ⟨22, 22, 5837778986509194910559946485228377161342779568643346807487615978060495499944527010973723234785523940225480220254347200⟩, ⟨22, 25, 5353904382278578514657872491486054118220512819201530862859379165134661871837741204234527964911730074293033194435699200⟩, ⟨22, 28, 5244333351776874815987094892852030684514285197266848755895846841495610864554693953763192274173103125017764701946368000⟩, ⟨22, 41, 11005054754612233953343828163505911890407164499469120744403483602099852048897642715587271605797455552061426348692341440⟩, ⟨23, 28, 2429573664639816347359203560094387967085287017080625293238320543319736187133359650003349349285019081011519433359532800⟩, ⟨23, 48, 9689405554342382912060367111244443806901370577037356995863646970623537659506882599418827250299588582298021616513523200⟩, ⟨25, 27, 4830416407477770611310303649687808810243002817324065412085767575295434949416389398550830809017726001569856832279059200⟩, ⟨25, 33, 1856206526461557477435963860954229963626048701673810296781574029487836021536530588368923909999059714888970454928940800⟩, ⟨25, 34, 5116997186217595721018823479143395647092855527527612867557707014414972879138115167832977904996543914225634295400275200⟩, ⟨25, 42, 4050375652053017933476607605138102243228065562330751256827714583792500963207831697915850695567444954334611119552179200⟩, ⟨26, 27, 286742706936068155354490696508710915602484300335548832091995782846209208356425818372617960949303040380590252467852800⟩, ⟨26, 37, 1588656198172369730797665482920800929061401699398429503785279785080031135667638712223884352542939777856636349548763200⟩, ⟨26, 42, 1393095002561767307360386777989024700767188802752231633052837856632915424609619964716337470867301166729824171877478400⟩, ⟨26, 48, 4156824982602836546310736974140824047095728773195856916600375747704129429373367256133895830161328872432782842169811200⟩, ⟨27, 27, 26380632148802135058105062145076783422442934578333849369410855146357427093958571089243191326956333523725064950353734400⟩, ⟨27, 42, 8185336071996487779922968867671253744128101838541515068392030728551380935134505009352280267483919457145782636558254336⟩, ⟨28, 41, 1212496016633960070981391324104217055233161152786060979451505605199302609554027142142027120029767739109331829283010375⟩, ⟨28, 46, 2937279352827843936658756680796712006948466096979429564543391583746238955932415624135365954199989776174831480043139200⟩, ⟨28, 47, 1865786220131820524526556267036871709036383500680627168380021740022533414483136848236037360657828389798840672820195200⟩, ⟨30, 48, 357602511818310804344742141671289822741577482849345173663116860519609986227915839157095556137811683423950401263192000⟩, ⟨33, 34, 2142855904321215930522239611168143197715621253573578632516934982264919779402690811208975442180527594153832333417121280⟩, ⟨34, 36, 13233648031809405447161889086098296927272713476231365033264820969329511462612549965950831873655919088067466426503788800⟩, ⟨34, 42, 3503890329296077005123156866908284672987903247903964194851761964865518412296496595304174568213630649264169723101038080⟩, ⟨34, 43, 6265520095841975336927115456050792478205879917836600999480818254014439519771664869631138287807788473486079697848025600⟩, ⟨34, 48, 1908420493450630824199282113020453028706950212269416774890760359431235065742902756818120081869638047234651761677996800⟩, ⟨35, 40, 4562925048284395965379874197634747974200461003598762556326594401307085410344903690041640163887652056501191503003916800⟩, ⟨35, 42, 326306418142752986250971016000714392788109598016537829949629892174529795580374190158590215745198992075678263649356800⟩, ⟨35, 48, 1896680020379703462385931998410732954085057728071450500406397487240084176073232587096905407971359358757159261035891200⟩, ⟨36, 48, 22624151025868595803326017270046010630604111200154557543343022898141353480805283914221937022752623954535814189213128800⟩, ⟨38, 43, 788036903335583639926974784410752072004852833855877149973559637342508663586030616500770235415679794332270954772371200⟩, ⟨40, 40, 2420059846081612507775739700449366108885712836476043066783208475733387716967495529807544299232295745042625698582496640⟩, ⟨40, 42, 4369694382276951246099926791334809426238343882661998403615523113106612899674319176340975407330580434537708495435470400⟩, ⟨40, 44, 2142855904321215930522239611168143197715621253573578632516934982264919779402690811208975442180527594153832333417121280⟩, ⟨40, 48, 3885769648538998117195803134655303063447674728690231788692276681699821656609508146739515825502254167184362392980902400⟩, ⟨42, 45, 3011588783101417031870869211622910895291362122377550357782085807489513692175647569809877283355083531053476014342630400⟩, ⟨43, 48, 8133949181467336958101670954954554895829206383991310281428895433433393891562437502947960246175598519711758584876869600⟩, ⟨44, 48, 2260015328388032059494779915144879662450524724373927541221099867529621610345071751633102654672094953079327951191449600⟩, ⟨48, 48, 3373901959329280197513436727942169197170535381665560986299841684032842043976423352047379812256745013173792916265768000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 12
  halves := tab [⟨⟨11576, 2⟩, 9261321555492215292754832379544751623748304115266584189899052604002505340295189136062924165299633863667735520267059200, leaf84_low0, leaf84_high0⟩, ⟨⟨2360, 6⟩, 10657475717022962340643302282255092399645983008179626119814092186472840104577886639943654685926885535175586207603456000, leaf84_low1, leaf84_high1⟩, ⟨⟨3384, 6⟩, 1079648626985369663204299752941494143094571322132979515615949338890509454072455472655161539922158404215613733205045760, leaf84_low2, leaf84_high2⟩, ⟨⟨13959, 3⟩, 7221662507610250121806775561964583289055737205409230644741688880999218786978777667946878283310702026063350131123398400, leaf84_low3, leaf84_high3⟩, ⟨⟨9246, 5⟩, 3014912832530888794599203504350971503343560093815053172746525195798001014131691330924457721857682960999451153431308800, leaf84_low4, leaf84_high4⟩, ⟨⟨2544, 3⟩, 7574329183336355352503849343303664054126388521901823994123855110756983191548984864979093817755333780771022183310518400, leaf84_low5, leaf84_high5⟩, ⟨⟨9246, 0⟩, 8225083388547847749647898748749868629569052816880585268809203954008139847271230178114243277324960713503808093659891200, leaf84_low6, leaf84_high6⟩, ⟨⟨9246, 8⟩, 2239351360580876956746393275139171218643048734283835267860736604712780130190363555507198785209286469665651731196838400, leaf84_low7, leaf84_high7⟩, ⟨⟨7105, 5⟩, 5614172860323922248662358715295769544091770875091493481202936562230649161176768457806840007595223701921191412666237952, leaf84_low8, leaf84_high8⟩, ⟨⟨5089, 11⟩, 4578156051007282863882539512841881506485092258307250895864091960634534926929660005728008004832161374808096582543520000, leaf84_low9, leaf84_high9⟩, ⟨⟨4743, 6⟩, 2547347254399371431800418490032932609657024282084271577498117551105647306151196232974374302019986204475289241338652800, leaf84_low10, leaf84_high10⟩, ⟨⟨5767, 6⟩, 66896331952218486674835383398853354771484753257161985073186516148927040527118738876801496277504426985342445753545400, leaf84_low11, leaf84_high11⟩] }

def tree84 : ProofTree 35 := .leaf leaf84_data

theorem checked84 : CheckTree geSystem83 graph tree84 := by decide +kernel

def normal85 : IVec := tab [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta85 : ℤ := 20

def geSystem85 : LinearSystem 36 := leSystem83.append normal85 beta85

def leSystem85 : LinearSystem 36 := leSystem83.append (fun i => -normal85 i) (-beta85)

def leaf86_low0 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf86_high0 : Dual 36 := { den := 1, massCoeff := 0, terms := 4, row := tab [20, 28, 32, 35], coeff := tab [1, 2, 2, 1] }

def leaf86_low1 : Dual 36 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 32, 34], coeff := tab [1, 1, 1] }

def leaf86_high1 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf86_low2 : Dual 36 := { den := 2, massCoeff := 1, terms := 7, row := tab [0, 1, 3, 14, 20, 28, 35], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf86_high2 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf86_low3 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf86_high3 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf86_low4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf86_high4 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [23], coeff := tab [1] }

def leaf86_low5 : Dual 36 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf86_high5 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf86_low6 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf86_high6 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf86_low7 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf86_high7 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf86_low8 : Dual 36 := { den := 1, massCoeff := -1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf86_high8 : Dual 36 := { den := 1, massCoeff := 1, terms := 1, row := tab [14], coeff := tab [1] }

def leaf86_data : Leaf 36 := {
  den := 67759
  productCount := 67
  products := tab [⟨1, 45, 688⟩, ⟨3, 45, 5288⟩, ⟨7, 45, 2592⟩, ⟨10, 33, 14772⟩, ⟨10, 44, 4554⟩, ⟨10, 48, 9484⟩, ⟨11, 26, 2512⟩, ⟨12, 30, 7522⟩, ⟨12, 34, 2512⟩, ⟨12, 35, 1510⟩, ⟨12, 42, 3684⟩, ⟨13, 28, 1972⟩, ⟨13, 41, 2958⟩, ⟨13, 46, 6140⟩, ⟨14, 15, 7522⟩, ⟨14, 22, 2582⟩, ⟨14, 38, 6140⟩, ⟨15, 15, 16646⟩, ⟨15, 17, 6106⟩, ⟨15, 22, 10036⟩, ⟨15, 27, 23744⟩, ⟨15, 29, 6140⟩, ⟨15, 35, 7522⟩, ⟨15, 42, 5168⟩, ⟨15, 49, 28434⟩, ⟨17, 17, 12074⟩, ⟨17, 27, 15590⟩, ⟨17, 28, 2872⟩, ⟨17, 39, 10302⟩, ⟨17, 40, 8542⟩, ⟨17, 42, 3576⟩, ⟨17, 49, 6230⟩, ⟨19, 20, 4060⟩, ⟨20, 22, 3346⟩, ⟨20, 23, 4060⟩, ⟨20, 27, 2696⟩, ⟨20, 40, 20418⟩, ⟨20, 42, 136⟩, ⟨20, 44, 4060⟩, ⟨21, 27, 17546⟩, ⟨21, 42, 1832⟩, ⟨22, 36, 9002⟩, ⟨22, 39, 22834⟩, ⟨22, 43, 21708⟩, ⟨22, 48, 2582⟩, ⟨22, 49, 14772⟩, ⟨23, 42, 3134⟩, ⟨23, 46, 3134⟩, ⟨25, 25, 2004⟩, ⟨25, 26, 4606⟩, ⟨25, 33, 4606⟩, ⟨25, 35, 5100⟩, ⟨27, 27, 5288⟩, ⟨27, 38, 9108⟩, ⟨27, 49, 14772⟩, ⟨28, 28, 14578⟩, ⟨28, 34, 8046⟩, ⟨28, 46, 23942⟩, ⟨28, 48, 7850⟩, ⟨28, 49, 8046⟩, ⟨29, 42, 9860⟩, ⟨29, 45, 15864⟩, ⟨34, 42, 1228⟩, ⟨35, 38, 3684⟩, ⟨37, 42, 6032⟩, ⟨38, 43, 1972⟩, ⟨40, 45, 1092⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨11576, 2⟩, 8367, leaf86_low0, leaf86_high0⟩, ⟨⟨9246, 0⟩, 15815, leaf86_low1, leaf86_high1⟩, ⟨⟨3384, 6⟩, 6584, leaf86_low2, leaf86_high2⟩, ⟨⟨2416, 3⟩, 2212, leaf86_low3, leaf86_high3⟩, ⟨⟨2544, 3⟩, 12463, leaf86_low4, leaf86_high4⟩, ⟨⟨13959, 6⟩, 9663, leaf86_low5, leaf86_high5⟩, ⟨⟨10552, 6⟩, 2030, leaf86_low6, leaf86_high6⟩, ⟨⟨7105, 5⟩, 4356, leaf86_low7, leaf86_high7⟩, ⟨⟨7107, 5⟩, 6269, leaf86_low8, leaf86_high8⟩] }

def tree86 : ProofTree 36 := .leaf leaf86_data

theorem checked86 : CheckTree geSystem85 graph tree86 := by decide +kernel

def normal87 : IVec := tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 93565, 0, 0, 0, 0]

def beta87 : ℤ := 128112

def geSystem87 : LinearSystem 37 := leSystem85.append normal87 beta87

def leSystem87 : LinearSystem 37 := leSystem85.append (fun i => -normal87 i) (-beta87)

def leaf88_low0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf88_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf88_low1 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf88_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [34], coeff := tab [1] }

def leaf88_high2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf88_low3 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf88_high3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf88_low4 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf88_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf88_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_low6 : Dual 37 := { den := 2, massCoeff := 1, terms := 7, row := tab [0, 1, 2, 13, 20, 26, 28], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf88_high6 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf88_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf88_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 3, row := tab [28, 32, 34], coeff := tab [1, 1, 1] }

def leaf88_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf88_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf88_data : Leaf 37 := {
  den := 48337525236898
  productCount := 68
  products := tab [⟨10, 27, 7247181373816⟩, ⟨10, 33, 1369073572640⟩, ⟨10, 43, 4228987234258⟩, ⟨10, 44, 5014397373662⟩, ⟨10, 48, 7544918156754⟩, ⟨11, 23, 6208340630562⟩, ⟨11, 50, 106035124⟩, ⟨12, 30, 3827437270226⟩, ⟨12, 43, 4228987234258⟩, ⟨13, 28, 1586648326602⟩, ⟨13, 35, 1556672132734⟩, ⟨13, 41, 2649322061120⟩, ⟨13, 43, 1586648326602⟩, ⟨14, 14, 4770469775856⟩, ⟨14, 22, 315902844166⟩, ⟨14, 23, 3638998759272⟩, ⟨14, 35, 4228987234258⟩, ⟨14, 40, 1390386711324⟩, ⟨14, 45, 1705449604630⟩, ⟨14, 50, 42911728⟩, ⟨15, 15, 11609118032176⟩, ⟨15, 22, 10625766375774⟩, ⟨15, 27, 12332055931264⟩, ⟨15, 33, 6475919380486⟩, ⟨15, 40, 6375466002832⟩, ⟨15, 44, 1178115209106⟩, ⟨16, 17, 2867736765942⟩, ⟨16, 22, 4228987234258⟩, ⟨16, 28, 9808518301636⟩, ⟨17, 17, 9817363195966⟩, ⟨17, 27, 2867736765942⟩, ⟨17, 42, 171259617297⟩, ⟨17, 43, 9808518301636⟩, ⟨17, 48, 1163967063032⟩, ⟨19, 20, 3638998759272⟩, ⟨20, 35, 3434732200524⟩, ⟨20, 37, 5218663932410⟩, ⟨20, 40, 18282320817946⟩, ⟨20, 42, 282566846858⟩, ⟨20, 46, 4511554081116⟩, ⟨22, 22, 22196903270612⟩, ⟨22, 29, 2939053900588⟩, ⟨22, 41, 4296944565464⟩, ⟨22, 48, 5708857141456⟩, ⟨25, 26, 7073730959796⟩, ⟨25, 30, 1579665173138⟩, ⟨25, 33, 7073730959796⟩, ⟨25, 35, 7073730959796⟩, ⟨25, 49, 4228987234258⟩, ⟨27, 38, 13849067024940⟩, ⟨27, 41, 6136512600913⟩, ⟨27, 43, 4228987234258⟩, ⟨27, 46, 1966556096093⟩, ⟨27, 48, 3672005700723⟩, ⟨28, 46, 4228987234258⟩, ⟨28, 48, 4228987234258⟩, ⟨30, 42, 1532510085613⟩, ⟨36, 42, 11325529395312⟩, ⟨36, 45, 13849067024940⟩, ⟨37, 42, 1532510085613⟩, ⟨38, 42, 5934436838888⟩, ⟨38, 46, 2696477148645⟩, ⟨40, 40, 1469526950294⟩, ⟨40, 42, 2901583658253⟩, ⟨40, 46, 2838600522934⟩, ⟨42, 42, 3350288709810⟩, ⟨42, 45, 6588248400053⟩, ⟨46, 48, 541482541598⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨9246, 5⟩, 577561084351, leaf88_low0, leaf88_high0⟩, ⟨⟨13959, 6⟩, 7018752767947, leaf88_low1, leaf88_high1⟩, ⟨⟨9246, 0⟩, 6441191683596, leaf88_low2, leaf88_high2⟩, ⟨⟨11576, 2⟩, 8464957621980, leaf88_low3, leaf88_high3⟩, ⟨⟨2544, 3⟩, 9235379664450, leaf88_low4, leaf88_high4⟩, ⟨⟨2360, 6⟩, 554238988090, leaf88_low5, leaf88_high5⟩, ⟨⟨3384, 6⟩, 4153667627877, leaf88_low6, leaf88_high6⟩, ⟨⟨7105, 5⟩, 11157012323460, leaf88_low7, leaf88_high7⟩, ⟨⟨7105, 1⟩, 734763475147, leaf88_low8, leaf88_high8⟩] }

def tree88 : ProofTree 37 := .leaf leaf88_data

theorem checked88 : CheckTree geSystem87 graph tree88 := by decide +kernel

def leaf89_low0 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_high0 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf89_low1 : Dual 37 := { den := 374260, massCoeff := 0, terms := 9, row := tab [0, 1, 3, 9, 20, 22, 26, 34, 36], coeff := tab [280695, 93565, 93565, 93565, 93565, 93565, 93565, 93565, 1] }

def leaf89_high1 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low2 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf89_high2 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low3 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_high3 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf89_low4 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf89_high4 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low5 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf89_high5 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf89_low6 : Dual 37 := { den := 1, massCoeff := 0, terms := 3, row := tab [28, 32, 34], coeff := tab [1, 1, 1] }

def leaf89_high6 : Dual 37 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf89_low7 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf89_high7 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [34], coeff := tab [1] }

def leaf89_low8 : Dual 37 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf89_high8 : Dual 37 := { den := 1, massCoeff := 1, terms := 1, row := tab [35], coeff := tab [1] }

def leaf89_data : Leaf 37 := {
  den := 349294294519750273058097
  productCount := 77
  products := tab [⟨4, 36, 64812605030068290867916⟩, ⟨9, 46, 9514109634536776369236⟩, ⟨10, 17, 92108218371311081851962⟩, ⟨10, 27, 52640471373670857621104⟩, ⟨10, 43, 44792944797507047436494⟩, ⟨10, 48, 68829826815960893069038⟩, ⟨10, 50, 769846427885890072⟩, ⟨12, 30, 23257989956889875919166⟩, ⟨12, 43, 36786697856486570873536⟩, ⟨13, 19, 20749147100849028446776⟩, ⟨13, 27, 18379380770188603438298⟩, ⟨14, 15, 13600959878862817406150⟩, ⟨14, 23, 27057415799193389908740⟩, ⟨14, 42, 18521336738081800598306⟩, ⟨14, 45, 23278391555350188782924⟩, ⟨15, 15, 92503216918326186831054⟩, ⟨15, 21, 9514109634536776369236⟩, ⟨15, 22, 92784298616666881500632⟩, ⟨15, 27, 88336109805672054083320⟩, ⟨15, 34, 6810680738661565134954⟩, ⟨15, 35, 23257989956889875919166⟩, ⟨15, 50, 289183089821978196⟩, ⟨16, 17, 31822969809707914210312⟩, ⟨16, 20, 14914051748083025480626⟩, ⟨16, 22, 34263197887979482876340⟩, ⟨16, 28, 30280255121878077049920⟩, ⟨16, 40, 943178579111649704688⟩, ⟨17, 17, 63072756311765042202080⟩, ⟨17, 27, 34867802705059978838030⟩, ⟨17, 42, 14072990415541032192202⟩, ⟨17, 43, 39794364756414853419156⟩, ⟨17, 48, 23278391555350188782924⟩, ⟨19, 20, 18451632749454725890078⟩, ⟨19, 27, 943178579111649704688⟩, ⟨19, 40, 2010274733833503479268⟩, ⟨20, 20, 13528707899596694954370⟩, ⟨20, 27, 17958884643435090108344⟩, ⟨20, 28, 22507034211435270202728⟩, ⟨20, 35, 36629327017143064239400⟩, ⟨20, 37, 12143364051110364428114⟩, ⟨20, 40, 136351811944511483544638⟩, ⟨20, 46, 12350037280620632906720⟩, ⟨22, 22, 106367377614792646805458⟩, ⟨22, 25, 4020549467667006958536⟩, ⟨22, 28, 8718555979118760291072⟩, ⟨22, 30, 32078945429384944533388⟩, ⟨22, 39, 35107013927773539942766⟩, ⟨22, 43, 35775971778312150199812⟩, ⟨22, 46, 21561699142759316758848⟩, ⟨22, 48, 12761145268724561008384⟩, ⟨23, 42, 101701413681965848913796⟩, ⟨23, 46, 92187304047429072544560⟩, ⟨25, 25, 43335527303057653184448⟩, ⟨25, 26, 11745432463540136945030⟩, ⟨25, 27, 943178579111649704688⟩, ⟨25, 34, 40807247324153577832072⟩, ⟨25, 35, 55080959766597790129478⟩, ⟨25, 49, 22285910586071777233766⟩, ⟨25, 50, 125532330075777662⟩, ⟨26, 49, 14500787270414793639770⟩, ⟨27, 38, 67934601101502845464608⟩, ⟨27, 43, 73358223290216737151512⟩, ⟨27, 46, 9103517882768303190026⟩, ⟨27, 48, 33325088017230141677638⟩, ⟨28, 28, 17543306164656613539504⟩, ⟨28, 43, 17543306164656613539504⟩, ⟨28, 46, 46300807491023347242772⟩, ⟨28, 48, 46300807491023347242772⟩, ⟨29, 42, 15567883425136647414350⟩, ⟨35, 40, 2010274733833503479268⟩, ⟨36, 45, 38074917636571917617078⟩, ⟨38, 43, 22507034211435270202728⟩, ⟨38, 46, 4757054817268388184618⟩, ⟨40, 40, 16511062004248297119038⟩, ⟨42, 42, 71300126878149011734000⟩, ⟨42, 45, 66543072060880623549382⟩, ⟨49, 50, 154980893180300258⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨11576, 2⟩, 62697278439037739343861, leaf89_low0, leaf89_high0⟩, ⟨⟨3384, 6⟩, 34768715686927912657204, leaf89_low1, leaf89_high1⟩, ⟨⟨2360, 6⟩, 1036859000065525463045, leaf89_low2, leaf89_high2⟩, ⟨⟨13959, 6⟩, 49544048412168347247710, leaf89_low3, leaf89_high3⟩, ⟨⟨10552, 6⟩, 6764353949798347477185, leaf89_low4, leaf89_high4⟩, ⟨⟨2544, 3⟩, 62687077639807582911982, leaf89_low5, leaf89_high5⟩, ⟨⟨9246, 0⟩, 51819239206047407100716, leaf89_low6, leaf89_high6⟩, ⟨⟨7105, 5⟩, 71721191183773262296875, leaf89_low7, leaf89_high7⟩, ⟨⟨7105, 1⟩, 8255531002124148559519, leaf89_low8, leaf89_high8⟩] }

def tree89 : ProofTree 37 := .leaf leaf89_data

theorem checked89 : CheckTree leSystem87 graph tree89 := by decide +kernel

def tree87 : ProofTree 36 := .split normal87 beta87 tree88 tree89

theorem checked87 : CheckTree leSystem85 graph tree87 := ⟨checked88, checked89⟩

def tree85 : ProofTree 35 := .split normal85 beta85 tree86 tree87

theorem checked85 : CheckTree leSystem83 graph tree85 := ⟨checked86, checked87⟩

def tree83 : ProofTree 34 := .split normal83 beta83 tree84 tree85

theorem checked83 : CheckTree geSystem82 graph tree83 := ⟨checked84, checked85⟩

def leaf90_low0 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf90_high0 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf90_low1 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf90_high1 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf90_low2 : Dual 34 := { den := 5, massCoeff := 1, terms := 7, row := tab [1, 2, 13, 20, 31, 32, 33], coeff := tab [1, 1, 5, 1, 1, 2, 4] }

def leaf90_high2 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf90_low3 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf90_high3 : Dual 34 := { den := 1, massCoeff := 0, terms := 3, row := tab [26, 32, 33], coeff := tab [1, 1, 1] }

def leaf90_low4 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf90_high4 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf90_low5 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf90_high5 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf90_low6 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf90_high6 : Dual 34 := { den := 1, massCoeff := 1, terms := 1, row := tab [33], coeff := tab [1] }

def leaf90_low7 : Dual 34 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf90_high7 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf90_low8 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf90_high8 : Dual 34 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf90_data : Leaf 34 := {
  den := 5981660480081489165253940231754049605023361971494702253568000
  productCount := 56
  products := tab [⟨2, 47, 61346872087973130987793723859461525074490267111069362201600⟩, ⟨5, 40, 408416125299336538349353591112824800743715489742747020384000⟩, ⟨5, 46, 816832250598673076698707182225649601487430979485494040768000⟩, ⟨6, 47, 85534709295284293971745079742763004828068656390816832896000⟩, ⟨9, 47, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨10, 18, 498443335714781689275824006358124891230233420277438567888000⟩, ⟨10, 27, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨10, 28, 535470554939308329050599503973299883150193617212334004359680⟩, ⟨10, 34, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨10, 43, 535470554939308329050599503973299883150193617212334004359680⟩, ⟨13, 19, 498443335714781689275824006358124891230233420277438567888000⟩, ⟨13, 41, 1781201920274881624912135787426828655425687075403199588188000⟩, ⟨15, 15, 948258053311048091793031036486188817462395287357078251104000⟩, ⟨15, 27, 2718237530504635278453142328968032439862173847519004322176000⟩, ⟨15, 30, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨15, 40, 876960455317736205192051259306776124420109927405418232224000⟩, ⟨15, 43, 2439386278935936193598733155540684951550727614445344511968000⟩, ⟨15, 45, 1119269659698031826693268686506206549556328681528837022528000⟩, ⟨15, 46, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨16, 16, 2164201274977061479900181985451905265435252368136700479776000⟩, ⟨16, 22, 4190833379499968399244575175026744183520080208136581527654400⟩, ⟨16, 27, 2673650052774088981275519970104981916558972066368180478151232⟩, ⟨16, 30, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨16, 40, 293761965932859058345369673597148639851924744283565431552000⟩, ⟨16, 45, 1881591722544802489440194970293075036971418231021737407168000⟩, ⟨16, 46, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨16, 47, 1061649610640764711729017257161853016587828955486516485664000⟩, ⟨17, 17, 498443335714781689275824006358124891230233420277438567888000⟩, ⟨17, 27, 193361638854872207046655864535479483666900895797282203060000⟩, ⟨17, 40, 1711781091051427061071006642829891891650348585880971346956800⟩, ⟨17, 43, 2439386278935936193598733155540684951550727614445344511968000⟩, ⟨20, 20, 498443335714781689275824006358124891230233420277438567888000⟩, ⟨20, 27, 193361638854872207046655864535479483666900895797282203060000⟩, ⟨20, 40, 1711781091051427061071006642829891891650348585880971346956800⟩, ⟨21, 40, 1086450708315813213343397638858725348853399408260979378443375⟩, ⟨21, 47, 2378027841664703913926840350334035844705695445105452367523840⟩, ⟨22, 22, 1796066768357732902697801587156371814768159531167306571440000⟩, ⟨22, 43, 2439386278935936193598733155540684951550727614445344511968000⟩, ⟨25, 47, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨27, 27, 2391038267961817020037950277075338830658604153061884636992000⟩, ⟨27, 40, 1714249288587313700586332686879307938573457867256897903456000⟩, ⟨27, 43, 4878772557871872387197466311081369903101455228890689023936000⟩, ⟨27, 47, 1110001065748718502098865761773130722782068062123670193600000⟩, ⟨34, 36, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨34, 40, 408416125299336538349353591112824800743715489742747020384000⟩, ⟨34, 41, 604262199080291711157221489406335885708101423118183212608000⟩, ⟨34, 42, 481546951453263665910541836651069810171581439929050819824000⟩, ⟨36, 40, 1748968261520727648952638159018635694291401317732986974918400⟩, ⟨36, 45, 461100675384358305388710155718916837489857626575871509056000⟩, ⟨36, 46, 535470554939308329050599503973299883150193617212334004359680⟩, ⟨36, 47, 1202947044853551339481318272327988564309837081339963471104000⟩, ⟨40, 43, 393507896616932912586176847124835440444921121271662027280000⟩, ⟨41, 46, 391682621243812077793826231462864853135899659044753908736000⟩, ⟨42, 46, 963093902906527331821083673302139620343162879858101639648000⟩, ⟨44, 47, 267729482459211324453341887443631681149097910382998539008000⟩, ⟨45, 47, 1639886473762102673433614322027681892541940698091858109248000⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 9
  halves := tab [⟨⟨11576, 2⟩, 516904200000514344434187858445462850164686509917343700032000, leaf90_low0, leaf90_high0⟩, ⟨⟨2416, 3⟩, 1307081811470591413207861527361923705268830631796418477312000, leaf90_low1, leaf90_high1⟩, ⟨⟨9262, 4⟩, 479704864447308693438387013637894632161427652597835614208000, leaf90_low2, leaf90_high2⟩, ⟨⟨9246, 11⟩, 756735462887606169507143552113894982179695799242697028544000, leaf90_low3, leaf90_high3⟩, ⟨⟨9246, 0⟩, 1202947044853551339481318272327988564309837081339963471104000, leaf90_low4, leaf90_high4⟩, ⟨⟨13959, 3⟩, 249221667857390844637912003179062445615116710138719283944000, leaf90_low5, leaf90_high5⟩, ⟨⟨2544, 3⟩, 498443335714781689275824006358124891230233420277438567888000, leaf90_low6, leaf90_high6⟩, ⟨⟨4803, 2⟩, 721400424992353826633393995150635088478417456045566826592000, leaf90_low7, leaf90_high7⟩, ⟨⟨4743, 6⟩, 249221667857390844637912003179062445615116710138719283944000, leaf90_low8, leaf90_high8⟩] }

def tree90 : ProofTree 34 := .leaf leaf90_data

theorem checked90 : CheckTree leSystem82 graph tree90 := by decide +kernel

def tree82 : ProofTree 33 := .split normal82 beta82 tree83 tree90

theorem checked82 : CheckTree geSystem81 graph tree82 := ⟨checked83, checked90⟩

def leaf91_low0 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf91_high0 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf91_low1 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf91_high1 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf91_low2 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf91_high2 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [24], coeff := tab [1] }

def leaf91_low3 : Dual 33 := { den := 3, massCoeff := 1, terms := 7, row := tab [0, 1, 2, 13, 20, 26, 32], coeff := tab [3, 1, 1, 1, 1, 1, 1] }

def leaf91_high3 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf91_low4 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf91_high4 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf91_low5 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [23], coeff := tab [1] }

def leaf91_high5 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [25], coeff := tab [1] }

def leaf91_low6 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [32], coeff := tab [1] }

def leaf91_high6 : Dual 33 := { den := 3, massCoeff := 4, terms := 7, row := tab [0, 1, 2, 13, 20, 26, 32], coeff := tab [3, 1, 1, 1, 1, 1, 1] }

def leaf91_low7 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf91_high7 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf91_low8 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf91_high8 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [32], coeff := tab [1] }

def leaf91_low9 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf91_high9 : Dual 33 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf91_low10 : Dual 33 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf91_high10 : Dual 33 := { den := 1, massCoeff := 1, terms := 1, row := tab [27], coeff := tab [1] }

def leaf91_data : Leaf 33 := {
  den := 235167
  productCount := 61
  products := tab [⟨4, 14, 27850⟩, ⟨4, 36, 10270⟩, ⟨4, 40, 5646⟩, ⟨4, 46, 27850⟩, ⟨7, 20, 46382⟩, ⟨7, 22, 1584⟩, ⟨10, 18, 36784⟩, ⟨10, 27, 43724⟩, ⟨10, 28, 1934⟩, ⟨10, 33, 5646⟩, ⟨10, 43, 7922⟩, ⟨11, 14, 7460⟩, ⟨11, 17, 19898⟩, ⟨11, 23, 64290⟩, ⟨12, 30, 5048⟩, ⟨13, 27, 61864⟩, ⟨13, 28, 14648⟩, ⟨13, 35, 9658⟩, ⟨13, 41, 15136⟩, ⟨13, 43, 20636⟩, ⟨14, 14, 39822⟩, ⟨14, 20, 4148⟩, ⟨14, 35, 47282⟩, ⟨14, 40, 41636⟩, ⟨15, 15, 31640⟩, ⟨15, 27, 49652⟩, ⟨15, 40, 5646⟩, ⟨15, 42, 7460⟩, ⟨15, 46, 32934⟩, ⟨16, 17, 25886⟩, ⟨16, 22, 11634⟩, ⟨16, 28, 71514⟩, ⟨17, 17, 43694⟩, ⟨17, 43, 71514⟩, ⟨19, 20, 7500⟩, ⟨20, 20, 1676⟩, ⟨20, 28, 5988⟩, ⟨20, 40, 75326⟩, ⟨22, 22, 68172⟩, ⟨22, 30, 26146⟩, ⟨22, 34, 7124⟩, ⟨22, 40, 33270⟩, ⟨22, 41, 57262⟩, ⟨25, 25, 24046⟩, ⟨25, 29, 27384⟩, ⟨25, 30, 14850⟩, ⟨25, 35, 40592⟩, ⟨26, 42, 19898⟩, ⟨27, 27, 25886⟩, ⟨27, 39, 25886⟩, ⟨27, 41, 45628⟩, ⟨27, 42, 65526⟩, ⟨27, 43, 5988⟩, ⟨28, 41, 5988⟩, ⟨29, 45, 5646⟩, ⟨29, 46, 6888⟩, ⟨36, 45, 47624⟩, ⟨37, 46, 20496⟩, ⟨40, 46, 1242⟩, ⟨42, 43, 5988⟩, ⟨44, 46, 19898⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 11
  halves := tab [⟨⟨11576, 2⟩, 35746, leaf91_low0, leaf91_high0⟩, ⟨⟨13959, 6⟩, 23703, leaf91_low1, leaf91_high1⟩, ⟨⟨11576, 6⟩, 838, leaf91_low2, leaf91_high2⟩, ⟨⟨3384, 6⟩, 22995, leaf91_low3, leaf91_high3⟩, ⟨⟨9246, 5⟩, 13910, leaf91_low4, leaf91_high4⟩, ⟨⟨13831, 3⟩, 7461, leaf91_low5, leaf91_high5⟩, ⟨⟨12935, 6⟩, 1056, leaf91_low6, leaf91_high6⟩, ⟨⟨9246, 0⟩, 24841, leaf91_low7, leaf91_high7⟩, ⟨⟨2544, 3⟩, 46688, leaf91_low8, leaf91_high8⟩, ⟨⟨4803, 2⟩, 13992, leaf91_low9, leaf91_high9⟩, ⟨⟨7105, 5⟩, 43937, leaf91_low10, leaf91_high10⟩] }

def tree91 : ProofTree 33 := .leaf leaf91_data

theorem checked91 : CheckTree leSystem81 graph tree91 := by decide +kernel

def tree81 : ProofTree 32 := .split normal81 beta81 tree82 tree91

theorem checked81 : CheckTree geSystem80 graph tree81 := ⟨checked82, checked91⟩

def leaf92_low0 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_high0 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf92_low1 : Dual 32 := { den := 1, massCoeff := 2, terms := 5, row := tab [1, 2, 8, 13, 31], coeff := tab [1, 1, 1, 2, 1] }

def leaf92_high1 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf92_low2 : Dual 32 := { den := 2, massCoeff := 1, terms := 6, row := tab [1, 2, 13, 14, 29, 31], coeff := tab [1, 1, 2, 1, 1, 1] }

def leaf92_high2 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf92_low3 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf92_high3 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_low4 : Dual 32 := { den := 2, massCoeff := 1, terms := 7, row := tab [0, 1, 3, 13, 20, 26, 31], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf92_high4 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_low5 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf92_high5 : Dual 32 := { den := 1, massCoeff := 3, terms := 5, row := tab [1, 2, 8, 13, 31], coeff := tab [1, 1, 1, 2, 1] }

def leaf92_low6 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [31], coeff := tab [1] }

def leaf92_high6 : Dual 32 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf92_low7 : Dual 32 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf92_high7 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_low8 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf92_high8 : Dual 32 := { den := 2, massCoeff := 3, terms := 7, row := tab [0, 1, 3, 13, 20, 26, 31], coeff := tab [2, 1, 1, 1, 1, 1, 1] }

def leaf92_low9 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf92_high9 : Dual 32 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf92_data : Leaf 32 := {
  den := 3152
  productCount := 46
  products := tab [⟨4, 36, 716⟩, ⟨4, 42, 460⟩, ⟨4, 45, 20⟩, ⟨5, 20, 76⟩, ⟨5, 22, 220⟩, ⟨7, 20, 632⟩, ⟨9, 14, 298⟩, ⟨10, 18, 614⟩, ⟨10, 27, 1232⟩, ⟨12, 30, 94⟩, ⟨13, 15, 28⟩, ⟨13, 19, 366⟩, ⟨13, 22, 256⟩, ⟨13, 27, 1608⟩, ⟨13, 35, 268⟩, ⟨14, 15, 280⟩, ⟨14, 22, 220⟩, ⟨14, 23, 76⟩, ⟨15, 15, 632⟩, ⟨15, 20, 200⟩, ⟨15, 22, 403⟩, ⟨15, 27, 972⟩, ⟨15, 33, 280⟩, ⟨15, 40, 280⟩, ⟨15, 44, 94⟩, ⟨16, 17, 228⟩, ⟨16, 22, 49⟩, ⟨16, 28, 1724⟩, ⟨17, 17, 862⟩, ⟨17, 27, 496⟩, ⟨17, 43, 1724⟩, ⟨17, 45, 228⟩, ⟨19, 20, 140⟩, ⟨20, 20, 38⟩, ⟨20, 45, 632⟩, ⟨22, 28, 959⟩, ⟨22, 30, 220⟩, ⟨22, 39, 122⟩, ⟨22, 43, 959⟩, ⟨22, 45, 49⟩, ⟨25, 25, 64⟩, ⟨25, 26, 76⟩, ⟨25, 33, 76⟩, ⟨25, 35, 140⟩, ⟨27, 27, 1744⟩, ⟨27, 45, 1724⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨11576, 2⟩, 157, leaf92_low0, leaf92_high0⟩, ⟨⟨9246, 5⟩, 685, leaf92_low1, leaf92_high1⟩, ⟨⟨9246, 0⟩, 307, leaf92_low2, leaf92_high2⟩, ⟨⟨2544, 3⟩, 766, leaf92_low3, leaf92_high3⟩, ⟨⟨3384, 6⟩, 188, leaf92_low4, leaf92_high4⟩, ⟨⟨7105, 5⟩, 187, leaf92_low5, leaf92_high5⟩, ⟨⟨13959, 6⟩, 393, leaf92_low6, leaf92_high6⟩, ⟨⟨4803, 2⟩, 327, leaf92_low7, leaf92_high7⟩, ⟨⟨12935, 6⟩, 41, leaf92_low8, leaf92_high8⟩, ⟨⟨5767, 6⟩, 101, leaf92_low9, leaf92_high9⟩] }

def tree92 : ProofTree 32 := .leaf leaf92_data

theorem checked92 : CheckTree leSystem80 graph tree92 := by decide +kernel

def tree80 : ProofTree 31 := .split normal80 beta80 tree81 tree92

theorem checked80 : CheckTree geSystem79 graph tree80 := ⟨checked81, checked92⟩

def leaf93_low0 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [25], coeff := tab [1] }

def leaf93_high0 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf93_low1 : Dual 31 := { den := 3, massCoeff := 0, terms := 8, row := tab [0, 1, 2, 13, 20, 22, 24, 26], coeff := tab [2, 1, 1, 1, 1, 1, 1, 1] }

def leaf93_high1 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf93_low2 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [22], coeff := tab [1] }

def leaf93_high2 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [29], coeff := tab [1] }

def leaf93_low3 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [1], coeff := tab [1] }

def leaf93_high3 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf93_low4 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_high4 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf93_low5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_high5 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf93_low6 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf93_high6 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [1], coeff := tab [1] }

def leaf93_low7 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [26], coeff := tab [1] }

def leaf93_high7 : Dual 31 := { den := 1, massCoeff := 1, terms := 1, row := tab [30], coeff := tab [1] }

def leaf93_low8 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf93_high8 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf93_low9 : Dual 31 := { den := 1, massCoeff := -1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf93_high9 : Dual 31 := { den := 1, massCoeff := 0, terms := 1, row := tab [22], coeff := tab [1] }

def leaf93_data : Leaf 31 := {
  den := 22282
  productCount := 63
  products := tab [⟨0, 27, 2591⟩, ⟨4, 15, 2590⟩, ⟨4, 36, 7269⟩, ⟨4, 42, 2592⟩, ⟨4, 44, 2591⟩, ⟨10, 20, 926⟩, ⟨10, 27, 5570⟩, ⟨10, 41, 1317⟩, ⟨11, 16, 2364⟩, ⟨11, 22, 4728⟩, ⟨11, 23, 3930⟩, ⟨11, 34, 2912⟩, ⟨11, 35, 720⟩, ⟨11, 42, 2364⟩, ⟨12, 30, 736⟩, ⟨12, 33, 926⟩, ⟨13, 35, 908⟩, ⟨13, 44, 1317⟩, ⟨14, 14, 4783⟩, ⟨14, 23, 1096⟩, ⟨14, 27, 2364⟩, ⟨14, 33, 2591⟩, ⟨14, 35, 3515⟩, ⟨14, 40, 6106⟩, ⟨15, 15, 1098⟩, ⟨15, 20, 1165⟩, ⟨15, 27, 2010⟩, ⟨15, 33, 493⟩, ⟨15, 40, 1096⟩, ⟨16, 20, 305⟩, ⟨16, 22, 189⟩, ⟨16, 28, 7574⟩, ⟨17, 17, 2916⟩, ⟨17, 39, 3150⟩, ⟨17, 43, 7574⟩, ⟨17, 44, 1922⟩, ⟨19, 20, 1353⟩, ⟨20, 35, 1956⟩, ⟨20, 37, 2144⟩, ⟨20, 40, 5026⟩, ⟨20, 41, 2110⟩, ⟨20, 42, 305⟩, ⟨20, 44, 996⟩, ⟨21, 22, 189⟩, ⟨22, 22, 3474⟩, ⟨22, 28, 189⟩, ⟨22, 39, 116⟩, ⟨22, 44, 1644⟩, ⟨25, 25, 3309⟩, ⟨25, 26, 926⟩, ⟨25, 30, 188⟩, ⟨25, 35, 4235⟩, ⟨26, 44, 1319⟩, ⟨27, 27, 2845⟩, ⟨27, 38, 7574⟩, ⟨27, 39, 2845⟩, ⟨27, 41, 1833⟩, ⟨30, 33, 603⟩, ⟨33, 34, 3632⟩, ⟨33, 40, 4235⟩, ⟨35, 40, 4235⟩, ⟨40, 40, 4235⟩, ⟨44, 44, 1597⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 10
  halves := tab [⟨⟨2544, 3⟩, 5083, leaf93_low0, leaf93_high0⟩, ⟨⟨3384, 6⟩, 2184, leaf93_low1, leaf93_high1⟩, ⟨⟨11576, 2⟩, 2059, leaf93_low2, leaf93_high2⟩, ⟨⟨2360, 6⟩, 2, leaf93_low3, leaf93_high3⟩, ⟨⟨9246, 5⟩, 2329, leaf93_low4, leaf93_high4⟩, ⟨⟨9247, 5⟩, 1458, leaf93_low5, leaf93_high5⟩, ⟨⟨13959, 6⟩, 547, leaf93_low6, leaf93_high6⟩, ⟨⟨7105, 5⟩, 5160, leaf93_low7, leaf93_high7⟩, ⟨⟨12935, 6⟩, 2325, leaf93_low8, leaf93_high8⟩, ⟨⟨4803, 2⟩, 1135, leaf93_low9, leaf93_high9⟩] }

def tree93 : ProofTree 31 := .leaf leaf93_data

theorem checked93 : CheckTree leSystem79 graph tree93 := by decide +kernel

def tree79 : ProofTree 30 := .split normal79 beta79 tree80 tree93

theorem checked79 : CheckTree geSystem78 graph tree79 := ⟨checked80, checked93⟩

def leaf94_low0 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [28], coeff := tab [1] }

def leaf94_high0 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [2], coeff := tab [1] }

def leaf94_low1 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [2], coeff := tab [1] }

def leaf94_high1 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [28], coeff := tab [1] }

def leaf94_low2 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [27], coeff := tab [1] }

def leaf94_high2 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [26], coeff := tab [1] }

def leaf94_low3 : Dual 30 := { den := 1, massCoeff := 0, terms := 1, row := tab [8], coeff := tab [1] }

def leaf94_high3 : Dual 30 := { den := 1, massCoeff := 1, terms := 1, row := tab [29], coeff := tab [1] }

def leaf94_data : Leaf 30 := {
  den := 16
  productCount := 16
  products := tab [⟨2, 17, 4⟩, ⟨8, 27, 2⟩, ⟨10, 27, 2⟩, ⟨11, 27, 2⟩, ⟨13, 27, 2⟩, ⟨16, 16, 14⟩, ⟨16, 22, 24⟩, ⟨16, 27, 18⟩, ⟨16, 43, 4⟩, ⟨18, 27, 2⟩, ⟨19, 27, 2⟩, ⟨20, 27, 2⟩, ⟨22, 22, 10⟩, ⟨22, 27, 6⟩, ⟨26, 27, 2⟩, ⟨27, 27, 4⟩]
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := 4
  halves := tab [⟨⟨13959, 3⟩, 2, leaf94_low0, leaf94_high0⟩, ⟨⟨2416, 3⟩, 5, leaf94_low1, leaf94_high1⟩, ⟨⟨9246, 5⟩, 4, leaf94_low2, leaf94_high2⟩, ⟨⟨4801, 1⟩, 5, leaf94_low3, leaf94_high3⟩] }

def tree94 : ProofTree 30 := .leaf leaf94_data

theorem checked94 : CheckTree leSystem78 graph tree94 := by decide +kernel

def tree78 : ProofTree 29 := .split normal78 beta78 tree79 tree94

theorem checked78 : CheckTree leSystem12 graph tree78 := ⟨checked79, checked94⟩

def tree12 : ProofTree 28 := .split normal12 beta12 tree13 tree78

theorem checked12 : CheckTree leSystem0 graph tree12 := ⟨checked13, checked78⟩

def tree0 : ProofTree 27 := .split normal0 beta0 tree1 tree12

theorem checked0 : CheckTree rootSystem graph tree0 := ⟨checked1, checked12⟩

def tree : ProofTree 27 := tree0

theorem checked : CheckTree rootSystem graph tree := checked0


end E128Session1a4f.Numeric.Shard007
