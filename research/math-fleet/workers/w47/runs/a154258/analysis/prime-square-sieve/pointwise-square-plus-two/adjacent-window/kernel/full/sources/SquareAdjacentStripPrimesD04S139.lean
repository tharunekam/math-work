import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD01S000
import SquareAdjacentStripPrimesD01S001
import SquareAdjacentStripPrimesD01S002
import SquareAdjacentStripPrimesD01S009
import SquareAdjacentStripPrimesD02S000
import SquareAdjacentStripPrimesD02S001
import SquareAdjacentStripPrimesD02S002
import SquareAdjacentStripPrimesD02S003
import SquareAdjacentStripPrimesD02S005
import SquareAdjacentStripPrimesD02S006
import SquareAdjacentStripPrimesD02S007
import SquareAdjacentStripPrimesD02S008
import SquareAdjacentStripPrimesD02S011
import SquareAdjacentStripPrimesD02S013
import SquareAdjacentStripPrimesD02S016
import SquareAdjacentStripPrimesD02S017
import SquareAdjacentStripPrimesD02S019
import SquareAdjacentStripPrimesD02S020
import SquareAdjacentStripPrimesD02S023
import SquareAdjacentStripPrimesD02S027
import SquareAdjacentStripPrimesD02S039
import SquareAdjacentStripPrimesD02S040
import SquareAdjacentStripPrimesD02S050
import SquareAdjacentStripPrimesD02S062
import SquareAdjacentStripPrimesD02S070
import SquareAdjacentStripPrimesD03S000
import SquareAdjacentStripPrimesD03S001
import SquareAdjacentStripPrimesD03S002
import SquareAdjacentStripPrimesD03S003
import SquareAdjacentStripPrimesD03S005
import SquareAdjacentStripPrimesD03S006
import SquareAdjacentStripPrimesD03S007
import SquareAdjacentStripPrimesD03S008
import SquareAdjacentStripPrimesD03S009
import SquareAdjacentStripPrimesD03S010
import SquareAdjacentStripPrimesD03S012
import SquareAdjacentStripPrimesD03S014
import SquareAdjacentStripPrimesD03S017
import SquareAdjacentStripPrimesD03S021
import SquareAdjacentStripPrimesD03S022
import SquareAdjacentStripPrimesD03S023
import SquareAdjacentStripPrimesD03S024
import SquareAdjacentStripPrimesD03S025
import SquareAdjacentStripPrimesD03S028
import SquareAdjacentStripPrimesD03S030
import SquareAdjacentStripPrimesD03S031
import SquareAdjacentStripPrimesD03S032
import SquareAdjacentStripPrimesD03S033
import SquareAdjacentStripPrimesD03S034
import SquareAdjacentStripPrimesD03S035
import SquareAdjacentStripPrimesD03S036
import SquareAdjacentStripPrimesD03S037
import SquareAdjacentStripPrimesD03S038
import SquareAdjacentStripPrimesD03S040
import SquareAdjacentStripPrimesD03S042
import SquareAdjacentStripPrimesD03S044
import SquareAdjacentStripPrimesD03S045
import SquareAdjacentStripPrimesD03S046
import SquareAdjacentStripPrimesD03S047
import SquareAdjacentStripPrimesD03S048
import SquareAdjacentStripPrimesD03S050
import SquareAdjacentStripPrimesD03S051
import SquareAdjacentStripPrimesD03S052
import SquareAdjacentStripPrimesD03S054
import SquareAdjacentStripPrimesD03S055
import SquareAdjacentStripPrimesD03S056
import SquareAdjacentStripPrimesD03S059
import SquareAdjacentStripPrimesD03S060
import SquareAdjacentStripPrimesD03S061
import SquareAdjacentStripPrimesD03S062
import SquareAdjacentStripPrimesD03S063
import SquareAdjacentStripPrimesD03S066
import SquareAdjacentStripPrimesD03S067
import SquareAdjacentStripPrimesD03S069
import SquareAdjacentStripPrimesD03S070
import SquareAdjacentStripPrimesD03S072
import SquareAdjacentStripPrimesD03S073
import SquareAdjacentStripPrimesD03S078
import SquareAdjacentStripPrimesD03S079
import SquareAdjacentStripPrimesD03S080
import SquareAdjacentStripPrimesD03S083
import SquareAdjacentStripPrimesD03S085
import SquareAdjacentStripPrimesD03S086
import SquareAdjacentStripPrimesD03S089
import SquareAdjacentStripPrimesD03S092
import SquareAdjacentStripPrimesD03S094
import SquareAdjacentStripPrimesD03S095
import SquareAdjacentStripPrimesD03S106
import SquareAdjacentStripPrimesD03S110
import SquareAdjacentStripPrimesD03S112
import SquareAdjacentStripPrimesD03S122
import SquareAdjacentStripPrimesD03S124
import SquareAdjacentStripPrimesD03S132
import SquareAdjacentStripPrimesD03S133
import SquareAdjacentStripPrimesD03S136
import SquareAdjacentStripPrimesD03S147
import SquareAdjacentStripPrimesD03S158
import SquareAdjacentStripPrimesD03S180

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p3978999636041 : Nat.Prime 3978999636041 :=
  certified 3978999636041 6 42 [2, 2, 2, 5, 11, 13, 17, 4513, 9067]
    ⟨p2, p2, p2, p5, p11, p13, p17, p4513, p9067⟩ (by decide +kernel)

theorem p3979135279541 : Nat.Prime 3979135279541 :=
  certified 3979135279541 3 42 [2, 2, 5, 9319, 21349583]
    ⟨p2, p2, p5, p9319, p21349583⟩ (by decide +kernel)

theorem p3979143258787 : Nat.Prime 3979143258787 :=
  certified 3979143258787 2 42 [2, 3, 3, 239, 924951943]
    ⟨p2, p3, p3, p239, p924951943⟩ (by decide +kernel)

theorem p3979334759867 : Nat.Prime 3979334759867 :=
  certified 3979334759867 2 42 [2, 53, 277, 317, 427529]
    ⟨p2, p53, p277, p317, p427529⟩ (by decide +kernel)

theorem p3979358697827 : Nat.Prime 3979358697827 :=
  certified 3979358697827 2 42 [2, 1989679348913]
    ⟨p2, p1989679348913⟩ (by decide +kernel)

theorem p3979502326717 : Nat.Prime 3979502326717 :=
  certified 3979502326717 2 42 [2, 2, 3, 7, 23, 883, 2332711]
    ⟨p2, p2, p3, p7, p23, p883, p2332711⟩ (by decide +kernel)

theorem p3979837472197 : Nat.Prime 3979837472197 :=
  certified 3979837472197 2 42 [2, 2, 3, 2129, 155778827]
    ⟨p2, p2, p3, p2129, p155778827⟩ (by decide +kernel)

theorem p3979861411657 : Nat.Prime 3979861411657 :=
  certified 3979861411657 5 42 [2, 2, 2, 3, 13, 277, 277, 166247]
    ⟨p2, p2, p2, p3, p13, p277, p277, p166247⟩ (by decide +kernel)

theorem p3979933230467 : Nat.Prime 3979933230467 :=
  certified 3979933230467 2 42 [2, 25339, 78533747]
    ⟨p2, p25339, p78533747⟩ (by decide +kernel)

theorem p3980076870149 : Nat.Prime 3980076870149 :=
  certified 3980076870149 2 42 [2, 2, 995019217537]
    ⟨p2, p2, p995019217537⟩ (by decide +kernel)

theorem p3980268393713 : Nat.Prime 3980268393713 :=
  certified 3980268393713 3 42 [2, 2, 2, 2, 13, 76733, 249383]
    ⟨p2, p2, p2, p2, p13, p76733, p249383⟩ (by decide +kernel)

theorem p3980316275141 : Nat.Prime 3980316275141 :=
  certified 3980316275141 2 42 [2, 2, 5, 4451, 44712607]
    ⟨p2, p2, p5, p4451, p44712607⟩ (by decide +kernel)

theorem p3980451941353 : Nat.Prime 3980451941353 :=
  certified 3980451941353 5 42 [2, 2, 2, 3, 3, 3, 3, 3, 2047557583]
    ⟨p2, p2, p2, p3, p3, p3, p3, p3, p2047557583⟩ (by decide +kernel)

theorem p3980459921701 : Nat.Prime 3980459921701 :=
  certified 3980459921701 2 42 [2, 2, 3, 5, 5, 13268199739]
    ⟨p2, p2, p3, p5, p5, p13268199739⟩ (by decide +kernel)

theorem p3980771164873 : Nat.Prime 3980771164873 :=
  certified 3980771164873 5 42 [2, 2, 2, 3, 3, 55288488401]
    ⟨p2, p2, p2, p3, p3, p55288488401⟩ (by decide +kernel)

theorem p3980906838169 : Nat.Prime 3980906838169 :=
  certified 3980906838169 11 42 [2, 2, 2, 3, 13, 29, 397, 1108253]
    ⟨p2, p2, p2, p3, p13, p29, p397, p1108253⟩ (by decide +kernel)

theorem p3980914819289 : Nat.Prime 3980914819289 :=
  certified 3980914819289 3 42 [2, 2, 2, 11, 47, 89, 1019, 10613]
    ⟨p2, p2, p2, p11, p47, p89, p1019, p10613⟩ (by decide +kernel)

theorem p3981106363363 : Nat.Prime 3981106363363 :=
  certified 3981106363363 3 42 [2, 3, 663517727227]
    ⟨p2, p3, p663517727227⟩ (by decide +kernel)

theorem p3981178193497 : Nat.Prime 3981178193497 :=
  certified 3981178193497 5 42 [2, 2, 2, 3, 7, 31, 16091, 47507]
    ⟨p2, p2, p2, p3, p7, p31, p16091, p47507⟩ (by decide +kernel)

theorem p3981265986713 : Nat.Prime 3981265986713 :=
  certified 3981265986713 13 42 [2, 2, 2, 7, 151, 6607, 71261]
    ⟨p2, p2, p2, p7, p151, p6607, p71261⟩ (by decide +kernel)

theorem p3981369741949 : Nat.Prime 3981369741949 :=
  certified 3981369741949 2 42 [2, 2, 3, 3, 19, 2003, 2905999]
    ⟨p2, p2, p3, p3, p19, p2003, p2905999⟩ (by decide +kernel)

theorem p3981433594513 : Nat.Prime 3981433594513 :=
  certified 3981433594513 5 42 [2, 2, 2, 2, 3, 11, 11, 685508539]
    ⟨p2, p2, p2, p2, p3, p11, p11, p685508539⟩ (by decide +kernel)

theorem p3981457538879 : Nat.Prime 3981457538879 :=
  certified 3981457538879 7 42 [2, 55547, 35838637]
    ⟨p2, p55547, p35838637⟩ (by decide +kernel)

theorem p3981704967239 : Nat.Prime 3981704967239 :=
  certified 3981704967239 17 42 [2, 167, 877, 13593241]
    ⟨p2, p167, p877, p13593241⟩ (by decide +kernel)

theorem p3981816711589 : Nat.Prime 3981816711589 :=
  certified 3981816711589 2 42 [2, 2, 3, 331818059299]
    ⟨p2, p2, p3, p331818059299⟩ (by decide +kernel)

theorem p3982128007727 : Nat.Prime 3982128007727 :=
  certified 3982128007727 5 42 [2, 11, 181005818533]
    ⟨p2, p11, p181005818533⟩ (by decide +kernel)

theorem p3982151953079 : Nat.Prime 3982151953079 :=
  certified 3982151953079 11 42 [2, 13, 17, 17, 139, 3812693]
    ⟨p2, p13, p17, p17, p139, p3812693⟩ (by decide +kernel)

theorem p3982183882679 : Nat.Prime 3982183882679 :=
  certified 3982183882679 7 42 [2, 267829, 7434191]
    ⟨p2, p267829, p7434191⟩ (by decide +kernel)

theorem p3982207829207 : Nat.Prime 3982207829207 :=
  certified 3982207829207 5 42 [2, 3851, 517035553]
    ⟨p2, p3851, p517035553⟩ (by decide +kernel)

theorem p3982662826913 : Nat.Prime 3982662826913 :=
  certified 3982662826913 6 42 [2, 2, 2, 2, 2, 7, 11, 17, 23, 29, 142547]
    ⟨p2, p2, p2, p2, p2, p7, p11, p17, p23, p29, p142547⟩ (by decide +kernel)

theorem p3982774584713 : Nat.Prime 3982774584713 :=
  certified 3982774584713 3 42 [2, 2, 2, 7, 11, 12959, 498923]
    ⟨p2, p2, p2, p7, p11, p12959, p498923⟩ (by decide +kernel)

theorem p3982854412637 : Nat.Prime 3982854412637 :=
  certified 3982854412637 2 42 [2, 2, 11, 219091, 413159]
    ⟨p2, p2, p11, p219091, p413159⟩ (by decide +kernel)

theorem p3982870378349 : Nat.Prime 3982870378349 :=
  certified 3982870378349 2 42 [2, 2, 17, 3343, 17520677]
    ⟨p2, p2, p17, p3343, p17520677⟩ (by decide +kernel)

theorem p3983548949687 : Nat.Prime 3983548949687 :=
  certified 3983548949687 5 42 [2, 853, 2335022831]
    ⟨p2, p853, p2335022831⟩ (by decide +kernel)

theorem p3983764507949 : Nat.Prime 3983764507949 :=
  certified 3983764507949 2 42 [2, 2, 995941126987]
    ⟨p2, p2, p995941126987⟩ (by decide +kernel)

theorem p3983804426801 : Nat.Prime 3983804426801 :=
  certified 3983804426801 3 42 [2, 2, 2, 2, 5, 5, 11, 19, 191, 347, 719]
    ⟨p2, p2, p2, p2, p5, p5, p11, p19, p191, p347, p719⟩ (by decide +kernel)

theorem p3983900232817 : Nat.Prime 3983900232817 :=
  certified 3983900232817 10 42 [2, 2, 2, 2, 3, 3, 7, 7, 31, 73, 249497]
    ⟨p2, p2, p2, p2, p3, p3, p7, p7, p31, p73, p249497⟩ (by decide +kernel)

theorem p3983924184451 : Nat.Prime 3983924184451 :=
  certified 3983924184451 3 42 [2, 3, 5, 5, 7, 47, 80727947]
    ⟨p2, p3, p5, p5, p7, p47, p80727947⟩ (by decide +kernel)

theorem p3983972088113 : Nat.Prime 3983972088113 :=
  certified 3983972088113 3 42 [2, 2, 2, 2, 23, 43391, 249499]
    ⟨p2, p2, p2, p2, p23, p43391, p249499⟩ (by decide +kernel)

theorem p3984067896167 : Nat.Prime 3984067896167 :=
  certified 3984067896167 5 42 [2, 157, 12688114319]
    ⟨p2, p157, p12688114319⟩ (by decide +kernel)

theorem p3984363311567 : Nat.Prime 3984363311567 :=
  certified 3984363311567 5 42 [2, 11, 419, 1021, 423347]
    ⟨p2, p11, p419, p1021, p423347⟩ (by decide +kernel)

theorem p3984698661233 : Nat.Prime 3984698661233 :=
  certified 3984698661233 3 42 [2, 2, 2, 2, 17, 58711, 249521]
    ⟨p2, p2, p2, p2, p17, p58711, p249521⟩ (by decide +kernel)

theorem p3984842386771 : Nat.Prime 3984842386771 :=
  certified 3984842386771 3 42 [2, 3, 5, 7, 18975439937]
    ⟨p2, p3, p5, p7, p18975439937⟩ (by decide +kernel)

theorem p3984882310921 : Nat.Prime 3984882310921 :=
  certified 3984882310921 11 42 [2, 2, 2, 3, 5, 7, 66541, 71293]
    ⟨p2, p2, p2, p3, p5, p7, p66541, p71293⟩ (by decide +kernel)

theorem p3984930220429 : Nat.Prime 3984930220429 :=
  certified 3984930220429 6 42 [2, 2, 3, 3, 3, 3, 3, 373, 10991213]
    ⟨p2, p2, p3, p3, p3, p3, p3, p373, p10991213⟩ (by decide +kernel)

theorem p3985201712021 : Nat.Prime 3985201712021 :=
  certified 3985201712021 11 42 [2, 2, 5, 2957, 67385893]
    ⟨p2, p2, p5, p2957, p67385893⟩ (by decide +kernel)

theorem p3985217682581 : Nat.Prime 3985217682581 :=
  certified 3985217682581 3 42 [2, 2, 5, 199260884129]
    ⟨p2, p2, p5, p199260884129⟩ (by decide +kernel)

theorem p3985225667639 : Nat.Prime 3985225667639 :=
  certified 3985225667639 13 42 [2, 31, 67, 959370647]
    ⟨p2, p31, p67, p959370647⟩ (by decide +kernel)

theorem p3985297534871 : Nat.Prime 3985297534871 :=
  certified 3985297534871 7 42 [2, 5, 398529753487]
    ⟨p2, p5, p398529753487⟩ (by decide +kernel)

theorem p3985385373623 : Nat.Prime 3985385373623 :=
  certified 3985385373623 5 42 [2, 37, 207443, 259621]
    ⟨p2, p37, p207443, p259621⟩ (by decide +kernel)

theorem p3985656880867 : Nat.Prime 3985656880867 :=
  certified 3985656880867 2 42 [2, 3, 131, 883, 5742707]
    ⟨p2, p3, p131, p883, p5742707⟩ (by decide +kernel)

theorem p3985680837877 : Nat.Prime 3985680837877 :=
  certified 3985680837877 2 42 [2, 2, 3, 23, 199, 72567199]
    ⟨p2, p2, p3, p23, p199, p72567199⟩ (by decide +kernel)

theorem p3985848538669 : Nat.Prime 3985848538669 :=
  certified 3985848538669 2 42 [2, 2, 3, 3, 24443, 4529641]
    ⟨p2, p2, p3, p3, p24443, p4529641⟩ (by decide +kernel)

theorem p3986040201037 : Nat.Prime 3986040201037 :=
  certified 3986040201037 2 42 [2, 2, 3, 332170016753]
    ⟨p2, p2, p3, p332170016753⟩ (by decide +kernel)

theorem p3986183950823 : Nat.Prime 3986183950823 :=
  certified 3986183950823 5 42 [2, 193, 1429, 7226663]
    ⟨p2, p193, p1429, p7226663⟩ (by decide +kernel)

theorem p3986303744309 : Nat.Prime 3986303744309 :=
  certified 3986303744309 2 42 [2, 2, 541, 757, 2433421]
    ⟨p2, p2, p541, p757, p2433421⟩ (by decide +kernel)

theorem p3986343675869 : Nat.Prime 3986343675869 :=
  certified 3986343675869 2 42 [2, 2, 67, 1429, 10408969]
    ⟨p2, p2, p67, p1429, p10408969⟩ (by decide +kernel)

theorem p3986567295827 : Nat.Prime 3986567295827 :=
  certified 3986567295827 2 42 [2, 17, 23, 4457, 1143799]
    ⟨p2, p17, p23, p4457, p1143799⟩ (by decide +kernel)

theorem p3986878777417 : Nat.Prime 3986878777417 :=
  certified 3986878777417 5 42 [2, 2, 2, 3, 3, 55373316353]
    ⟨p2, p2, p2, p3, p3, p55373316353⟩ (by decide +kernel)

theorem p3987014555981 : Nat.Prime 3987014555981 :=
  certified 3987014555981 10 42 [2, 2, 5, 67, 2975383997]
    ⟨p2, p2, p5, p67, p2975383997⟩ (by decide +kernel)

theorem p3987046504073 : Nat.Prime 3987046504073 :=
  certified 3987046504073 3 42 [2, 2, 2, 499189, 998381]
    ⟨p2, p2, p2, p499189, p998381⟩ (by decide +kernel)

theorem p3987182284609 : Nat.Prime 3987182284609 :=
  certified 3987182284609 7 42 [2, 2, 2, 2, 2, 2, 3, 229, 90683731]
    ⟨p2, p2, p2, p2, p2, p2, p3, p229, p90683731⟩ (by decide +kernel)

theorem p3987477815687 : Nat.Prime 3987477815687 :=
  certified 3987477815687 5 42 [2, 23, 86684300341]
    ⟨p2, p23, p86684300341⟩ (by decide +kernel)

theorem p3987621590423 : Nat.Prime 3987621590423 :=
  certified 3987621590423 5 42 [2, 229, 547, 3467, 4591]
    ⟨p2, p229, p547, p3467, p4591⟩ (by decide +kernel)

theorem p3987757381957 : Nat.Prime 3987757381957 :=
  certified 3987757381957 2 42 [2, 2, 3, 101, 563, 5844101]
    ⟨p2, p2, p3, p101, p563, p5844101⟩ (by decide +kernel)

theorem p3987805308581 : Nat.Prime 3987805308581 :=
  certified 3987805308581 2 42 [2, 2, 5, 89, 2240340061]
    ⟨p2, p2, p5, p89, p2240340061⟩ (by decide +kernel)

theorem p3988020981821 : Nat.Prime 3988020981821 :=
  certified 3988020981821 3 42 [2, 2, 5, 37, 277, 19455659]
    ⟨p2, p2, p5, p37, p277, p19455659⟩ (by decide +kernel)

theorem p3988356485381 : Nat.Prime 3988356485381 :=
  certified 3988356485381 2 42 [2, 2, 5, 199417824269]
    ⟨p2, p2, p5, p199417824269⟩ (by decide +kernel)

theorem p3988699991867 : Nat.Prime 3988699991867 :=
  certified 3988699991867 2 42 [2, 5573, 357859321]
    ⟨p2, p5573, p357859321⟩ (by decide +kernel)

theorem p3988859767349 : Nat.Prime 3988859767349 :=
  certified 3988859767349 2 42 [2, 2, 17, 17, 17, 43, 4720343]
    ⟨p2, p2, p17, p17, p17, p43, p4720343⟩ (by decide +kernel)

theorem p3988931667307 : Nat.Prime 3988931667307 :=
  certified 3988931667307 2 42 [2, 3, 23, 197, 146727421]
    ⟨p2, p3, p23, p197, p146727421⟩ (by decide +kernel)

theorem p3988979601041 : Nat.Prime 3988979601041 :=
  certified 3988979601041 6 42 [2, 2, 2, 2, 5, 7, 7, 1019, 998623]
    ⟨p2, p2, p2, p2, p5, p7, p7, p1019, p998623⟩ (by decide +kernel)

theorem p3989179327409 : Nat.Prime 3989179327409 :=
  certified 3989179327409 3 42 [2, 2, 2, 2, 11, 90787, 249659]
    ⟨p2, p2, p2, p2, p11, p90787, p249659⟩ (by decide +kernel)

theorem p3989251230499 : Nat.Prime 3989251230499 :=
  certified 3989251230499 2 42 [2, 3, 3, 3, 73875022787]
    ⟨p2, p3, p3, p3, p73875022787⟩ (by decide +kernel)

theorem p3989363080751 : Nat.Prime 3989363080751 :=
  certified 3989363080751 11 42 [2, 5, 5, 5, 15957452323]
    ⟨p2, p5, p5, p5, p15957452323⟩ (by decide +kernel)

theorem p3989682661339 : Nat.Prime 3989682661339 :=
  certified 3989682661339 3 42 [2, 3, 3, 3, 3, 3, 3, 11, 11, 53, 426697]
    ⟨p2, p3, p3, p3, p3, p3, p3, p11, p11, p53, p426697⟩ (by decide +kernel)

theorem p3990162056281 : Nat.Prime 3990162056281 :=
  certified 3990162056281 13 42 [2, 2, 2, 3, 5, 151, 673, 327203]
    ⟨p2, p2, p2, p3, p5, p151, p673, p327203⟩ (by decide +kernel)

theorem p3990369803269 : Nat.Prime 3990369803269 :=
  certified 3990369803269 6 42 [2, 2, 3, 757, 439274527]
    ⟨p2, p2, p3, p757, p439274527⟩ (by decide +kernel)

theorem p3990737368481 : Nat.Prime 3990737368481 :=
  certified 3990737368481 3 42 [2, 2, 2, 2, 2, 5, 24971, 998843]
    ⟨p2, p2, p2, p2, p2, p5, p24971, p998843⟩ (by decide +kernel)

theorem p3990777322237 : Nat.Prime 3990777322237 :=
  certified 3990777322237 2 42 [2, 2, 3, 332564776853]
    ⟨p2, p2, p3, p332564776853⟩ (by decide +kernel)

theorem p3990833257847 : Nat.Prime 3990833257847 :=
  certified 3990833257847 5 42 [2, 9623, 207359101]
    ⟨p2, p9623, p207359101⟩ (by decide +kernel)

theorem p3991088968439 : Nat.Prime 3991088968439 :=
  certified 3991088968439 19 42 [2, 11, 13, 263, 53060291]
    ⟨p2, p11, p13, p263, p53060291⟩ (by decide +kernel)

theorem p3991096959361 : Nat.Prime 3991096959361 :=
  certified 3991096959361 11 42 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 2081, 142699]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p5, p7, p2081, p142699⟩ (by decide +kernel)

theorem p3991336695887 : Nat.Prime 3991336695887 :=
  certified 3991336695887 7 42 [2, 23, 86768189041]
    ⟨p2, p23, p86768189041⟩ (by decide +kernel)

theorem p3991376652647 : Nat.Prime 3991376652647 :=
  certified 3991376652647 5 42 [2, 73, 131, 208688521]
    ⟨p2, p73, p131, p208688521⟩ (by decide +kernel)

theorem p3991408618189 : Nat.Prime 3991408618189 :=
  certified 3991408618189 2 42 [2, 2, 3, 5113, 65053273]
    ⟨p2, p2, p3, p5113, p65053273⟩ (by decide +kernel)

theorem p3991552464743 : Nat.Prime 3991552464743 :=
  certified 3991552464743 5 42 [2, 47, 563, 75423311]
    ⟨p2, p47, p563, p75423311⟩ (by decide +kernel)

theorem p3991616397407 : Nat.Prime 3991616397407 :=
  certified 3991616397407 7 42 [2, 11, 181437108973]
    ⟨p2, p11, p181437108973⟩ (by decide +kernel)

theorem p3991688322233 : Nat.Prime 3991688322233 :=
  certified 3991688322233 3 42 [2, 2, 2, 13, 13, 23, 257, 499481]
    ⟨p2, p2, p2, p13, p13, p23, p257, p499481⟩ (by decide +kernel)

theorem p3992095908467 : Nat.Prime 3992095908467 :=
  certified 3992095908467 2 42 [2, 479, 1213, 3435379]
    ⟨p2, p479, p1213, p3435379⟩ (by decide +kernel)

theorem p3992199806389 : Nat.Prime 3992199806389 :=
  certified 3992199806389 2 42 [2, 2, 3, 332683317199]
    ⟨p2, p2, p3, p332683317199⟩ (by decide +kernel)

theorem p3992431583353 : Nat.Prime 3992431583353 :=
  certified 3992431583353 7 42 [2, 2, 2, 3, 31, 5366171483]
    ⟨p2, p2, p2, p3, p31, p5366171483⟩ (by decide +kernel)

theorem p3992439575857 : Nat.Prime 3992439575857 :=
  certified 3992439575857 5 42 [2, 2, 2, 2, 3, 249763, 333019]
    ⟨p2, p2, p2, p2, p3, p249763, p333019⟩ (by decide +kernel)

theorem p3992535485663 : Nat.Prime 3992535485663 :=
  certified 3992535485663 5 42 [2, 97, 44533, 462131]
    ⟨p2, p97, p44533, p462131⟩ (by decide +kernel)

theorem p3992887160653 : Nat.Prime 3992887160653 :=
  certified 3992887160653 5 42 [2, 2, 3, 13, 67, 107, 167, 21379]
    ⟨p2, p2, p3, p13, p67, p107, p167, p21379⟩ (by decide +kernel)

theorem p3993031038047 : Nat.Prime 3993031038047 :=
  certified 3993031038047 5 42 [2, 491, 4066223053]
    ⟨p2, p491, p4066223053⟩ (by decide +kernel)

theorem p3993158927519 : Nat.Prime 3993158927519 :=
  certified 3993158927519 11 42 [2, 577, 12829, 269723]
    ⟨p2, p577, p12829, p269723⟩ (by decide +kernel)

theorem p3993278825759 : Nat.Prime 3993278825759 :=
  certified 3993278825759 11 42 [2, 59, 829, 40821889]
    ⟨p2, p59, p829, p40821889⟩ (by decide +kernel)

theorem p3993326785541 : Nat.Prime 3993326785541 :=
  certified 3993326785541 2 42 [2, 2, 5, 17, 43, 2819, 96893]
    ⟨p2, p2, p5, p17, p43, p2819, p96893⟩ (by decide +kernel)

theorem p3993366752059 : Nat.Prime 3993366752059 :=
  certified 3993366752059 2 42 [2, 3, 25801, 25795943]
    ⟨p2, p3, p25801, p25795943⟩ (by decide +kernel)

theorem p3993374745427 : Nat.Prime 3993374745427 :=
  certified 3993374745427 2 42 [2, 3, 11, 38053, 1590037]
    ⟨p2, p3, p11, p38053, p1590037⟩ (by decide +kernel)

theorem p3993398725747 : Nat.Prime 3993398725747 :=
  certified 3993398725747 2 42 [2, 3, 277, 367, 6547049]
    ⟨p2, p3, p277, p367, p6547049⟩ (by decide +kernel)

theorem p3993518627639 : Nat.Prime 3993518627639 :=
  certified 3993518627639 7 42 [2, 1996759313819]
    ⟨p2, p1996759313819⟩ (by decide +kernel)

theorem p3993590569607 : Nat.Prime 3993590569607 :=
  certified 3993590569607 7 42 [2, 11, 541, 335539453]
    ⟨p2, p11, p541, p335539453⟩ (by decide +kernel)

theorem p3993654518549 : Nat.Prime 3993654518549 :=
  certified 3993654518549 2 42 [2, 2, 998413629637]
    ⟨p2, p2, p998413629637⟩ (by decide +kernel)

theorem p3993710473657 : Nat.Prime 3993710473657 :=
  certified 3993710473657 10 42 [2, 2, 2, 3, 3, 3, 3, 29, 212521843]
    ⟨p2, p2, p2, p3, p3, p3, p3, p29, p212521843⟩ (by decide +kernel)

theorem p3993774424223 : Nat.Prime 3993774424223 :=
  certified 3993774424223 5 42 [2, 11, 443, 409786007]
    ⟨p2, p11, p443, p409786007⟩ (by decide +kernel)

theorem p3993990258931 : Nat.Prime 3993990258931 :=
  certified 3993990258931 7 42 [2, 3, 5, 7, 139, 136827347]
    ⟨p2, p3, p5, p7, p139, p136827347⟩ (by decide +kernel)

theorem p3994070199193 : Nat.Prime 3994070199193 :=
  certified 3994070199193 5 42 [2, 2, 2, 3, 3, 3, 3, 6163688579]
    ⟨p2, p2, p2, p3, p3, p3, p3, p6163688579⟩ (by decide +kernel)

theorem p3994110169541 : Nat.Prime 3994110169541 :=
  certified 3994110169541 2 42 [2, 2, 5, 67, 379, 7864589]
    ⟨p2, p2, p5, p67, p379, p7864589⟩ (by decide +kernel)

theorem p3994134151919 : Nat.Prime 3994134151919 :=
  certified 3994134151919 7 42 [2, 227, 8797652317]
    ⟨p2, p227, p8797652317⟩ (by decide +kernel)

theorem p3994166128661 : Nat.Prime 3994166128661 :=
  certified 3994166128661 2 42 [2, 2, 5, 10979, 18190027]
    ⟨p2, p2, p5, p10979, p18190027⟩ (by decide +kernel)

theorem p3994278047717 : Nat.Prime 3994278047717 :=
  certified 3994278047717 2 42 [2, 2, 11, 90779046539]
    ⟨p2, p2, p11, p90779046539⟩ (by decide +kernel)

theorem p3994565846693 : Nat.Prime 3994565846693 :=
  certified 3994565846693 2 42 [2, 2, 97861, 10204693]
    ⟨p2, p2, p97861, p10204693⟩ (by decide +kernel)

theorem p3994789697713 : Nat.Prime 3994789697713 :=
  certified 3994789697713 10 42 [2, 2, 2, 2, 3, 3, 11, 73, 109, 151, 2099]
    ⟨p2, p2, p2, p2, p3, p3, p11, p73, p109, p151, p2099⟩ (by decide +kernel)

theorem p3994909620521 : Nat.Prime 3994909620521 :=
  certified 3994909620521 3 42 [2, 2, 2, 5, 7, 13, 17, 17, 19, 199873]
    ⟨p2, p2, p2, p5, p7, p13, p17, p17, p19, p199873⟩ (by decide +kernel)

theorem p3995309375927 : Nat.Prime 3995309375927 :=
  certified 3995309375927 5 42 [2, 11, 181604971633]
    ⟨p2, p11, p181604971633⟩ (by decide +kernel)

theorem p3995773117079 : Nat.Prime 3995773117079 :=
  certified 3995773117079 7 42 [2, 1997886558539]
    ⟨p2, p1997886558539⟩ (by decide +kernel)

theorem p3995965017911 : Nat.Prime 3995965017911 :=
  certified 3995965017911 11 42 [2, 5, 38833, 10290127]
    ⟨p2, p5, p38833, p10290127⟩ (by decide +kernel)

theorem p3996172911839 : Nat.Prime 3996172911839 :=
  certified 3996172911839 11 42 [2, 17, 84011, 1399037]
    ⟨p2, p17, p84011, p1399037⟩ (by decide +kernel)

theorem p3996988566983 : Nat.Prime 3996988566983 :=
  certified 3996988566983 5 42 [2, 2137, 935186843]
    ⟨p2, p2137, p935186843⟩ (by decide +kernel)

theorem p3997356436877 : Nat.Prime 3997356436877 :=
  certified 3997356436877 2 42 [2, 2, 11, 271, 14821, 22619]
    ⟨p2, p2, p11, p271, p14821, p22619⟩ (by decide +kernel)

theorem p3997452405767 : Nat.Prime 3997452405767 :=
  certified 3997452405767 5 42 [2, 1998726202883]
    ⟨p2, p1998726202883⟩ (by decide +kernel)

theorem p3997884279787 : Nat.Prime 3997884279787 :=
  certified 3997884279787 19 42 [2, 3, 19, 163, 215148223]
    ⟨p2, p3, p19, p163, p215148223⟩ (by decide +kernel)

theorem p3998044238953 : Nat.Prime 3998044238953 :=
  certified 3998044238953 13 42 [2, 2, 2, 3, 166627, 999749]
    ⟨p2, p2, p2, p3, p166627, p999749⟩ (by decide +kernel)

theorem p3998148214367 : Nat.Prime 3998148214367 :=
  certified 3998148214367 5 42 [2, 9227, 216654829]
    ⟨p2, p9227, p216654829⟩ (by decide +kernel)

theorem p3998196203231 : Nat.Prime 3998196203231 :=
  certified 3998196203231 23 42 [2, 5, 328901, 1215623]
    ⟨p2, p5, p328901, p1215623⟩ (by decide +kernel)

theorem p3998668110881 : Nat.Prime 3998668110881 :=
  certified 3998668110881 3 42 [2, 2, 2, 2, 2, 5, 124979, 199967]
    ⟨p2, p2, p2, p2, p2, p5, p124979, p199967⟩ (by decide +kernel)

theorem p3998724101539 : Nat.Prime 3998724101539 :=
  certified 3998724101539 2 42 [2, 3, 101, 6598554623]
    ⟨p2, p3, p101, p6598554623⟩ (by decide +kernel)

theorem p3998884077833 : Nat.Prime 3998884077833 :=
  certified 3998884077833 3 42 [2, 2, 2, 7, 29, 17239, 142837]
    ⟨p2, p2, p2, p7, p29, p17239, p142837⟩ (by decide +kernel)

theorem p3998932071269 : Nat.Prime 3998932071269 :=
  certified 3998932071269 2 42 [2, 2, 999733017817]
    ⟨p2, p2, p999733017817⟩ (by decide +kernel)

theorem p3999276029717 : Nat.Prime 3999276029717 :=
  certified 3999276029717 2 42 [2, 2, 11, 523, 173790893]
    ⟨p2, p2, p11, p523, p173790893⟩ (by decide +kernel)

theorem p3999412021421 : Nat.Prime 3999412021421 :=
  certified 3999412021421 2 42 [2, 2, 5, 6569, 30441559]
    ⟨p2, p2, p5, p6569, p30441559⟩ (by decide +kernel)

theorem p3999876000959 : Nat.Prime 3999876000959 :=
  certified 3999876000959 11 42 [2, 710531, 2814709]
    ⟨p2, p710531, p2814709⟩ (by decide +kernel)

theorem p3999972000029 : Nat.Prime 3999972000029 :=
  certified 3999972000029 2 42 [2, 2, 35449, 28209343]
    ⟨p2, p2, p35449, p28209343⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
