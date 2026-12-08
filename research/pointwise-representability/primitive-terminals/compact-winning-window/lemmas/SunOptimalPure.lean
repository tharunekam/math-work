module
prelude
public import lemmas.SunOptimalPureRules0
public import lemmas.SunOptimalPureRules1
public import lemmas.SunOptimalPureRules2
public import lemmas.SunOptimalPureRules3
public import lemmas.SunOptimalPureBlocks0
public import lemmas.SunOptimalPureBlocks1
public import lemmas.SunOptimalPureBlocks2

@[expose] public section

namespace SunOptimalPure
open SunOptimalWindow
set_option maxRecDepth 10000
private theorem checkedRules : certified 1 1 params 73 := by
  rintro ⟨i,hi⟩
  match i with
  | 0 => exact ⟨_, rule0, by change 3 = modulusAt params 0; decide +kernel, by change 2 = residueAt params 0; decide +kernel⟩
  | 1 => exact ⟨_, rule1, by change 7 = modulusAt params 1; decide +kernel, by change 0 = residueAt params 1; decide +kernel⟩
  | 2 => exact ⟨_, rule2, by change 11 = modulusAt params 2; decide +kernel, by change 0 = residueAt params 2; decide +kernel⟩
  | 3 => exact ⟨_, rule3, by change 21 = modulusAt params 3; decide +kernel, by change 6 = residueAt params 3; decide +kernel⟩
  | 4 => exact ⟨_, rule4, by change 21 = modulusAt params 4; decide +kernel, by change 15 = residueAt params 4; decide +kernel⟩
  | 5 => exact ⟨_, rule5, by change 21 = modulusAt params 5; decide +kernel, by change 3 = residueAt params 5; decide +kernel⟩
  | 6 => exact ⟨_, rule6, by change 19 = modulusAt params 6; decide +kernel, by change 0 = residueAt params 6; decide +kernel⟩
  | 7 => exact ⟨_, rule7, by change 23 = modulusAt params 7; decide +kernel, by change 0 = residueAt params 7; decide +kernel⟩
  | 8 => exact ⟨_, rule8, by change 33 = modulusAt params 8; decide +kernel, by change 24 = residueAt params 8; decide +kernel⟩
  | 9 => exact ⟨_, rule9, by change 33 = modulusAt params 9; decide +kernel, by change 15 = residueAt params 9; decide +kernel⟩
  | 10 => exact ⟨_, rule10, by change 33 = modulusAt params 10; decide +kernel, by change 3 = residueAt params 10; decide +kernel⟩
  | 11 => exact ⟨_, rule11, by change 33 = modulusAt params 11; decide +kernel, by change 30 = residueAt params 11; decide +kernel⟩
  | 12 => exact ⟨_, rule12, by change 33 = modulusAt params 12; decide +kernel, by change 21 = residueAt params 12; decide +kernel⟩
  | 13 => exact ⟨_, rule13, by change 93 = modulusAt params 13; decide +kernel, by change 0 = residueAt params 13; decide +kernel⟩
  | 14 => exact ⟨_, rule14, by change 57 = modulusAt params 14; decide +kernel, by change 18 = residueAt params 14; decide +kernel⟩
  | 15 => exact ⟨_, rule15, by change 57 = modulusAt params 15; decide +kernel, by change 48 = residueAt params 15; decide +kernel⟩
  | 16 => exact ⟨_, rule16, by change 31 = modulusAt params 16; decide +kernel, by change 11 = residueAt params 16; decide +kernel⟩
  | 17 => exact ⟨_, rule17, by change 57 = modulusAt params 17; decide +kernel, by change 42 = residueAt params 17; decide +kernel⟩
  | 18 => exact ⟨_, rule18, by change 57 = modulusAt params 18; decide +kernel, by change 15 = residueAt params 18; decide +kernel⟩
  | 19 => exact ⟨_, rule19, by change 69 = modulusAt params 19; decide +kernel, by change 12 = residueAt params 19; decide +kernel⟩
  | 20 => exact ⟨_, rule20, by change 93 = modulusAt params 20; decide +kernel, by change 12 = residueAt params 20; decide +kernel⟩
  | 21 => exact ⟨_, rule21, by change 133 = modulusAt params 21; decide +kernel, by change 33 = residueAt params 21; decide +kernel⟩
  | 22 => exact ⟨_, rule22, by change 57 = modulusAt params 22; decide +kernel, by change 6 = residueAt params 22; decide +kernel⟩
  | 23 => exact ⟨_, rule23, by change 31 = modulusAt params 23; decide +kernel, by change 29 = residueAt params 23; decide +kernel⟩
  | 24 => exact ⟨_, rule24, by change 31 = modulusAt params 24; decide +kernel, by change 1 = residueAt params 24; decide +kernel⟩
  | 25 => exact ⟨_, rule25, by change 217 = modulusAt params 25; decide +kernel, by change 31 = residueAt params 25; decide +kernel⟩
  | 26 => exact ⟨_, rule26, by change 217 = modulusAt params 26; decide +kernel, by change 142 = residueAt params 26; decide +kernel⟩
  | 27 => exact ⟨_, rule27, by change 217 = modulusAt params 27; decide +kernel, by change 212 = residueAt params 27; decide +kernel⟩
  | 28 => exact ⟨_, rule28, by change 133 = modulusAt params 28; decide +kernel, by change 74 = residueAt params 28; decide +kernel⟩
  | 29 => exact ⟨_, rule29, by change 217 = modulusAt params 29; decide +kernel, by change 124 = residueAt params 29; decide +kernel⟩
  | 30 => exact ⟨_, rule30, by change 217 = modulusAt params 30; decide +kernel, by change 62 = residueAt params 30; decide +kernel⟩
  | 31 => exact ⟨_, rule31, by change 217 = modulusAt params 31; decide +kernel, by change 200 = residueAt params 31; decide +kernel⟩
  | 32 => exact ⟨_, rule32, by change 93 = modulusAt params 32; decide +kernel, by change 36 = residueAt params 32; decide +kernel⟩
  | 33 => exact ⟨_, rule33, by change 93 = modulusAt params 33; decide +kernel, by change 84 = residueAt params 33; decide +kernel⟩
  | 34 => exact ⟨_, rule34, by change 93 = modulusAt params 34; decide +kernel, by change 81 = residueAt params 34; decide +kernel⟩
  | 35 => exact ⟨_, rule35, by change 93 = modulusAt params 35; decide +kernel, by change 30 = residueAt params 35; decide +kernel⟩
  | 36 => exact ⟨_, rule36, by change 93 = modulusAt params 36; decide +kernel, by change 57 = residueAt params 36; decide +kernel⟩
  | 37 => exact ⟨_, rule37, by change 93 = modulusAt params 37; decide +kernel, by change 24 = residueAt params 37; decide +kernel⟩
  | 38 => exact ⟨_, rule38, by change 133 = modulusAt params 38; decide +kernel, by change 29 = residueAt params 38; decide +kernel⟩
  | 39 => exact ⟨_, rule39, by change 399 = modulusAt params 39; decide +kernel, by change 144 = residueAt params 39; decide +kernel⟩
  | 40 => exact ⟨_, rule40, by change 69 = modulusAt params 40; decide +kernel, by change 3 = residueAt params 40; decide +kernel⟩
  | 41 => exact ⟨_, rule41, by change 217 = modulusAt params 41; decide +kernel, by change 158 = residueAt params 41; decide +kernel⟩
  | 42 => exact ⟨_, rule42, by change 217 = modulusAt params 42; decide +kernel, by change 130 = residueAt params 42; decide +kernel⟩
  | 43 => exact ⟨_, rule43, by change 217 = modulusAt params 43; decide +kernel, by change 169 = residueAt params 43; decide +kernel⟩
  | 44 => exact ⟨_, rule44, by change 217 = modulusAt params 44; decide +kernel, by change 54 = residueAt params 44; decide +kernel⟩
  | 45 => exact ⟨_, rule45, by change 217 = modulusAt params 45; decide +kernel, by change 186 = residueAt params 45; decide +kernel⟩
  | 46 => exact ⟨_, rule46, by change 217 = modulusAt params 46; decide +kernel, by change 72 = residueAt params 46; decide +kernel⟩
  | 47 => exact ⟨_, rule47, by change 217 = modulusAt params 47; decide +kernel, by change 38 = residueAt params 47; decide +kernel⟩
  | 48 => exact ⟨_, rule48, by change 217 = modulusAt params 48; decide +kernel, by change 85 = residueAt params 48; decide +kernel⟩
  | 49 => exact ⟨_, rule49, by change 217 = modulusAt params 49; decide +kernel, by change 34 = residueAt params 49; decide +kernel⟩
  | 50 => exact ⟨_, rule50, by change 217 = modulusAt params 50; decide +kernel, by change 110 = residueAt params 50; decide +kernel⟩
  | 51 => exact ⟨_, rule51, by change 217 = modulusAt params 51; decide +kernel, by change 174 = residueAt params 51; decide +kernel⟩
  | 52 => exact ⟨_, rule52, by change 217 = modulusAt params 52; decide +kernel, by change 167 = residueAt params 52; decide +kernel⟩
  | 53 => exact ⟨_, rule53, by change 217 = modulusAt params 53; decide +kernel, by change 46 = residueAt params 53; decide +kernel⟩
  | 54 => exact ⟨_, rule54, by change 217 = modulusAt params 54; decide +kernel, by change 88 = residueAt params 54; decide +kernel⟩
  | 55 => exact ⟨_, rule55, by change 217 = modulusAt params 55; decide +kernel, by change 131 = residueAt params 55; decide +kernel⟩
  | 56 => exact ⟨_, rule56, by change 217 = modulusAt params 56; decide +kernel, by change 155 = residueAt params 56; decide +kernel⟩
  | 57 => exact ⟨_, rule57, by change 217 = modulusAt params 57; decide +kernel, by change 152 = residueAt params 57; decide +kernel⟩
  | 58 => exact ⟨_, rule58, by change 217 = modulusAt params 58; decide +kernel, by change 79 = residueAt params 58; decide +kernel⟩
  | 59 => exact ⟨_, rule59, by change 217 = modulusAt params 59; decide +kernel, by change 180 = residueAt params 59; decide +kernel⟩
  | 60 => exact ⟨_, rule60, by change 217 = modulusAt params 60; decide +kernel, by change 99 = residueAt params 60; decide +kernel⟩
  | 61 => exact ⟨_, rule61, by change 217 = modulusAt params 61; decide +kernel, by change 74 = residueAt params 61; decide +kernel⟩
  | 62 => exact ⟨_, rule62, by change 217 = modulusAt params 62; decide +kernel, by change 213 = residueAt params 62; decide +kernel⟩
  | 63 => exact ⟨_, rule63, by change 93 = modulusAt params 63; decide +kernel, by change 9 = residueAt params 63; decide +kernel⟩
  | 64 => exact ⟨_, rule64, by change 133 = modulusAt params 64; decide +kernel, by change 66 = residueAt params 64; decide +kernel⟩
  | 65 => exact ⟨_, rule65, by change 133 = modulusAt params 65; decide +kernel, by change 40 = residueAt params 65; decide +kernel⟩
  | 66 => exact ⟨_, rule66, by change 133 = modulusAt params 66; decide +kernel, by change 8 = residueAt params 66; decide +kernel⟩
  | 67 => exact ⟨_, rule67, by change 133 = modulusAt params 67; decide +kernel, by change 16 = residueAt params 67; decide +kernel⟩
  | 68 => exact ⟨_, rule68, by change 133 = modulusAt params 68; decide +kernel, by change 97 = residueAt params 68; decide +kernel⟩
  | 69 => exact ⟨_, rule69, by change 399 = modulusAt params 69; decide +kernel, by change 135 = residueAt params 69; decide +kernel⟩
  | 70 => exact ⟨_, rule70, by change 341 = modulusAt params 70; decide +kernel, by change 248 = residueAt params 70; decide +kernel⟩
  | 71 => exact ⟨_, rule71, by change 2387 = modulusAt params 71; decide +kernel, by change 41 = residueAt params 71; decide +kernel⟩
  | 72 => exact ⟨_, rule72, by change 589 = modulusAt params 72; decide +kernel, by change 267 = residueAt params 72; decide +kernel⟩
  | i+73 => omega

private theorem blocks (a : Fin 116) : ∃ w, blockOK params 73 w a 5=true := by
  obtain ⟨i,hi⟩ := a
  match i with
  | 0 => exact ⟨_,block0⟩
  | 1 => exact ⟨_,block1⟩
  | 2 => exact ⟨_,block2⟩
  | 3 => exact ⟨_,block3⟩
  | 4 => exact ⟨_,block4⟩
  | 5 => exact ⟨_,block5⟩
  | 6 => exact ⟨_,block6⟩
  | 7 => exact ⟨_,block7⟩
  | 8 => exact ⟨_,block8⟩
  | 9 => exact ⟨_,block9⟩
  | 10 => exact ⟨_,block10⟩
  | 11 => exact ⟨_,block11⟩
  | 12 => exact ⟨_,block12⟩
  | 13 => exact ⟨_,block13⟩
  | 14 => exact ⟨_,block14⟩
  | 15 => exact ⟨_,block15⟩
  | 16 => exact ⟨_,block16⟩
  | 17 => exact ⟨_,block17⟩
  | 18 => exact ⟨_,block18⟩
  | 19 => exact ⟨_,block19⟩
  | 20 => exact ⟨_,block20⟩
  | 21 => exact ⟨_,block21⟩
  | 22 => exact ⟨_,block22⟩
  | 23 => exact ⟨_,block23⟩
  | 24 => exact ⟨_,block24⟩
  | 25 => exact ⟨_,block25⟩
  | 26 => exact ⟨_,block26⟩
  | 27 => exact ⟨_,block27⟩
  | 28 => exact ⟨_,block28⟩
  | 29 => exact ⟨_,block29⟩
  | 30 => exact ⟨_,block30⟩
  | 31 => exact ⟨_,block31⟩
  | 32 => exact ⟨_,block32⟩
  | 33 => exact ⟨_,block33⟩
  | 34 => exact ⟨_,block34⟩
  | 35 => exact ⟨_,block35⟩
  | 36 => exact ⟨_,block36⟩
  | 37 => exact ⟨_,block37⟩
  | 38 => exact ⟨_,block38⟩
  | 39 => exact ⟨_,block39⟩
  | 40 => exact ⟨_,block40⟩
  | 41 => exact ⟨_,block41⟩
  | 42 => exact ⟨_,block42⟩
  | 43 => exact ⟨_,block43⟩
  | 44 => exact ⟨_,block44⟩
  | 45 => exact ⟨_,block45⟩
  | 46 => exact ⟨_,block46⟩
  | 47 => exact ⟨_,block47⟩
  | 48 => exact ⟨_,block48⟩
  | 49 => exact ⟨_,block49⟩
  | 50 => exact ⟨_,block50⟩
  | 51 => exact ⟨_,block51⟩
  | 52 => exact ⟨_,block52⟩
  | 53 => exact ⟨_,block53⟩
  | 54 => exact ⟨_,block54⟩
  | 55 => exact ⟨_,block55⟩
  | 56 => exact ⟨_,block56⟩
  | 57 => exact ⟨_,block57⟩
  | 58 => exact ⟨_,block58⟩
  | 59 => exact ⟨_,block59⟩
  | 60 => exact ⟨_,block60⟩
  | 61 => exact ⟨_,block61⟩
  | 62 => exact ⟨_,block62⟩
  | 63 => exact ⟨_,block63⟩
  | 64 => exact ⟨_,block64⟩
  | 65 => exact ⟨_,block65⟩
  | 66 => exact ⟨_,block66⟩
  | 67 => exact ⟨_,block67⟩
  | 68 => exact ⟨_,block68⟩
  | 69 => exact ⟨_,block69⟩
  | 70 => exact ⟨_,block70⟩
  | 71 => exact ⟨_,block71⟩
  | 72 => exact ⟨_,block72⟩
  | 73 => exact ⟨_,block73⟩
  | 74 => exact ⟨_,block74⟩
  | 75 => exact ⟨_,block75⟩
  | 76 => exact ⟨_,block76⟩
  | 77 => exact ⟨_,block77⟩
  | 78 => exact ⟨_,block78⟩
  | 79 => exact ⟨_,block79⟩
  | 80 => exact ⟨_,block80⟩
  | 81 => exact ⟨_,block81⟩
  | 82 => exact ⟨_,block82⟩
  | 83 => exact ⟨_,block83⟩
  | 84 => exact ⟨_,block84⟩
  | 85 => exact ⟨_,block85⟩
  | 86 => exact ⟨_,block86⟩
  | 87 => exact ⟨_,block87⟩
  | 88 => exact ⟨_,block88⟩
  | 89 => exact ⟨_,block89⟩
  | 90 => exact ⟨_,block90⟩
  | 91 => exact ⟨_,block91⟩
  | 92 => exact ⟨_,block92⟩
  | 93 => exact ⟨_,block93⟩
  | 94 => exact ⟨_,block94⟩
  | 95 => exact ⟨_,block95⟩
  | 96 => exact ⟨_,block96⟩
  | 97 => exact ⟨_,block97⟩
  | 98 => exact ⟨_,block98⟩
  | 99 => exact ⟨_,block99⟩
  | 100 => exact ⟨_,block100⟩
  | 101 => exact ⟨_,block101⟩
  | 102 => exact ⟨_,block102⟩
  | 103 => exact ⟨_,block103⟩
  | 104 => exact ⟨_,block104⟩
  | 105 => exact ⟨_,block105⟩
  | 106 => exact ⟨_,block106⟩
  | 107 => exact ⟨_,block107⟩
  | 108 => exact ⟨_,block108⟩
  | 109 => exact ⟨_,block109⟩
  | 110 => exact ⟨_,block110⟩
  | 111 => exact ⟨_,block111⟩
  | 112 => exact ⟨_,block112⟩
  | 113 => exact ⟨_,block113⟩
  | 114 => exact ⟨_,block114⟩
  | 115 => exact ⟨_,block115⟩
  | i+116 => omega

/-- Every feasible offset of this shape with actual gap below 14818 succeeds. -/
theorem complete_pair {n b d t : Nat} (hc : n%modulus=inputResidue) (hn : n%8=7)
    (hs : n=1*9^b+1*25^d+t) (ht : t<limit) : ∃ x y : Nat, t=x^2+y^2 := by
  have hm := gapMod hn hs
  have hz : t%8=5 := by omega
  obtain ⟨c,hc'⟩ := extract hz ht blocks
  exact complete checkedRules hc hs hc'

end SunOptimalPure
#print axioms SunOptimalPure.complete_pair
