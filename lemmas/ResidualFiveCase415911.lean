import ResidualFiveRange5911
import ResidualFiveSlices5911

/-! Exhaustive five-factor calculation for numerator 41, by disjoint exponent intervals. -/

namespace ResidualEffectiveBound

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem block0 : rangeSlice5911 (fiveSlice5911 41 6) 0 8 = [] := by
  decide +kernel

private theorem block8 : rangeSlice5911 (fiveSlice5911 41 6) 8 8 = [] := by
  decide +kernel

private theorem block16 : rangeSlice5911 (fiveSlice5911 41 6) 16 8 = [] := by
  decide +kernel

private theorem block24 : rangeSlice5911 (fiveSlice5911 41 6) 24 8 = [] := by
  decide +kernel

private theorem block32 : rangeSlice5911 (fiveSlice5911 41 6) 32 8 = [] := by
  decide +kernel

private theorem block40 : rangeSlice5911 (fiveSlice5911 41 6) 40 8 = [] := by
  decide +kernel

private theorem block48 : rangeSlice5911 (fiveSlice5911 41 6) 48 8 = [] := by
  decide +kernel

private theorem block56 : rangeSlice5911 (fiveSlice5911 41 6) 56 8 = [] := by
  decide +kernel

private theorem block64 : rangeSlice5911 (fiveSlice5911 41 6) 64 8 = [] := by
  decide +kernel

private theorem block72 : rangeSlice5911 (fiveSlice5911 41 6) 72 8 = [] := by
  decide +kernel

private theorem block80 : rangeSlice5911 (fiveSlice5911 41 6) 80 8 = [] := by
  decide +kernel

private theorem block88 : rangeSlice5911 (fiveSlice5911 41 6) 88 8 = [] := by
  decide +kernel

private theorem block96 : rangeSlice5911 (fiveSlice5911 41 6) 96 8 = [] := by
  decide +kernel

private theorem block104 : rangeSlice5911 (fiveSlice5911 41 6) 104 8 = [] := by
  decide +kernel

private theorem block112 : rangeSlice5911 (fiveSlice5911 41 6) 112 8 = [] := by
  decide +kernel

private theorem block120 : rangeSlice5911 (fiveSlice5911 41 6) 120 8 = [] := by
  decide +kernel

private theorem block128 : rangeSlice5911 (fiveSlice5911 41 6) 128 8 = [] := by
  decide +kernel

private theorem block136 : rangeSlice5911 (fiveSlice5911 41 6) 136 8 = [] := by
  decide +kernel

private theorem block144 : rangeSlice5911 (fiveSlice5911 41 6) 144 8 = [] := by
  decide +kernel

private theorem block152 : rangeSlice5911 (fiveSlice5911 41 6) 152 8 = [] := by
  decide +kernel

private theorem block160 : rangeSlice5911 (fiveSlice5911 41 6) 160 8 = [] := by
  decide +kernel

private theorem block168 : rangeSlice5911 (fiveSlice5911 41 6) 168 8 = [] := by
  decide +kernel

private theorem block176 : rangeSlice5911 (fiveSlice5911 41 6) 176 8 = [] := by
  decide +kernel

private theorem block184 : rangeSlice5911 (fiveSlice5911 41 6) 184 8 = [] := by
  decide +kernel

private theorem block192 : rangeSlice5911 (fiveSlice5911 41 6) 192 8 = [] := by
  decide +kernel

private theorem block200 : rangeSlice5911 (fiveSlice5911 41 6) 200 8 = [] := by
  decide +kernel

private theorem block208 : rangeSlice5911 (fiveSlice5911 41 6) 208 8 = [] := by
  decide +kernel

private theorem block216 : rangeSlice5911 (fiveSlice5911 41 6) 216 8 = [] := by
  decide +kernel

private theorem block224 : rangeSlice5911 (fiveSlice5911 41 6) 224 8 = [] := by
  decide +kernel

private theorem block232 : rangeSlice5911 (fiveSlice5911 41 6) 232 8 = [] := by
  decide +kernel

private theorem block240 : rangeSlice5911 (fiveSlice5911 41 6) 240 8 = [] := by
  decide +kernel

private theorem block248 : rangeSlice5911 (fiveSlice5911 41 6) 248 8 = [] := by
  decide +kernel

private theorem block256 : rangeSlice5911 (fiveSlice5911 41 6) 256 8 = [] := by
  decide +kernel

private theorem block264 : rangeSlice5911 (fiveSlice5911 41 6) 264 8 = [] := by
  decide +kernel

private theorem block272 : rangeSlice5911 (fiveSlice5911 41 6) 272 4 = [] := by
  decide +kernel

private theorem group0to16 : rangeSlice5911 (fiveSlice5911 41 6) 0 16 = [] :=
  joinSlices5911 (first := 0) (leftCount := 8) (rightCount := 8) block0 block8

private theorem group16to32 : rangeSlice5911 (fiveSlice5911 41 6) 16 16 = [] :=
  joinSlices5911 (first := 16) (leftCount := 8) (rightCount := 8) block16 block24

private theorem group32to48 : rangeSlice5911 (fiveSlice5911 41 6) 32 16 = [] :=
  joinSlices5911 (first := 32) (leftCount := 8) (rightCount := 8) block32 block40

private theorem group48to64 : rangeSlice5911 (fiveSlice5911 41 6) 48 16 = [] :=
  joinSlices5911 (first := 48) (leftCount := 8) (rightCount := 8) block48 block56

private theorem group64to80 : rangeSlice5911 (fiveSlice5911 41 6) 64 16 = [] :=
  joinSlices5911 (first := 64) (leftCount := 8) (rightCount := 8) block64 block72

private theorem group80to96 : rangeSlice5911 (fiveSlice5911 41 6) 80 16 = [] :=
  joinSlices5911 (first := 80) (leftCount := 8) (rightCount := 8) block80 block88

private theorem group96to112 : rangeSlice5911 (fiveSlice5911 41 6) 96 16 = [] :=
  joinSlices5911 (first := 96) (leftCount := 8) (rightCount := 8) block96 block104

private theorem group112to128 : rangeSlice5911 (fiveSlice5911 41 6) 112 16 = [] :=
  joinSlices5911 (first := 112) (leftCount := 8) (rightCount := 8) block112 block120

private theorem group128to144 : rangeSlice5911 (fiveSlice5911 41 6) 128 16 = [] :=
  joinSlices5911 (first := 128) (leftCount := 8) (rightCount := 8) block128 block136

private theorem group144to160 : rangeSlice5911 (fiveSlice5911 41 6) 144 16 = [] :=
  joinSlices5911 (first := 144) (leftCount := 8) (rightCount := 8) block144 block152

private theorem group160to176 : rangeSlice5911 (fiveSlice5911 41 6) 160 16 = [] :=
  joinSlices5911 (first := 160) (leftCount := 8) (rightCount := 8) block160 block168

private theorem group176to192 : rangeSlice5911 (fiveSlice5911 41 6) 176 16 = [] :=
  joinSlices5911 (first := 176) (leftCount := 8) (rightCount := 8) block176 block184

private theorem group192to208 : rangeSlice5911 (fiveSlice5911 41 6) 192 16 = [] :=
  joinSlices5911 (first := 192) (leftCount := 8) (rightCount := 8) block192 block200

private theorem group208to224 : rangeSlice5911 (fiveSlice5911 41 6) 208 16 = [] :=
  joinSlices5911 (first := 208) (leftCount := 8) (rightCount := 8) block208 block216

private theorem group224to240 : rangeSlice5911 (fiveSlice5911 41 6) 224 16 = [] :=
  joinSlices5911 (first := 224) (leftCount := 8) (rightCount := 8) block224 block232

private theorem group240to256 : rangeSlice5911 (fiveSlice5911 41 6) 240 16 = [] :=
  joinSlices5911 (first := 240) (leftCount := 8) (rightCount := 8) block240 block248

private theorem group256to272 : rangeSlice5911 (fiveSlice5911 41 6) 256 16 = [] :=
  joinSlices5911 (first := 256) (leftCount := 8) (rightCount := 8) block256 block264

private theorem group0to32 : rangeSlice5911 (fiveSlice5911 41 6) 0 32 = [] :=
  joinSlices5911 (first := 0) (leftCount := 16) (rightCount := 16) group0to16 group16to32

private theorem group32to64 : rangeSlice5911 (fiveSlice5911 41 6) 32 32 = [] :=
  joinSlices5911 (first := 32) (leftCount := 16) (rightCount := 16) group32to48 group48to64

private theorem group64to96 : rangeSlice5911 (fiveSlice5911 41 6) 64 32 = [] :=
  joinSlices5911 (first := 64) (leftCount := 16) (rightCount := 16) group64to80 group80to96

private theorem group96to128 : rangeSlice5911 (fiveSlice5911 41 6) 96 32 = [] :=
  joinSlices5911 (first := 96) (leftCount := 16) (rightCount := 16) group96to112 group112to128

private theorem group128to160 : rangeSlice5911 (fiveSlice5911 41 6) 128 32 = [] :=
  joinSlices5911 (first := 128) (leftCount := 16) (rightCount := 16) group128to144 group144to160

private theorem group160to192 : rangeSlice5911 (fiveSlice5911 41 6) 160 32 = [] :=
  joinSlices5911 (first := 160) (leftCount := 16) (rightCount := 16) group160to176 group176to192

private theorem group192to224 : rangeSlice5911 (fiveSlice5911 41 6) 192 32 = [] :=
  joinSlices5911 (first := 192) (leftCount := 16) (rightCount := 16) group192to208 group208to224

private theorem group224to256 : rangeSlice5911 (fiveSlice5911 41 6) 224 32 = [] :=
  joinSlices5911 (first := 224) (leftCount := 16) (rightCount := 16) group224to240 group240to256

private theorem group256to276 : rangeSlice5911 (fiveSlice5911 41 6) 256 20 = [] :=
  joinSlices5911 (first := 256) (leftCount := 16) (rightCount := 4) group256to272 block272

private theorem group0to64 : rangeSlice5911 (fiveSlice5911 41 6) 0 64 = [] :=
  joinSlices5911 (first := 0) (leftCount := 32) (rightCount := 32) group0to32 group32to64

private theorem group64to128 : rangeSlice5911 (fiveSlice5911 41 6) 64 64 = [] :=
  joinSlices5911 (first := 64) (leftCount := 32) (rightCount := 32) group64to96 group96to128

private theorem group128to192 : rangeSlice5911 (fiveSlice5911 41 6) 128 64 = [] :=
  joinSlices5911 (first := 128) (leftCount := 32) (rightCount := 32) group128to160 group160to192

private theorem group192to256 : rangeSlice5911 (fiveSlice5911 41 6) 192 64 = [] :=
  joinSlices5911 (first := 192) (leftCount := 32) (rightCount := 32) group192to224 group224to256

private theorem group0to128 : rangeSlice5911 (fiveSlice5911 41 6) 0 128 = [] :=
  joinSlices5911 (first := 0) (leftCount := 64) (rightCount := 64) group0to64 group64to128

private theorem group128to256 : rangeSlice5911 (fiveSlice5911 41 6) 128 128 = [] :=
  joinSlices5911 (first := 128) (leftCount := 64) (rightCount := 64) group128to192 group192to256

private theorem group0to256 : rangeSlice5911 (fiveSlice5911 41 6) 0 256 = [] :=
  joinSlices5911 (first := 0) (leftCount := 128) (rightCount := 128) group0to128 group128to256

private theorem group0to276 : rangeSlice5911 (fiveSlice5911 41 6) 0 276 = [] :=
  joinSlices5911 (first := 0) (leftCount := 256) (rightCount := 20) group0to256 group256to276

theorem five_range_41 : fiveRange5911 41 6 = [] := by
  have bound : residualMaxExponent 5 41 + 1 = 276 := by decide +kernel
  rw [fiveRange5911, bound]
  exact finishSlices5911 group0to276

end ResidualEffectiveBound
