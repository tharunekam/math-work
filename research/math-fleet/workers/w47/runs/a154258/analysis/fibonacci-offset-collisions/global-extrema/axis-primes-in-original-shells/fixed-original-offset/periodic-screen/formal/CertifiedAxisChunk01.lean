import CertifiedAxisChunk00

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def gate012 : Gate := ⟨211,183,42⟩
def labels012 (sq : Bool) : List ℕ := if sq then [4,116,124,236,364,476,604,716,724,836,844,956,964,1076,1204,1316,1444,1556,1564,1676,1684,1796,1804,1916,2044,2156,2284,2396,2404,2516,2524,2636,2644,2756,2884,2996,3124,3236,3244,3356,3364,3476,3484,3596,3724,3836,3964,4076,4084,4196,4204,4316,4324,4436,4564,4676,4804,4916,4924,5036] else [3,171,177,243,291,429,543,549,717,837,963,1011,1083,1251,1263,1269,1437,1503,1509,1557,1683,1803,1971,2091,2097,2223,2229,2277,2349,2517,2523,2691,2763,2811,2817,2943,2949,3069,3237,3357,3483,3531,3537,3603,3771,3777,3789,3957,4029,4077,4203,4323,4491,4497,4611,4749,4797,4863,4869,5037]
private theorem step012 {n : ℕ} (sq : Bool) (prev : n%5040∈labels011 sq)
    (allowed : gate012.admits sq n) : n%5040∈labels012 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels011 sq) (by decide) (by decide) gate012 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate013 : Gate := ⟨421,417,84⟩
def labels013 (sq : Bool) : List ℕ := if sq then [4,116,124,236,364,476,604,716,724,836,844,956,964,1076,1204,1316,1444,1556,1564,1676,1684,1796,1804,1916,2044,2156,2284,2396,2404,2516,2524,2636,2644,2756,2884,2996,3124,3236,3244,3356,3364,3476,3484,3596,3724,3836,3964,4076,4084,4196,4204,4316,4324,4436,4564,4676,4804,4916,4924,5036] else [3,171,177,243,429,837,1011,1083,1251,1263,1269,1437,1503,1509,1683,2091,2097,2277,2349,2517,2523,2691,2763,2943,2949,3357,3531,3537,3603,3771,3777,3789,3957,4029,4203,4611,4797,4863,4869,5037]
private theorem step013 {n : ℕ} (sq : Bool) (prev : n%5040∈labels012 sq)
    (allowed : gate013.admits sq n) : n%5040∈labels013 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels012 sq) (by decide) (by decide) gate013 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate014 : Gate := ⟨281,245,56⟩
def labels014 (sq : Bool) : List ℕ := if sq then [4,116,124,236,364,476,604,716,724,836,844,956,964,1076,1204,1316,1444,1556,1564,1676,1684,1796,1804,1916,2044,2156,2284,2396,2404,2516,2524,2636,2644,2756,2884,2996,3124,3236,3244,3356,3364,3476,3484,3596,3724,3836,3964,4076,4084,4196,4204,4316,4324,4436,4564,4676,4804,4916,4924,5036] else [3,171,177,837,1011,1263,1503,1509,1683,2097,2349,2517,2523,2691,2943,3357,3531,3537,3777,4029,4203,4863,4869,5037]
private theorem step014 {n : ℕ} (sq : Bool) (prev : n%5040∈labels013 sq)
    (allowed : gate014.admits sq n) : n%5040∈labels014 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels013 sq) (by decide) (by decide) gate014 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate015 : Gate := ⟨19,11,18⟩
def labels015 (sq : Bool) : List ℕ := if sq then [4,116,364,476,604,716,724,836,964,1076,1444,1556,1684,1796,1804,1916,2044,2156,2404,2516,2524,2636,2884,2996,3124,3236,3244,3356,3484,3596,3964,4076,4204,4316,4324,4436,4564,4676,4924,5036] else [3,171,177,837,1011,1263,1503,1509,1683,2097,2349,2517,2523,2691,2943,3357,3531,3537,3777,4029,4203,4863,4869,5037]
private theorem step015 {n : ℕ} (sq : Bool) (prev : n%5040∈labels014 sq)
    (allowed : gate015.admits sq n) : n%5040∈labels015 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels014 sq) (by decide) (by decide) gate015 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate016 : Gate := ⟨107,4,72⟩
def labels016 (sq : Bool) : List ℕ := if sq then [4,364,716,724,1076,1444,1796,1804,2156,2516,2524,2884,3236,3244,3596,3964,4316,4324,4676,5036] else [3,171,177,837,1011,1263,1503,1509,1683,2097,2349,2517,2523,2691,2943,3357,3531,3537,3777,4029,4203,4863,4869,5037]
private theorem step016 {n : ℕ} (sq : Bool) (prev : n%5040∈labels015 sq)
    (allowed : gate016.admits sq n) : n%5040∈labels016 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels015 sq) (by decide) (by decide) gate016 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate017 : Gate := ⟨1009,148,126⟩
def labels017 (sq : Bool) : List ℕ := if sq then [4,364,716,724,1076,1444,1796,1804,2156,2516,2524,2884,3236,3244,3596,3964,4316,4324,4676,5036] else [3,177,1011,1263,1503,1509,2517,2523,3531,3537,3777,4029,4863,5037]
private theorem step017 {n : ℕ} (sq : Bool) (prev : n%5040∈labels016 sq)
    (allowed : gate017.admits sq n) : n%5040∈labels017 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels016 sq) (by decide) (by decide) gate017 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate018 : Gate := ⟨53,24,108⟩
def labels018 (sq : Bool) : List ℕ := if sq then [4,364,716,724,1076,1444,1796,1804,2156,2516,2524,2884,3236,3244,3596,3964,4316,4324,4676,5036,5044,5404,5756,5764,6116,6484,6836,6844,7196,7556,7564,7924,8276,8284,8636,9004,9356,9364,9716,10076,10084,10444,10796,10804,11156,11524,11876,11884,12236,12596,12604,12964,13316,13324,13676,14044,14396,14404,14756,15116] else [3,1263,1503,1509,2517,3531,3537,3777,4029,4863,5043,5217,6051,6543,7557,7563,8577,9069,9903,10077,10257,11091,11343,11583,11589,12603,13611,13617,13857,15117]
private theorem step018 {n : ℕ} (sq : Bool) (prev : n%5040∈labels017 sq)
    (allowed : gate018.admits sq n) : n%15120∈labels018 sq := by
  apply filtered_step (D:=5040) (e:=3) (old:=labels017 sq) (by decide) (by decide) gate018 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate019 : Gate := ⟨109,61,108⟩
def labels019 (sq : Bool) : List ℕ := if sq then [4,364,716,724,1076,1444,1796,1804,2156,2516,2524,2884,3236,3244,3596,3964,4316,4324,4676,5036,5044,5404,5756,5764,6116,6484,6836,6844,7196,7556,7564,7924,8276,8284,8636,9004,9356,9364,9716,10076,10084,10444,10796,10804,11156,11524,11876,11884,12236,12596,12604,12964,13316,13324,13676,14044,14396,14404,14756,15116] else [3,1503,1509,3537,3777,4863,6051,6543,7557,7563,8577,9069,10257,11343,11583,13611,13617,15117]
private theorem step019 {n : ℕ} (sq : Bool) (prev : n%15120∈labels018 sq)
    (allowed : gate019.admits sq n) : n%15120∈labels019 sq := by
  apply filtered_step (D:=15120) (e:=1) (old:=labels018 sq) (by decide) (by decide) gate019 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate020 : Gate := ⟨271,155,270⟩
def labels020 (sq : Bool) : List ℕ := if sq then [4,724,1076,1804,2156,2516,2884,3236,3244,3596,3964,4316,4324,4676,5044,5404,5756,6484,6836,7556,7564,8284,8636,9364,9716,10076,10444,10796,10804,11156,11524,11876,11884,12236,12604,12964,13316,14044,14396,15116] else [3,1503,1509,3537,3777,4863,6051,6543,7557,7563,8577,9069,10257,11343,11583,13611,13617,15117]
private theorem step020 {n : ℕ} (sq : Bool) (prev : n%15120∈labels019 sq)
    (allowed : gate020.admits sq n) : n%15120∈labels020 sq := by
  apply filtered_step (D:=15120) (e:=1) (old:=labels019 sq) (by decide) (by decide) gate020 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate021 : Gate := ⟨911,828,70⟩
def labels021 (sq : Bool) : List ℕ := if sq then [4,724,1076,1804,2156,2516,2884,3236,3244,3596,3964,4316,4324,4676,5044,5404,5756,6484,6836,7556,7564,8284,8636,9364,9716,10076,10444,10796,10804,11156,11524,11876,11884,12236,12604,12964,13316,14044,14396,15116] else [3,1509,3777,6051,7557,7563,9069,11343,13611,15117]
private theorem step021 {n : ℕ} (sq : Bool) (prev : n%15120∈labels020 sq)
    (allowed : gate021.admits sq n) : n%15120∈labels021 sq := by
  apply filtered_step (D:=15120) (e:=1) (old:=labels020 sq) (by decide) (by decide) gate021 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate022 : Gate := ⟨71,16,70⟩
def labels022 (sq : Bool) : List ℕ := if sq then [4,1076,1804,2156,2516,2884,3236,3596,3964,4324,4676,5044,5404,5756,6484,7556,7564,8636,9364,9716,10076,10444,10796,11156,11524,11884,12236,12604,12964,13316,14044,15116] else [3,1509,3777,6051,7557,7563,9069,11343,13611,15117]
private theorem step022 {n : ℕ} (sq : Bool) (prev : n%15120∈labels021 sq)
    (allowed : gate022.admits sq n) : n%15120∈labels022 sq := by
  apply filtered_step (D:=15120) (e:=1) (old:=labels021 sq) (by decide) (by decide) gate022 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate023 : Gate := ⟨83,7,168⟩
def labels023 (sq : Bool) : List ℕ := if sq then [4,1076,1804,2516,3236,3596,3964,4324,5044,5756,6484,7556,7564,8636,9364,10076,10796,11156,11524,11884,12604,13316,14044,15116] else [3,1509,3777,6051,7557,7563,9069,11343,13611,15117]
private theorem step023 {n : ℕ} (sq : Bool) (prev : n%15120∈labels022 sq)
    (allowed : gate023.admits sq n) : n%15120∈labels023 sq := by
  apply filtered_step (D:=15120) (e:=1) (old:=labels022 sq) (by decide) (by decide) gate023 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates01 : List Gate := [gate012,gate013,gate014,gate015,gate016,gate017,gate018,gate019,gate020,gate021,gate022,gate023]

theorem part01 {n : ℕ} (sq : Bool) (prev : n%5040∈labels011 sq)
    (ok : ∀ g∈gates01,g.admits sq n) : n%15120∈labels023 sq := by
  have u012 := step012 sq prev (ok gate012 (by decide +kernel))
  have u013 := step013 sq u012 (ok gate013 (by decide +kernel))
  have u014 := step014 sq u013 (ok gate014 (by decide +kernel))
  have u015 := step015 sq u014 (ok gate015 (by decide +kernel))
  have u016 := step016 sq u015 (ok gate016 (by decide +kernel))
  have u017 := step017 sq u016 (ok gate017 (by decide +kernel))
  have u018 := step018 sq u017 (ok gate018 (by decide +kernel))
  have u019 := step019 sq u018 (ok gate019 (by decide +kernel))
  have u020 := step020 sq u019 (ok gate020 (by decide +kernel))
  have u021 := step021 sq u020 (ok gate021 (by decide +kernel))
  have u022 := step022 sq u021 (ok gate022 (by decide +kernel))
  have u023 := step023 sq u022 (ok gate023 (by decide +kernel))
  exact u023

end A154258.AxisDoubling.Seed
