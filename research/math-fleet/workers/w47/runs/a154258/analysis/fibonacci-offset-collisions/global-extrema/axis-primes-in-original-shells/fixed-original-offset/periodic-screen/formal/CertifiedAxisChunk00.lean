import SeedKernel

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace A154258.AxisDoubling.Seed
open A154258.AxisDoubling

def labelsBase (sq : Bool) : List ℕ := if sq then [1,2] else [0]

def gate000 : Gate := ⟨3,1,8⟩
def labels000 (sq : Bool) : List ℕ := if sq then [4,8,16,20] else [3,6,9,15,18,21]
private theorem step000 {n : ℕ} (sq : Bool) (prev : n%3∈labelsBase sq)
    (allowed : gate000.admits sq n) : n%24∈labels000 sq := by
  apply filtered_step (D:=3) (e:=8) (old:=labelsBase sq) (by decide) (by decide) gate000 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate001 : Gate := ⟨5,4,20⟩
def labels001 (sq : Bool) : List ℕ := if sq then [4,8,16,20,28,32,40,44,52,56,64,68,76,80,88,92,100,104,112,116] else [3,6,9,15,18,27,30,33,45,51,54,57,63,66,69,75,78,87,90,93,105,111,114,117]
private theorem step001 {n : ℕ} (sq : Bool) (prev : n%24∈labels000 sq)
    (allowed : gate001.admits sq n) : n%120∈labels001 sq := by
  apply filtered_step (D:=24) (e:=5) (old:=labels000 sq) (by decide) (by decide) gate001 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate002 : Gate := ⟨17,13,36⟩
def labels002 (sq : Bool) : List ℕ := if sq then [4,8,16,20,28,32,40,44,52,56,64,68,76,80,88,92,100,104,112,116,124,128,136,140,148,152,160,164,172,176,184,188,196,200,208,212,220,224,232,236,244,248,256,260,268,272,280,284,292,296,304,308,316,320,328,332,340,344,352,356] else [3,6,9,18,27,30,33,45,54,63,66,69,75,78,90,105,111,114,117,126,135,138,147,150,153,171,174,177,183,186,189,198,207,210,213,225,234,243,246,249,255,258,270,285,291,294,297,306,315,318,327,330,333,351,354,357]
private theorem step002 {n : ℕ} (sq : Bool) (prev : n%120∈labels001 sq)
    (allowed : gate002.admits sq n) : n%360∈labels002 sq := by
  apply filtered_step (D:=120) (e:=3) (old:=labels001 sq) (by decide) (by decide) gate002 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate003 : Gate := ⟨7,4,16⟩
def labels003 (sq : Bool) : List ℕ := if sq then [4,8,16,20,28,32,40,44,52,56,64,68,76,80,88,92,100,104,112,116,124,128,136,140,148,152,160,164,172,176,184,188,196,200,208,212,220,224,232,236,244,248,256,260,268,272,280,284,292,296,304,308,316,320,328,332,340,344,352,356,364,368,376,380,388,392,400,404,412,416,424,428,436,440,448,452,460,464,472,476,484,488,496,500,508,512,520,524,532,536,544,548,556,560,568,572,580,584,592,596,604,608,616,620,628,632,640,644,652,656,664,668,676,680,688,692,700,704,712,716] else [3,6,18,27,33,45,54,63,66,69,75,111,114,117,147,150,171,177,189,198,207,210,213,225,243,246,255,258,285,291,294,306,315,333,351,354,357,363,369,387,390,405,429,435,438,450,465,477,486,495,498,507,513,531,534,543,546,549,573,594,603,609,630,645,651,657,675,678,687,690,693,717]
private theorem step003 {n : ℕ} (sq : Bool) (prev : n%360∈labels002 sq)
    (allowed : gate003.admits sq n) : n%720∈labels003 sq := by
  apply filtered_step (D:=360) (e:=2) (old:=labels002 sq) (by decide) (by decide) gate003 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate004 : Gate := ⟨11,3,10⟩
def labels004 (sq : Bool) : List ℕ := if sq then [4,16,20,40,44,56,64,76,80,100,104,116,124,136,140,160,164,176,184,196,200,220,224,236,244,256,260,280,284,296,304,316,320,340,344,356,364,376,380,400,404,416,424,436,440,460,464,476,484,496,500,520,524,536,544,556,560,580,584,596,604,616,620,640,644,656,664,676,680,700,704,716] else [3,6,18,27,33,54,63,66,69,111,114,117,147,150,171,177,189,198,207,210,213,243,246,258,291,294,306,333,351,354,357,363,369,387,390,429,438,450,477,486,498,507,513,531,534,543,546,549,573,594,603,609,630,651,657,678,687,690,693,717]
private theorem step004 {n : ℕ} (sq : Bool) (prev : n%720∈labels003 sq)
    (allowed : gate004.admits sq n) : n%720∈labels004 sq := by
  apply filtered_step (D:=720) (e:=1) (old:=labels003 sq) (by decide) (by decide) gate004 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate005 : Gate := ⟨23,6,48⟩
def labels005 (sq : Bool) : List ℕ := if sq then [4,16,20,40,44,56,64,76,80,100,104,116,124,136,140,160,164,176,184,196,200,220,224,236,244,256,260,280,284,296,304,316,320,340,344,356,364,376,380,400,404,416,424,436,440,460,464,476,484,496,500,520,524,536,544,556,560,580,584,596,604,616,620,640,644,656,664,676,680,700,704,716] else [3,27,33,63,69,111,117,147,171,177,189,207,213,243,291,333,351,357,363,369,387,429,477,507,513,531,543,549,573,603,609,651,657,687,693,717]
private theorem step005 {n : ℕ} (sq : Bool) (prev : n%720∈labels004 sq)
    (allowed : gate005.admits sq n) : n%720∈labels005 sq := by
  apply filtered_step (D:=720) (e:=1) (old:=labels004 sq) (by decide) (by decide) gate005 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate006 : Gate := ⟨41,32,40⟩
def labels006 (sq : Bool) : List ℕ := if sq then [4,16,44,56,64,76,104,116,124,136,164,176,184,196,224,236,244,256,284,296,304,316,344,356,364,376,404,416,424,436,464,476,484,496,524,536,544,556,584,596,604,616,644,656,664,676,704,716] else [3,27,33,63,69,117,147,171,177,189,207,213,243,291,333,357,363,387,429,477,507,513,531,543,549,573,603,651,657,687,693,717]
private theorem step006 {n : ℕ} (sq : Bool) (prev : n%720∈labels005 sq)
    (allowed : gate006.admits sq n) : n%720∈labels006 sq := by
  apply filtered_step (D:=720) (e:=1) (old:=labels005 sq) (by decide) (by decide) gate006 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate007 : Gate := ⟨31,16,30⟩
def labels007 (sq : Bool) : List ℕ := if sq then [4,56,64,116,124,176,184,236,244,296,304,356,364,416,424,476,484,536,544,596,604,656,664,716] else [3,27,33,63,69,117,147,171,177,189,207,213,243,291,333,357,363,387,429,477,507,513,531,543,549,573,603,651,657,687,693,717]
private theorem step007 {n : ℕ} (sq : Bool) (prev : n%720∈labels006 sq)
    (allowed : gate007.admits sq n) : n%720∈labels007 sq := by
  apply filtered_step (D:=720) (e:=1) (old:=labels006 sq) (by decide) (by decide) gate007 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate008 : Gate := ⟨61,57,60⟩
def labels008 (sq : Bool) : List ℕ := if sq then [4,56,64,116,124,176,184,236,244,296,304,356,364,416,424,476,484,536,544,596,604,656,664,716] else [3,63,69,117,171,177,189,243,291,357,363,429,477,531,543,549,603,651,657,717]
private theorem step008 {n : ℕ} (sq : Bool) (prev : n%720∈labels007 sq)
    (allowed : gate008.admits sq n) : n%720∈labels008 sq := by
  apply filtered_step (D:=720) (e:=1) (old:=labels007 sq) (by decide) (by decide) gate008 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate009 : Gate := ⟨13,3,28⟩
def labels009 (sq : Bool) : List ℕ := if sq then [4,56,116,124,184,236,296,304,364,416,424,476,536,544,604,656,716,724,784,836,844,896,956,964,1024,1076,1136,1144,1204,1256,1264,1316,1376,1384,1444,1496,1556,1564,1624,1676,1684,1736,1796,1804,1864,1916,1976,1984,2044,2096,2104,2156,2216,2224,2284,2336,2396,2404,2464,2516,2524,2576,2636,2644,2704,2756,2816,2824,2884,2936,2944,2996,3056,3064,3124,3176,3236,3244,3304,3356,3364,3416,3476,3484,3544,3596,3656,3664,3724,3776,3784,3836,3896,3904,3964,4016,4076,4084,4144,4196,4204,4256,4316,4324,4384,4436,4496,4504,4564,4616,4624,4676,4736,4744,4804,4856,4916,4924,4984,5036] else [3,63,69,171,177,189,243,291,357,363,429,477,531,543,549,603,651,657,717,783,837,897,909,963,1011,1077,1083,1149,1197,1251,1263,1269,1323,1371,1437,1443,1503,1509,1557,1611,1617,1683,1803,1869,1917,1971,1989,2043,2091,2097,2157,2163,2223,2229,2277,2331,2337,2349,2451,2517,2523,2589,2691,2703,2709,2763,2811,2817,2877,2883,2943,2949,2997,3051,3069,3123,3171,3237,3357,3423,3429,3483,3531,3537,3597,3603,3669,3717,3771,3777,3789,3843,3891,3957,3963,4029,4077,4131,4143,4203,4257,4323,4383,4389,4437,4491,4497,4509,4563,4611,4677,4683,4749,4797,4851,4863,4869,4971,4977,5037]
private theorem step009 {n : ℕ} (sq : Bool) (prev : n%720∈labels008 sq)
    (allowed : gate009.admits sq n) : n%5040∈labels009 sq := by
  apply filtered_step (D:=720) (e:=7) (old:=labels008 sq) (by decide) (by decide) gate009 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate010 : Gate := ⟨29,28,14⟩
def labels010 (sq : Bool) : List ℕ := if sq then [4,56,116,124,184,236,296,304,364,416,424,476,536,544,604,656,716,724,784,836,844,896,956,964,1024,1076,1136,1144,1204,1256,1264,1316,1376,1384,1444,1496,1556,1564,1624,1676,1684,1736,1796,1804,1864,1916,1976,1984,2044,2096,2104,2156,2216,2224,2284,2336,2396,2404,2464,2516,2524,2576,2636,2644,2704,2756,2816,2824,2884,2936,2944,2996,3056,3064,3124,3176,3236,3244,3304,3356,3364,3416,3476,3484,3544,3596,3656,3664,3724,3776,3784,3836,3896,3904,3964,4016,4076,4084,4144,4196,4204,4256,4316,4324,4384,4436,4496,4504,4564,4616,4624,4676,4736,4744,4804,4856,4916,4924,4984,5036] else [3,63,171,177,189,243,291,357,429,543,549,651,717,837,963,1011,1083,1197,1251,1263,1269,1323,1437,1503,1509,1557,1617,1683,1803,1869,1971,2091,2097,2163,2223,2229,2277,2331,2349,2517,2523,2691,2709,2763,2811,2817,2877,2943,2949,3069,3171,3237,3357,3423,3483,3531,3537,3603,3717,3771,3777,3789,3843,3957,4029,4077,4203,4323,4389,4491,4497,4611,4683,4749,4797,4851,4863,4869,4977,5037]
private theorem step010 {n : ℕ} (sq : Bool) (prev : n%5040∈labels009 sq)
    (allowed : gate010.admits sq n) : n%5040∈labels010 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels009 sq) (by decide) (by decide) gate010 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gate011 : Gate := ⟨241,174,240⟩
def labels011 (sq : Bool) : List ℕ := if sq then [4,116,124,236,364,476,604,716,724,836,844,956,964,1076,1204,1316,1444,1556,1564,1676,1684,1796,1804,1916,2044,2156,2284,2396,2404,2516,2524,2636,2644,2756,2884,2996,3124,3236,3244,3356,3364,3476,3484,3596,3724,3836,3964,4076,4084,4196,4204,4316,4324,4436,4564,4676,4804,4916,4924,5036] else [3,63,171,177,189,243,291,357,429,543,549,651,717,837,963,1011,1083,1197,1251,1263,1269,1323,1437,1503,1509,1557,1617,1683,1803,1869,1971,2091,2097,2163,2223,2229,2277,2331,2349,2517,2523,2691,2709,2763,2811,2817,2877,2943,2949,3069,3171,3237,3357,3423,3483,3531,3537,3603,3717,3771,3777,3789,3843,3957,4029,4077,4203,4323,4389,4491,4497,4611,4683,4749,4797,4851,4863,4869,4977,5037]
private theorem step011 {n : ℕ} (sq : Bool) (prev : n%5040∈labels010 sq)
    (allowed : gate011.admits sq n) : n%5040∈labels011 sq := by
  apply filtered_step (D:=5040) (e:=1) (old:=labels010 sq) (by decide) (by decide) gate011 (by decide +kernel) (by decide) sq _ prev allowed
  cases sq <;> decide +kernel

def gates00 : List Gate := [gate000,gate001,gate002,gate003,gate004,gate005,gate006,gate007,gate008,gate009,gate010,gate011]

theorem part00 {n : ℕ} (sq : Bool) (prev : n%3∈labelsBase sq)
    (ok : ∀ g∈gates00,g.admits sq n) : n%5040∈labels011 sq := by
  have u000 := step000 sq prev (ok gate000 (by decide +kernel))
  have u001 := step001 sq u000 (ok gate001 (by decide +kernel))
  have u002 := step002 sq u001 (ok gate002 (by decide +kernel))
  have u003 := step003 sq u002 (ok gate003 (by decide +kernel))
  have u004 := step004 sq u003 (ok gate004 (by decide +kernel))
  have u005 := step005 sq u004 (ok gate005 (by decide +kernel))
  have u006 := step006 sq u005 (ok gate006 (by decide +kernel))
  have u007 := step007 sq u006 (ok gate007 (by decide +kernel))
  have u008 := step008 sq u007 (ok gate008 (by decide +kernel))
  have u009 := step009 sq u008 (ok gate009 (by decide +kernel))
  have u010 := step010 sq u009 (ok gate010 (by decide +kernel))
  have u011 := step011 sq u010 (ok gate011 (by decide +kernel))
  exact u011

end A154258.AxisDoubling.Seed
