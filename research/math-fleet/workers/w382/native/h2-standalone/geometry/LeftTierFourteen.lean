import TwoBlockCensus

namespace Erdos142Interval90.LeftTierFourteen
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TwoBlockCensus
open Erdos142Interval90.TruthColumns

private def tails : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799]

private def f0 : List Nat := [951,1767,1847,1851,1895,1902,5357,5549,5789,5813,5861,5933,14052,67022,70861]
private def r0 : List Row := [⟨11,11,by decide,by decide⟩,⟨14,10,by decide,by decide⟩,⟨15,8,by decide,by decide⟩,⟨17,7,by decide,by decide⟩,⟨18,8,by decide,by decide⟩,⟨19,4,by decide,by decide⟩,⟨20,2,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨0,13,by decide,by decide⟩,⟨3,10,by decide,by decide⟩,⟨4,9,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨0,8,by decide,by decide⟩,⟨2,7,by decide,by decide⟩,⟨4,6,by decide,by decide⟩]

private def f1 : List Nat := [951,1767,1847,1851,1895,1902,5357,5549,5789,5813,5861,5933,14052,16859,17211,17267,17307,17331,17723,17771,17849,17867,17979,18035,18147,18203,18219,18227,18233,18234,18275,18282,21689,21721,21737,22073,22129,22169,22193,22225,22241,30432,82267,82715,82771,82778,83275,83723,83779,83786]
private def r1 : List Row := [⟨11,11,by decide,by decide⟩,⟨15,8,by decide,by decide⟩,⟨17,8,by decide,by decide⟩,⟨18,8,by decide,by decide⟩,⟨19,4,by decide,by decide⟩,⟨20,7,by decide,by decide⟩,⟨21,2,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨0,13,by decide,by decide⟩,⟨1,12,by decide,by decide⟩,⟨3,10,by decide,by decide⟩,⟨4,9,by decide,by decide⟩,⟨2,12,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨7,9,by decide,by decide⟩,⟨2,7,by decide,by decide⟩,⟨4,6,by decide,by decide⟩]

private def f2 : List Nat := [951,1767,1847,1851,1895,1902,2523,2875,2931,2967,2971,2973,3303,3309,3387,3435,3485,3513,3527,3531,3533,3534,3639,3643,3687,3694,3699,3702,3741,3783,3790,3804,7068,7388,7404,7580,7608,9447,9453,9575,9579,9581,9582,9639,9645,9671,9675,9677,9678,9927,9934,9957,10029,10055,10062,10085,10092,10471,10477,10603,10695,10699,10701,10702,11079,11086,11367,11371,11373,11374,11431,11437,11463,11467,11469,11470,11491,11493,11494,11497,11500,11563,11591,11595,11597,11598,11619,11625,11626,11655,11659,11661,11662,11683,11689,11715,11717,11718,11721,11722,11724,11821,11847,11854,11877,11884,13548,13740,14052,14124,14572,14796]
private def r2 : List Row := [⟨14,8,by decide,by decide⟩,⟨15,8,by decide,by decide⟩,⟨16,6,by decide,by decide⟩,⟨17,7,by decide,by decide⟩,⟨18,6,by decide,by decide⟩,⟨19,4,by decide,by decide⟩,⟨20,7,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨0,12,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨4,9,by decide,by decide⟩]

private def f3 : List Nat := [951,1767,1847,1851,1895,1902,5691,5747,5859,5931,5946,8667,9115,9531,9579,9675,10011,10041,12507,12651,12747,12762,12955,13011,13195,13210,13371,13403,13419,13427,13515,13539,13545,13611,13626,13707,13731,13737,13851,13881,13907,13937,13963,14019,14049,14091,14106,14121,14136,17309,17333,17821,17837,17845,17849,18077,18101,18205,18221,18229,18233,21689,21721,21737,22073,22129,22169,22193,22225,22241,25017,25049,25401,25457,25497,25521,25833,25913,25961,26025,26057,26169,26225,26337,26393,26409,26417,26424,26465,26472,28857,28889,28905,29033,29097,29112,29129,29144,29241,29297,29337,29361,29393,29409,29481,29496,29537,29552,29577,29592,29601,29616,29753,29785,29801,29809,29865,29897,29921,29928,30233,30249,30257,30264,30289,30305,30320,30345,30369,30401,30432,54929]
private def r3 : List Row := [⟨11,11,by decide,by decide⟩,⟨16,8,by decide,by decide⟩,⟨17,5,by decide,by decide⟩,⟨18,7,by decide,by decide⟩,⟨19,3,by decide,by decide⟩,⟨20,4,by decide,by decide⟩,⟨21,4,by decide,by decide⟩,⟨2,10,by decide,by decide⟩,⟨2,11,by decide,by decide⟩,⟨1,13,by decide,by decide⟩,⟨1,14,by decide,by decide⟩,⟨2,13,by decide,by decide⟩,⟨3,12,by decide,by decide⟩,⟨5,10,by decide,by decide⟩,⟨6,9,by decide,by decide⟩,⟨8,7,by decide,by decide⟩]

private def f4 : List Nat := [951,1767,1847,1851,1895,1902,5357,5549,5789,5813,5861,5933]
private def r4 : List Row := [⟨11,11,by decide,by decide⟩,⟨13,10,by decide,by decide⟩,⟨14,10,by decide,by decide⟩,⟨15,9,by decide,by decide⟩,⟨17,6,by decide,by decide⟩,⟨18,8,by decide,by decide⟩,⟨19,5,by decide,by decide⟩,⟨20,2,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨3,13,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨0,8,by decide,by decide⟩,⟨2,7,by decide,by decide⟩,⟨4,6,by decide,by decide⟩]

private def f5 : List Nat := [951,1767,1847,1851,1895,1902]
private def r5 : List Row := [⟨11,11,by decide,by decide⟩,⟨13,10,by decide,by decide⟩,⟨14,10,by decide,by decide⟩,⟨15,9,by decide,by decide⟩,⟨17,7,by decide,by decide⟩,⟨18,8,by decide,by decide⟩,⟨19,4,by decide,by decide⟩,⟨20,2,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨0,12,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨6,10,by decide,by decide⟩,⟨0,8,by decide,by decide⟩,⟨2,7,by decide,by decide⟩,⟨4,6,by decide,by decide⟩]

private def f6 : List Nat := [951,1767,1847,1851,1895,1902,2523,2875,2931,2967,2971,2973,3303,3309,3387,3435,3485,3513,3527,3531,3533,3534,3639,3643,3687,3694,3699,3702,3741,3783,3790,3804,8631,8667,9111,9115,9117,9141,9447,9453,9527,9531,9575,9579,9581,9582,9639,9645,9671,9675,9677,9678,9927,9934,9957,10007,10011,10013,10029,10037,10041,10055,10062,10085,10092,10423,10459,10471,10477,10555,10587,10603,10611,10647,10651,10653,10675,10681,10695,10699,10701,10702,10707,10713,10714,11031,11035,11037,11065,11079,11086,11091,11098,11121,11319,11323,11355,11367,11371,11373,11374,11379,11382,11431,11437,11463,11467,11469,11470,11491,11493,11494,11497,11500,11543,11547,11549,11563,11571,11577,11578,11591,11595,11597,11598,11619,11625,11626,11655,11659,11661,11662,11683,11689,11715,11717,11718,11721,11722,11724,11799,11803,11805,11821,11829,11833,11847,11854,11859,11862,11866,11868,11877,11884,11889,11892,34503,35479,35527,35539,35542,35733,36039,36245,36293,36375,36423,36435,36438,36487,36501,36547,36549,36550,36561,36564,41623,41671,41683,41686,41877,42183,42437,42519,42567,42579,42582,42631,42691,42693,42694,42773,42821,43159,43207,43219,43222,43413,43461,43473,44055,44103,44115,44118,44167,44227,44229,44230,44309,44357,44421,44481,44484,66011,67995,68057,73947,74075,74139,74187,74195,74201,74202,75931,75993,76059,76121,76171,76179,76185,76186,76233,76241,76248,100817,106707,106961,108691,108753,108881,108945,108993,109008]
private def r6 : List Row := [⟨12,10,by decide,by decide⟩,⟨14,8,by decide,by decide⟩,⟨17,5,by decide,by decide⟩,⟨18,7,by decide,by decide⟩,⟨19,3,by decide,by decide⟩,⟨20,5,by decide,by decide⟩,⟨21,2,by decide,by decide⟩,⟨3,12,by decide,by decide⟩,⟨5,10,by decide,by decide⟩,⟨2,14,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨9,7,by decide,by decide⟩,⟨10,6,by decide,by decide⟩,⟨1,7,by decide,by decide⟩]

private def f7 : List Nat := [951,1767,1847,1851,1895,1902,5357,5549,5789,5813,5861,5933,67022,70861]
private def r7 : List Row := [⟨11,11,by decide,by decide⟩,⟨13,10,by decide,by decide⟩,⟨14,10,by decide,by decide⟩,⟨15,8,by decide,by decide⟩,⟨17,7,by decide,by decide⟩,⟨18,8,by decide,by decide⟩,⟨19,4,by decide,by decide⟩,⟨20,2,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨1,11,by decide,by decide⟩,⟨5,11,by decide,by decide⟩,⟨0,8,by decide,by decide⟩,⟨2,7,by decide,by decide⟩,⟨4,6,by decide,by decide⟩]

private def f8 : List Nat := [951,1767,1847,1851,1895,1902]
private def r8 : List Row := [⟨11,11,by decide,by decide⟩,⟨12,10,by decide,by decide⟩,⟨13,10,by decide,by decide⟩,⟨15,9,by decide,by decide⟩,⟨16,8,by decide,by decide⟩,⟨17,5,by decide,by decide⟩,⟨18,5,by decide,by decide⟩,⟨19,8,by decide,by decide⟩,⟨20,4,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨0,14,by decide,by decide⟩,⟨1,13,by decide,by decide⟩,⟨5,9,by decide,by decide⟩]

private def f9 : List Nat := [951,1767,1847,1851,1895,1902,8667,9115,9531,9579,9675,10011,10041,26424,26472]
private def r9 : List Row := [⟨11,11,by decide,by decide⟩,⟨12,10,by decide,by decide⟩,⟨15,9,by decide,by decide⟩,⟨16,8,by decide,by decide⟩,⟨17,5,by decide,by decide⟩,⟨18,7,by decide,by decide⟩,⟨19,3,by decide,by decide⟩,⟨20,4,by decide,by decide⟩,⟨21,4,by decide,by decide⟩,⟨2,11,by decide,by decide⟩,⟨0,14,by decide,by decide⟩,⟨1,13,by decide,by decide⟩]

private def f10 : List Nat := [951,1767,1847,1851,1895,1902,524727,524763,525549,525677,525725,525741,525749,525753,525773]
private def r10 : List Row := [⟨11,11,by decide,by decide⟩,⟨12,10,by decide,by decide⟩,⟨13,10,by decide,by decide⟩,⟨15,9,by decide,by decide⟩,⟨16,8,by decide,by decide⟩,⟨17,6,by decide,by decide⟩,⟨18,5,by decide,by decide⟩,⟨20,4,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨0,14,by decide,by decide⟩,⟨5,9,by decide,by decide⟩,⟨6,8,by decide,by decide⟩,⟨9,10,by decide,by decide⟩,⟨14,5,by decide,by decide⟩,⟨1,9,by decide,by decide⟩]

private def f11 : List Nat := [951,1767,1847,1851,1895,1902,131511,131767,131895,131899,131991,131995,131997,132007,132019,132021,132022,148366,148374,148378,148380,655671,655675]
private def r11 : List Row := [⟨11,11,by decide,by decide⟩,⟨12,10,by decide,by decide⟩,⟨13,9,by decide,by decide⟩,⟨15,8,by decide,by decide⟩,⟨16,8,by decide,by decide⟩,⟨18,5,by decide,by decide⟩,⟨20,4,by decide,by decide⟩,⟨21,1,by decide,by decide⟩,⟨0,14,by decide,by decide⟩,⟨5,9,by decide,by decide⟩,⟨6,11,by decide,by decide⟩,⟨10,7,by decide,by decide⟩,⟨7,12,by decide,by decide⟩,⟨9,10,by decide,by decide⟩,⟨10,9,by decide,by decide⟩,⟨14,5,by decide,by decide⟩]

private def fronts (w : Nat) : List Nat :=
  if w = 6003255 then f0 else
  if w = 6003259 then f1 else
  if w = 7033703 then f2 else
  if w = 7220461 then f3 else
  if w = 7452855 then f4 else
  if w = 7461431 then f5 else
  if w = 7562603 then f6 else
  if w = 7576119 then f7 else
  if w = 7744743 then f8 else
  if w = 7744749 then f9 else
  if w = 7744967 then f10 else
  if w = 7769799 then f11 else
  []

private def rows (w : Nat) : List Row :=
  if w = 6003255 then r0 else
  if w = 6003259 then r1 else
  if w = 7033703 then r2 else
  if w = 7220461 then r3 else
  if w = 7452855 then r4 else
  if w = 7461431 then r5 else
  if w = 7562603 then r6 else
  if w = 7576119 then r7 else
  if w = 7744743 then r8 else
  if w = 7744749 then r9 else
  if w = 7744967 then r10 else
  if w = 7769799 then r11 else
  []


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem complete_tails : validMasks 23 14 = listed tails := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem complete_fronts : tails.all (fun w => decide (viable 8 w (rows w) = listed (fronts w))) = true := by decide +kernel

def catalogue : List Nat := tails.flatMap (fun w => (fronts w).map (fun a => a+2^22*w))

/-- All 643 physical 22-point words whose final 23 sites contain fourteen points. -/
theorem covered {s : Nat → Bool} (free : Free s 45) (overall : count s 0 45 = 22)
    (right : count s 22 23 = 14) : mask s 0 45 ∈ catalogue := by
  let w := mask s 22 23
  have found : w ∈ tails := whole_tail free right tails complete_tails
  have split := count_append s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at split
  have early : count s 0 22 = 8 := by omega
  have eq : viable 8 w (rows w) = listed (fronts w) := of_decide_eq_true (List.all_eq_true.mp complete_fronts w found)
  have part := fibre free (w := w) (show mask s 22 23 = w from rfl) early (rows w) (fronts w) eq
  exact List.mem_flatMap.mpr ⟨w,found,lift (show mask s 22 23 = w from rfl) (fronts w) part⟩

#print axioms covered
end Erdos142Interval90.LeftTierFourteen
