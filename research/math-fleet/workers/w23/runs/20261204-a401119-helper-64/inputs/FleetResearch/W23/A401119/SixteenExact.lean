import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.EightExact
import Mathlib

/- The sixty numeric rows are exact selections from the full degree-sixteen
restriction archive, which uses the polynomial basis for X^16+X^5+X^3+X^2+1.
Archived source object: b382d718eed5fb5a99fd40592d423934a7b05056.
Every power and list cardinality used in this module is checked by the kernel. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def packed16WitnessRows (i : Fin 6) (j : Fin 10) : ℕ × ℕ × List ℕ :=
  ![![(127,23462,[342,1662,1832]), (191,28883,[594,966,3826]), (223,10209,[2132,6460,6506]), (239,2978,[1460,1642,5186]), (247,38436,[3056,4362,4384]), (251,18819,[72,1122,7092]), (509,55317,[3082,4924,5894]), (637,60632,[1722,2236,4710]), (701,46158,[1006,1012,4428]), (733,63657,[634,1778,3598])],
    ![(749,10105,[1464,5592,6534]), (757,6089,[1454,2742,2880]), (761,33045,[212,588,4138]), (1019,16402,[392,1434,1842]), (1147,7095,[2052,2458,4316]), (1211,42362,[298,1818,2246]), (1243,5039,[1070,3900,4492]), (1259,37973,[364,2040,3626]), (1267,4867,[3618,3812,4660]), (1271,1,[0,1488,2050])],
    ![(1273,17426,[3044,3414,5398]), (1721,34555,[1062,4560,5694]), (1753,13263,[546,3328,6824]), (1769,51076,[1436,2028,6826]), (1781,12541,[60,1170,6436]), (2039,824,[1586,2662,7450]), (2167,47209,[1112,1114,1490]), (2231,569,[38,714,1094]), (2279,42146,[372,2796,6752]), (2287,64534,[3534,5528,5580])],
    ![(2291,37993,[3578,4850,7860]), (2293,35577,[92,1440,3460]), (2549,8705,[1144,3916,4476]), (2741,3342,[2370,6470,7728]), (2789,40377,[1122,2396,4862]), (2801,43511,[896,5724,9760]), (2803,24167,[3402,4670,4964]), (3059,36202,[2238,4820,6776]), (3283,64809,[988,3584,5470]), (3761,22491,[1832,4610,5342])],
    ![(3793,19475,[2730,3284,4450]), (3817,63986,[392,1722,1868]), (4079,54203,[1484,2808,4262]), (4717,29589,[4102,4288,4600]), (4781,38117,[1328,3902,8032]), (4829,62862,[3684,3852,6648]), (4843,28761,[3534,4984,7390]), (5227,50711,[1468,3726,3882]), (5323,38886,[1214,3276,4150]), (5609,33399,[596,2126,3148])],
    ![(5737,53000,[798,4380,4636]), (5861,65012,[3680,4538,5092]), (6343,57059,[1460,3210,6680]), (6359,40240,[6474,6758,7214]), (6373,20136,[442,3526,4818]), (6629,1424,[1026,4070,4084]), (6821,35886,[3632,6694,8606]), (6869,36885,[926,4396,9318]), (7897,43262,[2164,2486,2750]), (10933,26115,[1102,1110,6452])]] i j

def packed16RowCheck (i : Fin 6) (j : Fin 10) : Bool :=
  let row := packed16WitnessRows i j
  packedCollisionCheck 16 45 16 row.1 row.2.1 row.2.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_0 : ∀ j : Fin 10, packed16RowCheck 0 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_1 : ∀ j : Fin 10, packed16RowCheck 1 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_2 : ∀ j : Fin 10, packed16RowCheck 2 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_3 : ∀ j : Fin 10, packed16RowCheck 3 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_4 : ∀ j : Fin 10, packed16RowCheck 4 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_5 : ∀ j : Fin 10, packed16RowCheck 5 j = true := by
  decide +kernel

theorem packed16_sixty_exclusions (i : Fin 6) (j : Fin 10) :
    6≤diffUnif 16 (packed16WitnessRows i j).1 := by
  apply packed16_collision_six (b := (packed16WitnessRows i j).2.1)
    (xs := (packed16WitnessRows i j).2.2)
  change packed16RowCheck i j = true
  fin_cases i
  · exact packed16_witness_block_0 j
  · exact packed16_witness_block_1 j
  · exact packed16_witness_block_2 j
  · exact packed16_witness_block_3 j
  · exact packed16_witness_block_4 j
  · exact packed16_witness_block_5 j

end

section

open OMA.S_oeis_a401119

theorem sixteen_agreement_exclusions :
    4 < diffUnif 16 253 ∧ 4 < diffUnif 16 763 ∧ 4 < diffUnif 16 1783 ∧ 4 < diffUnif 16 3823 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 253) (g := 771)
      (by decide) (by decide) 10 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((771+1)*771 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 763) (g := 1285)
      (by decide) (by decide) 11 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((1285+1)*1285 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 1783) (g := 771)
      (by decide) (by decide) 12 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((771+1)*771 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 3823) (g := 4369)
      (by decide) (by decide) 13 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((4369+1)*4369 ≤ (2^16-1)*4)) hbad

def sixteenWitnessBlock (i : Fin 64) : Fin 6 := ⟨(i.val-4)/10%6,Nat.mod_lt _ (by decide)⟩

def sixteenWitnessOffset (i : Fin 64) : Fin 10 := ⟨(i.val-4)%10,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 5000 in
theorem sixteen_core_row_lookup : ∀ i : Fin 64,
    sixteenBadRep i=253 ∨ sixteenBadRep i=763 ∨ sixteenBadRep i=1783 ∨ sixteenBadRep i=3823 ∨
    sixteenBadRep i=(packed16WitnessRows (sixteenWitnessBlock i) (sixteenWitnessOffset i)).1 := by
  decide +kernel

theorem sixteen_all_exclusions (i : Fin 64) : 4 < diffUnif 16 (sixteenBadRep i) := by
  obtain ⟨h1,h2,h3,h4⟩ := sixteen_agreement_exclusions
  rcases sixteen_core_row_lookup i with h | h | h | h | h
  · rw [h]; exact h1
  · rw [h]; exact h2
  · rw [h]; exact h3
  · rw [h]; exact h4
  · rw [h]
    exact lt_of_lt_of_le (by decide : 4<6) (packed16_sixty_exclusions _ _)

theorem dimension_sixteen_exact : a 16=1 := sixteen_exact_of_exclusions sixteen_all_exclusions

theorem unique_inverse_projection_mod_65535 {n d : ℕ} (hn : 0<n) (hn16 : 16∣n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 16 (d%65535) = orbit 16 65534 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hn16 dimension_sixteen_exact hd

theorem canonical_minus_one_mod_65535 {n d : ℕ} (hn : 0<n) (hn16 : 16∣n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=65535*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) hn16 dimension_sixteen_exact hd

end

end MathFleet.W23.A401119
