import RankBlocks

/-!
# Verified odd-sieve rank table for the first two forward slopes

The rank block primitive is based on @tushargupta-hy's segmented sieve.
These are W854's independent strict-rank certificates for the four-slope
forward reduction by @Wrosoly.
-/

namespace W854.SmallRanks
open H2Masks H2SegT H2TargetOrd H2TargetRank W854.RankBlocks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def primesTable : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697]

theorem primesTable_eq : primesTable = primes 9700 := by decide +kernel

theorem primeList : PrimeList (9701 - 1) primesTable := by
  rw [primesTable_eq]
  exact primes_ok (by decide) (by decide)

theorem basePrimes : Nat.primeCounting (9701-1) = 1197 :=
  (primeCount_list primeList).trans (by decide)

abbrev Checked (start base : ℕ) (queries : List (ℕ × ℕ)) : Prop :=
  validRows 262144 (segTab start 262144 primesTable) base queries = true

theorem boundary {start base stop endCount : ℕ} {queries : List (ℕ × ℕ)}
    (anchor : Fc 9701 start = base) (ok : Checked start base queries)
    (row : (262144, endCount) ∈ queries := by decide)
    (index : start + 262144 = stop := by decide) : Fc 9701 stop = endCount := by
  rw [← index]
  exact readBlock primeList (by decide) (by decide) anchor ok (262144, endCount) row

theorem point {start base arg n : ℕ} {queries : List (ℕ × ℕ)} (t f : ℕ)
    (anchor : Fc 9701 start = base) (ok : Checked start base queries)
    (row : (t, f) ∈ queries := by decide)
    (index : start + t = arg / 2 := by decide) (pos : 0 < arg := by decide)
    (lower : 9701 ≤ arg := by decide) (upper : arg - 1 < 9701^2 := by decide)
    (count : f + 1197 - 1 = n := by decide) : Nat.primeCounting' arg = n := by
  have hf : Fc 9701 (arg / 2) = f := index ▸ readBlock primeList (by decide) (by decide)
    anchor ok (t, f) row
  exact (strictRank (k := 9701) (by decide) pos upper lower hf basePrimes).trans count

theorem boundary0 : Fc 9701 0 = 0 := by simp [Fc]

def q0 : List (ℕ × ℕ) := [(143083,23735),(262144,42194)]
theorem ok0 : Checked 0 0 q0 := by decide +kernel
theorem boundary1 : Fc 9701 262144 = 42194 := boundary boundary0 ok0

def q1 : List (ℕ × ℕ) := [(80387,54242),(262144,80829)]
theorem ok1 : Checked 262144 42194 q1 := by decide +kernel
theorem boundary2 : Fc 9701 524288 = 80829 := boundary boundary1 ok1

def q2 : List (ℕ × ℕ) := [(62299,89795),(262144,118072)]
theorem ok2 : Checked 524288 80829 q2 := by decide +kernel
theorem boundary3 : Fc 9701 786432 = 118072 := boundary boundary2 ok2

def q3 : List (ℕ × ℕ) := [(17734,120537),(84579,129843),(262144,154415)]
theorem ok3 : Checked 786432 118072 q3 := by decide +kernel
theorem boundary4 : Fc 9701 1048576 = 154415 := boundary boundary3 ok3

def q4 : List (ℕ × ℕ) := [(142819,173925),(262144,190112)]
theorem ok4 : Checked 1048576 154415 q4 := by decide +kernel
theorem boundary5 : Fc 9701 1310720 = 190112 := boundary boundary4 ok4

def q5 : List (ℕ × ℕ) := [(233331,221508),(262144,225353)]
theorem ok5 : Checked 1310720 190112 q5 := by decide +kernel
theorem boundary6 : Fc 9701 1572864 = 225353 := boundary boundary5 ok5

def q6 : List (ℕ × ℕ) := [(262144,260182)]
theorem ok6 : Checked 1572864 225353 q6 := by decide +kernel
theorem boundary7 : Fc 9701 1835008 = 260182 := boundary boundary6 ok6

def q7 : List (ℕ × ℕ) := [(3888,260717),(89707,272090),(262144,294751)]
theorem ok7 : Checked 1835008 260182 q7 := by decide +kernel
theorem boundary8 : Fc 9701 2097152 = 294751 := boundary boundary7 ok7

def q8 : List (ℕ × ℕ) := [(232219,325050),(262144,328981)]
theorem ok8 : Checked 2097152 294751 q8 := by decide +kernel
theorem boundary9 : Fc 9701 2359296 = 328981 := boundary boundary8 ok8

def q9 : List (ℕ × ℕ) := [(262144,362999)]
theorem ok9 : Checked 2359296 328981 q9 := by decide +kernel
theorem boundary10 : Fc 9701 2621440 = 362999 := boundary boundary9 ok9

def q10 : List (ℕ × ℕ) := [(131611,380000),(262144,396710)]
theorem ok10 : Checked 2621440 362999 q10 := by decide +kernel
theorem boundary11 : Fc 9701 2883584 = 396710 := boundary boundary10 ok10

def q11 : List (ℕ × ℕ) := [(146842,415554),(262144,430306)]
theorem ok11 : Checked 2883584 396710 q11 := by decide +kernel
theorem boundary12 : Fc 9701 3145728 = 430306 := boundary boundary11 ok11

def q12 : List (ℕ × ℕ) := [(46923,436282),(262144,463685)]
theorem ok12 : Checked 3145728 430306 q12 := by decide +kernel
theorem boundary13 : Fc 9701 3407872 = 463685 := boundary boundary12 ok12

def q13 : List (ℕ × ℕ) := [(235035,493563),(262144,496981)]
theorem ok13 : Checked 3407872 463685 q13 := by decide +kernel
theorem boundary14 : Fc 9701 3670016 = 496981 := boundary boundary13 ok13

def q14 : List (ℕ × ℕ) := [(262144,530056)]
theorem ok14 : Checked 3670016 496981 q14 := by decide +kernel
theorem boundary15 : Fc 9701 3932160 = 530056 := boundary boundary14 ok14

def q15 : List (ℕ × ℕ) := [(168995,551264),(262144,562967)]
theorem ok15 : Checked 3932160 530056 q15 := by decide +kernel
theorem boundary16 : Fc 9701 4194304 = 562967 := boundary boundary15 ok15

def q16 : List (ℕ × ℕ) := [(152237,582086),(262144,595820)]
theorem ok16 : Checked 4194304 562967 q16 := by decide +kernel
theorem boundary17 : Fc 9701 4456448 = 595820 := boundary boundary16 ok16

def q17 : List (ℕ × ℕ) := [(106315,609045),(262144,628490)]
theorem ok17 : Checked 4456448 595820 q17 := by decide +kernel
theorem boundary18 : Fc 9701 4718592 = 628490 := boundary boundary17 ok17

def q18 : List (ℕ × ℕ) := [(262144,661030)]
theorem ok18 : Checked 4718592 628490 q18 := by decide +kernel
theorem boundary19 : Fc 9701 4980736 = 661030 := boundary boundary18 ok18

def q19 : List (ℕ × ℕ) := [(44275,666515),(262144,693520)]
theorem ok19 : Checked 4980736 661030 q19 := by decide +kernel
theorem boundary20 : Fc 9701 5242880 = 693520 := boundary boundary19 ok19

def q20 : List (ℕ × ℕ) := [(241891,723460),(262144,725932)]
theorem ok20 : Checked 5242880 693520 q20 := by decide +kernel
theorem boundary21 : Fc 9701 5505024 = 725932 := boundary boundary20 ok20

def q21 : List (ℕ × ℕ) := [(257039,757559),(262144,758205)]
theorem ok21 : Checked 5505024 725932 q21 := by decide +kernel
theorem boundary22 : Fc 9701 5767168 = 758205 := boundary boundary21 ok21

def q22 : List (ℕ × ℕ) := [(173163,779535),(262144,790456)]
theorem ok22 : Checked 5767168 758205 q22 := by decide +kernel
theorem boundary23 : Fc 9701 6029312 = 790456 := boundary boundary22 ok22

def q23 : List (ℕ × ℕ) := [(262144,822553)]
theorem ok23 : Checked 6029312 790456 q23 := by decide +kernel
theorem boundary24 : Fc 9701 6291456 = 822553 := boundary boundary23 ok23

def q24 : List (ℕ × ℕ) := [(97475,834544),(262144,854536)]
theorem ok24 : Checked 6291456 822553 q24 := by decide +kernel
theorem boundary25 : Fc 9701 6553600 = 854536 := boundary boundary24 ok24

def q25 : List (ℕ × ℕ) := [(262144,886446)]
theorem ok25 : Checked 6553600 854536 q25 := by decide +kernel
theorem boundary26 : Fc 9701 6815744 = 886446 := boundary boundary25 ok25

def q26 : List (ℕ × ℕ) := [(13259,888070),(262144,918356)]
theorem ok26 : Checked 6815744 886446 q26 := by decide +kernel
theorem boundary27 : Fc 9701 7077888 = 918356 := boundary boundary26 ok26

def q27 : List (ℕ × ℕ) := [(175695,939700),(179323,940137),(262144,950155)]
theorem ok27 : Checked 7077888 918356 q27 := by decide +kernel
theorem boundary28 : Fc 9701 7340032 = 950155 := boundary boundary27 ok27

def q28 : List (ℕ × ℕ) := [(262144,981833)]
theorem ok28 : Checked 7340032 950155 q28 := by decide +kernel
theorem boundary29 : Fc 9701 7602176 = 981833 := boundary boundary28 ok28

def q29 : List (ℕ × ℕ) := [(71571,990525),(262144,1013537)]
theorem ok29 : Checked 7602176 981833 q29 := by decide +kernel
theorem boundary30 : Fc 9701 7864320 = 1013537 := boundary boundary29 ok29

def q30 : List (ℕ × ℕ) := [(212531,1039158),(262144,1045128)]
theorem ok30 : Checked 7864320 1013537 q30 := by decide +kernel
theorem boundary31 : Fc 9701 8126464 = 1045128 := boundary boundary30 ok30

def q31 : List (ℕ × ℕ) := [(262144,1076675)]
theorem ok31 : Checked 8126464 1045128 q31 := by decide +kernel
theorem boundary32 : Fc 9701 8388608 = 1076675 := boundary boundary31 ok31

def q32 : List (ℕ × ℕ) := [(77307,1085958),(262144,1108180)]
theorem ok32 : Checked 8388608 1076675 q32 := by decide +kernel
theorem boundary33 : Fc 9701 8650752 = 1108180 := boundary boundary32 ok32

def q33 : List (ℕ × ℕ) := [(151030,1126406),(189563,1130995),(262144,1139683)]
theorem ok33 : Checked 8650752 1108180 q33 := by decide +kernel
theorem boundary34 : Fc 9701 8912896 = 1139683 := boundary boundary33 ok33

def q34 : List (ℕ × ℕ) := [(262144,1171071)]
theorem ok34 : Checked 8912896 1139683 q34 := by decide +kernel
theorem boundary35 : Fc 9701 9175040 = 1171071 := boundary boundary34 ok34

def q35 : List (ℕ × ℕ) := [(25571,1174094),(262144,1202373)]
theorem ok35 : Checked 9175040 1171071 q35 := by decide +kernel
theorem boundary36 : Fc 9701 9437184 = 1202373 := boundary boundary35 ok35

def q36 : List (ℕ × ℕ) := [(108219,1215255),(262144,1233602)]
theorem ok36 : Checked 9437184 1202373 q36 := by decide +kernel
theorem boundary37 : Fc 9701 9699328 = 1233602 := boundary boundary36 ok36

def q37 : List (ℕ × ℕ) := [(175363,1254444),(262144,1264815)]
theorem ok37 : Checked 9699328 1233602 q37 := by decide +kernel
theorem boundary38 : Fc 9701 9961472 = 1264815 := boundary boundary37 ok37

def q38 : List (ℕ × ℕ) := [(226731,1291767),(262144,1295910)]
theorem ok38 : Checked 9961472 1264815 q38 := by decide +kernel
theorem boundary39 : Fc 9701 10223616 = 1295910 := boundary boundary38 ok38

def q39 : List (ℕ × ℕ) := [(165167,1315611),(262144,1327034)]
theorem ok39 : Checked 10223616 1295910 q39 := by decide +kernel
theorem boundary40 : Fc 9701 10485760 = 1327034 := boundary boundary39 ok39

def q40 : List (ℕ × ℕ) := [(1027,1327162),(262144,1358186)]
theorem ok40 : Checked 10485760 1327034 q40 := by decide +kernel
theorem boundary41 : Fc 9701 10747904 = 1358186 := boundary boundary40 ok40

def q41 : List (ℕ × ℕ) := [(22043,1360743),(262144,1389243)]
theorem ok41 : Checked 10747904 1358186 q41 := by decide +kernel
theorem boundary42 : Fc 9701 11010048 = 1389243 := boundary boundary41 ok41

def q42 : List (ℕ × ℕ) := [(28547,1392651),(262144,1420088)]
theorem ok42 : Checked 11010048 1389243 q42 := by decide +kernel
theorem boundary43 : Fc 9701 11272192 = 1420088 := boundary boundary42 ok42

def q43 : List (ℕ × ℕ) := [(21667,1422692),(261995,1451101),(262144,1451117)]
theorem ok43 : Checked 11272192 1420088 q43 := by decide +kernel
theorem boundary44 : Fc 9701 11534336 = 1451117 := boundary boundary43 ok43

def q44 : List (ℕ × ℕ) := [(227123,1477861),(262144,1481977)]
theorem ok44 : Checked 11534336 1451117 q44 := by decide +kernel
theorem boundary45 : Fc 9701 11796480 = 1481977 := boundary boundary44 ok44

def q45 : List (ℕ × ℕ) := [(179059,1503052),(200545,1505572),(262144,1512826)]
theorem ok45 : Checked 11796480 1481977 q45 := by decide +kernel
theorem boundary46 : Fc 9701 12058624 = 1512826 := boundary boundary45 ok45

def q46 : List (ℕ × ℕ) := [(118443,1526817),(262144,1543682)]
theorem ok46 : Checked 12058624 1512826 q46 := by decide +kernel
theorem boundary47 : Fc 9701 12320768 = 1543682 := boundary boundary46 ok46

def q47 : List (ℕ × ℕ) := [(46419,1549211),(225571,1570185),(262144,1574465)]
theorem ok47 : Checked 12320768 1543682 q47 := by decide +kernel
theorem boundary48 : Fc 9701 12582912 = 1574465 := boundary boundary47 ok47

def q48 : List (ℕ × ℕ) := [(131219,1589744),(262144,1605114)]
theorem ok48 : Checked 12582912 1574465 q48 := by decide +kernel
theorem boundary49 : Fc 9701 12845056 = 1605114 := boundary boundary48 ok48

def q49 : List (ℕ × ℕ) := [(25547,1608113),(172499,1625372),(262144,1635858)]
theorem ok49 : Checked 12845056 1605114 q49 := by decide +kernel
theorem boundary50 : Fc 9701 13107200 = 1635858 := boundary boundary49 ok49

def q50 : List (ℕ × ℕ) := [(48427,1641503),(177475,1656694),(262144,1666580)]
theorem ok50 : Checked 13107200 1635858 q50 := by decide +kernel
theorem boundary51 : Fc 9701 13369344 = 1666580 := boundary boundary50 ok50

def q51 : List (ℕ × ℕ) := [(36859,1670850),(150107,1684125),(242350,1694928),(256307,1696551),(262144,1697220)]
theorem ok51 : Checked 13369344 1666580 q51 := by decide +kernel
theorem boundary52 : Fc 9701 13631488 = 1697220 := boundary boundary51 ok51

def q52 : List (ℕ × ℕ) := [(93571,1708151),(186371,1719012),(262144,1727844)]
theorem ok52 : Checked 13631488 1697220 q52 := by decide +kernel
theorem boundary53 : Fc 9701 13893632 = 1727844 := boundary boundary52 ok52

def q53 : List (ℕ × ℕ) := [(11115,1729140),(92139,1738603),(167843,1747400),(238219,1755619),(262144,1758455)]
theorem ok53 : Checked 13893632 1727844 q53 := by decide +kernel
theorem boundary54 : Fc 9701 14155776 = 1758455 := boundary boundary53 ok53

def q54 : List (ℕ × ℕ) := [(41827,1763297),(103251,1770478),(160699,1777177),(214291,1783405),(262144,1788912)]
theorem ok54 : Checked 14155776 1758455 q54 := by decide +kernel
theorem boundary55 : Fc 9701 14417920 = 1788912 := boundary boundary54 ok54

def q55 : List (ℕ × ℕ) := [(1971,1789144),(47883,1794524),(90923,1799508),(130795,1804127),(167747,1808393),(201875,1812326),(233339,1816044),(262144,1819449)]
theorem ok55 : Checked 14417920 1788912 q55 := by decide +kernel
theorem boundary56 : Fc 9701 14680064 = 1819449 := boundary boundary55 ok55

def q56 : List (ℕ × ℕ) := [(939,1819561),(29075,1822790),(54907,1825743),(78531,1828497),(100563,1831061),(121075,1833460),(140267,1835681),(158035,1837763),(174691,1839711),(190275,1841563),(205091,1843212),(218283,1844733),(230451,1846134),(241659,1847440),(252107,1848699),(262144,1849884)]
theorem ok56 : Checked 14680064 1819449 q56 := by decide +kernel
theorem boundary57 : Fc 9701 14942208 = 1849884 := boundary boundary56 ok56

def q57 : List (ℕ × ℕ) := [(35,1849887),(9539,1851005),(18483,1852038),(26747,1853012),(34539,1853955),(42083,1854816),(48971,1855614),(55355,1856377),(61459,1857097),(67219,1857786),(72731,1858424),(77835,1859015),(82563,1859568),(86987,1860075),(91043,1860554),(94875,1860998),(98427,1861426),(101851,1861849),(105235,1862237),(108339,1862587),(111139,1862900),(113643,1863188),(115947,1863441),(117971,1863695),(120003,1863916),(121771,1864132),(123499,1864344),(125195,1864547),(126819,1864736),(128331,1864903),(129667,1865078),(131067,1865248),(132427,1865413),(133747,1865557),(134899,1865686),(135931,1865802),(136859,1865921),(137811,1866024),(138635,1866110),(139323,1866186),(139931,1866253),(140467,1866309),(140915,1866357),(141299,1866404),(141675,1866449),(142035,1866488),(142347,1866515),(142563,1866547),(142819,1866580),(143083,1866611),(143331,1866638),(143547,1866665),(143763,1866690),(143963,1866718),(144187,1866748),(144427,1866765),(144563,1866780),(144683,1866798),(144827,1866818),(144987,1866837),(145139,1866856),(145291,1866870),(145403,1866883),(145507,1866895),(145603,1866903),(145667,1866911),(145731,1866919),(145795,1866928),(145867,1866939),(145955,1866946),(146011,1866956),(146091,1866968),(146187,1866980),(146283,1866987),(146339,1866994),(146395,1866999),(146435,1867005),(146483,1867009),(146515,1867013),(146547,1867021),(146611,1867031),(146691,1867040),(146763,1867048),(146827,1867056),(146891,1867059),(146915,1867061),(146931,1867063),(146947,1867065),(146963,1867067),(146979,1867069),(146995,1867071),(147011,1867074),(147035,1867079),(147075,1867084),(147115,1867089),(147155,1867095),(147203,1867102),(147259,1867108),(147307,1867112),(147339,1867114),(147355,1867116),(147371,1867119),(147395,1867122),(147419,1867123),(147427,1867124),(147435,1867125),(262144,1880524)]
theorem ok57 : Checked 14942208 1849884 q57 := by decide +kernel
theorem boundary58 : Fc 9701 15204352 = 1880524 := boundary boundary57 ok57

def q58 : List (ℕ × ℕ) := [(16868,1882394),(262144,1910958)]
theorem ok58 : Checked 15204352 1880524 q58 := by decide +kernel
theorem boundary59 : Fc 9701 15466496 = 1910958 := boundary boundary58 ok58

def q59 : List (ℕ × ℕ) := [(262144,1941188)]
theorem ok59 : Checked 15466496 1910958 q59 := by decide +kernel
theorem boundary60 : Fc 9701 15728640 = 1941188 := boundary boundary59 ok59

def q60 : List (ℕ × ℕ) := [(262144,1971545)]
theorem ok60 : Checked 15728640 1941188 q60 := by decide +kernel
theorem boundary61 : Fc 9701 15990784 = 1971545 := boundary boundary60 ok60

def q61 : List (ℕ × ℕ) := [(262144,2001895)]
theorem ok61 : Checked 15990784 1971545 q61 := by decide +kernel
theorem boundary62 : Fc 9701 16252928 = 2001895 := boundary boundary61 ok61

def q62 : List (ℕ × ℕ) := [(262144,2032203)]
theorem ok62 : Checked 16252928 2001895 q62 := by decide +kernel
theorem boundary63 : Fc 9701 16515072 = 2032203 := boundary boundary62 ok62

def q63 : List (ℕ × ℕ) := [(262144,2062493)]
theorem ok63 : Checked 16515072 2032203 q63 := by decide +kernel
theorem boundary64 : Fc 9701 16777216 = 2062493 := boundary boundary63 ok63

def q64 : List (ℕ × ℕ) := [(37465,2066793),(262144,2092666)]
theorem ok64 : Checked 16777216 2062493 q64 := by decide +kernel
theorem boundary65 : Fc 9701 17039360 = 2092666 := boundary boundary64 ok64

def q65 : List (ℕ × ℕ) := [(262144,2122776)]
theorem ok65 : Checked 17039360 2092666 q65 := by decide +kernel
theorem boundary66 : Fc 9701 17301504 = 2122776 := boundary boundary65 ok65

def q66 : List (ℕ × ℕ) := [(262144,2152856)]
theorem ok66 : Checked 17301504 2122776 q66 := by decide +kernel
theorem boundary67 : Fc 9701 17563648 = 2152856 := boundary boundary66 ok66

def q67 : List (ℕ × ℕ) := [(262144,2183059)]
theorem ok67 : Checked 17563648 2152856 q67 := by decide +kernel
theorem boundary68 : Fc 9701 17825792 = 2183059 := boundary boundary67 ok67

def q68 : List (ℕ × ℕ) := [(262144,2213159)]
theorem ok68 : Checked 17825792 2183059 q68 := by decide +kernel
theorem boundary69 : Fc 9701 18087936 = 2213159 := boundary boundary68 ok68

def q69 : List (ℕ × ℕ) := [(262144,2243285)]
theorem ok69 : Checked 18087936 2213159 q69 := by decide +kernel
theorem boundary70 : Fc 9701 18350080 = 2243285 := boundary boundary69 ok69

def q70 : List (ℕ × ℕ) := [(31992,2246960),(262144,2273387)]
theorem ok70 : Checked 18350080 2243285 q70 := by decide +kernel
theorem boundary71 : Fc 9701 18612224 = 2273387 := boundary boundary70 ok70

def q71 : List (ℕ × ℕ) := [(262144,2303459)]
theorem ok71 : Checked 18612224 2273387 q71 := by decide +kernel
theorem boundary72 : Fc 9701 18874368 = 2303459 := boundary boundary71 ok71

def q72 : List (ℕ × ℕ) := [(262144,2333522)]
theorem ok72 : Checked 18874368 2303459 q72 := by decide +kernel
theorem boundary73 : Fc 9701 19136512 = 2333522 := boundary boundary72 ok72

def q73 : List (ℕ × ℕ) := [(262144,2363593)]
theorem ok73 : Checked 19136512 2333522 q73 := by decide +kernel
theorem boundary74 : Fc 9701 19398656 = 2363593 := boundary boundary73 ok73

def q74 : List (ℕ × ℕ) := [(262144,2393694)]
theorem ok74 : Checked 19398656 2363593 q74 := by decide +kernel
theorem boundary75 : Fc 9701 19660800 = 2393694 := boundary boundary74 ok74

def q75 : List (ℕ × ℕ) := [(252692,2422626),(262144,2423711)]
theorem ok75 : Checked 19660800 2393694 q75 := by decide +kernel
theorem boundary76 : Fc 9701 19922944 = 2423711 := boundary boundary75 ok75

def q76 : List (ℕ × ℕ) := [(262144,2453662)]
theorem ok76 : Checked 19922944 2423711 q76 := by decide +kernel
theorem boundary77 : Fc 9701 20185088 = 2453662 := boundary boundary76 ok76

def q77 : List (ℕ × ℕ) := [(262144,2483579)]
theorem ok77 : Checked 20185088 2453662 q77 := by decide +kernel
theorem boundary78 : Fc 9701 20447232 = 2483579 := boundary boundary77 ok77

def q78 : List (ℕ × ℕ) := [(262144,2513398)]
theorem ok78 : Checked 20447232 2483579 q78 := by decide +kernel
theorem boundary79 : Fc 9701 20709376 = 2513398 := boundary boundary78 ok78

def q79 : List (ℕ × ℕ) := [(262144,2543205)]
theorem ok79 : Checked 20709376 2513398 q79 := by decide +kernel
theorem boundary80 : Fc 9701 20971520 = 2543205 := boundary boundary79 ok79

def q80 : List (ℕ × ℕ) := [(262144,2573101)]
theorem ok80 : Checked 20971520 2543205 q80 := by decide +kernel
theorem boundary81 : Fc 9701 21233664 = 2573101 := boundary boundary80 ok80

def q81 : List (ℕ × ℕ) := [(172989,2592813),(262144,2602857)]
theorem ok81 : Checked 21233664 2573101 q81 := by decide +kernel
theorem boundary82 : Fc 9701 21495808 = 2602857 := boundary boundary81 ok81

def q82 : List (ℕ × ℕ) := [(262144,2632709)]
theorem ok82 : Checked 21495808 2602857 q82 := by decide +kernel
theorem boundary83 : Fc 9701 21757952 = 2632709 := boundary boundary82 ok82

def q83 : List (ℕ × ℕ) := [(262144,2662459)]
theorem ok83 : Checked 21757952 2632709 q83 := by decide +kernel
theorem boundary84 : Fc 9701 22020096 = 2662459 := boundary boundary83 ok83

def q84 : List (ℕ × ℕ) := [(262144,2692197)]
theorem ok84 : Checked 22020096 2662459 q84 := by decide +kernel
theorem boundary85 : Fc 9701 22282240 = 2692197 := boundary boundary84 ok84

def q85 : List (ℕ × ℕ) := [(262144,2722066)]
theorem ok85 : Checked 22282240 2692197 q85 := by decide +kernel
theorem boundary86 : Fc 9701 22544384 = 2722066 := boundary boundary85 ok85

def q86 : List (ℕ × ℕ) := [(262144,2751928)]
theorem ok86 : Checked 22544384 2722066 q86 := by decide +kernel
theorem boundary87 : Fc 9701 22806528 = 2751928 := boundary boundary86 ok86

def q87 : List (ℕ × ℕ) := [(46714,2757213),(262144,2781609)]
theorem ok87 : Checked 22806528 2751928 q87 := by decide +kernel
theorem boundary88 : Fc 9701 23068672 = 2781609 := boundary boundary87 ok87

def q88 : List (ℕ × ℕ) := [(262144,2811313)]
theorem ok88 : Checked 23068672 2781609 q88 := by decide +kernel
theorem boundary89 : Fc 9701 23330816 = 2811313 := boundary boundary88 ok88

def q89 : List (ℕ × ℕ) := [(262144,2840995)]
theorem ok89 : Checked 23330816 2811313 q89 := by decide +kernel
theorem boundary90 : Fc 9701 23592960 = 2840995 := boundary boundary89 ok89

def q90 : List (ℕ × ℕ) := [(262144,2870574)]
theorem ok90 : Checked 23592960 2840995 q90 := by decide +kernel
theorem boundary91 : Fc 9701 23855104 = 2870574 := boundary boundary90 ok90

def q91 : List (ℕ × ℕ) := [(262144,2900111)]
theorem ok91 : Checked 23855104 2870574 q91 := by decide +kernel
theorem boundary92 : Fc 9701 24117248 = 2900111 := boundary boundary91 ok91

def q92 : List (ℕ × ℕ) := [(133394,2915220),(262144,2929687)]
theorem ok92 : Checked 24117248 2900111 q92 := by decide +kernel
theorem boundary93 : Fc 9701 24379392 = 2929687 := boundary boundary92 ok92

def q93 : List (ℕ × ℕ) := [(262144,2959342)]
theorem ok93 : Checked 24379392 2929687 q93 := by decide +kernel
theorem boundary94 : Fc 9701 24641536 = 2959342 := boundary boundary93 ok93

def q94 : List (ℕ × ℕ) := [(262144,2989039)]
theorem ok94 : Checked 24641536 2959342 q94 := by decide +kernel
theorem boundary95 : Fc 9701 24903680 = 2989039 := boundary boundary94 ok94

def q95 : List (ℕ × ℕ) := [(262144,3018619)]
theorem ok95 : Checked 24903680 2989039 q95 := by decide +kernel
theorem boundary96 : Fc 9701 25165824 = 3018619 := boundary boundary95 ok95

def q96 : List (ℕ × ℕ) := [(262144,3048229)]
theorem ok96 : Checked 25165824 3018619 q96 := by decide +kernel
theorem boundary97 : Fc 9701 25427968 = 3048229 := boundary boundary96 ok96

def q97 : List (ℕ × ℕ) := [(165734,3066812),(262144,3077706)]
theorem ok97 : Checked 25427968 3048229 q97 := by decide +kernel
theorem boundary98 : Fc 9701 25690112 = 3077706 := boundary boundary97 ok97

def q98 : List (ℕ × ℕ) := [(262144,3107274)]
theorem ok98 : Checked 25690112 3077706 q98 := by decide +kernel
theorem boundary99 : Fc 9701 25952256 = 3107274 := boundary boundary98 ok98

def q99 : List (ℕ × ℕ) := [(262144,3136716)]
theorem ok99 : Checked 25952256 3107274 q99 := by decide +kernel
theorem boundary100 : Fc 9701 26214400 = 3136716 := boundary boundary99 ok99

def q100 : List (ℕ × ℕ) := [(262144,3166215)]
theorem ok100 : Checked 26214400 3136716 q100 := by decide +kernel
theorem boundary101 : Fc 9701 26476544 = 3166215 := boundary boundary100 ok100

def q101 : List (ℕ × ℕ) := [(262144,3195681)]
theorem ok101 : Checked 26476544 3166215 q101 := by decide +kernel
theorem boundary102 : Fc 9701 26738688 = 3195681 := boundary boundary101 ok101

def q102 : List (ℕ × ℕ) := [(143546,3211765),(262144,3225093)]
theorem ok102 : Checked 26738688 3195681 q102 := by decide +kernel
theorem boundary103 : Fc 9701 27000832 = 3225093 := boundary boundary102 ok102

def q103 : List (ℕ × ℕ) := [(262144,3254406)]
theorem ok103 : Checked 27000832 3225093 q103 := by decide +kernel
theorem boundary104 : Fc 9701 27262976 = 3254406 := boundary boundary103 ok103

def q104 : List (ℕ × ℕ) := [(262144,3283835)]
theorem ok104 : Checked 27262976 3254406 q104 := by decide +kernel
theorem boundary105 : Fc 9701 27525120 = 3283835 := boundary boundary104 ok104

def q105 : List (ℕ × ℕ) := [(262144,3313211)]
theorem ok105 : Checked 27525120 3283835 q105 := by decide +kernel
theorem boundary106 : Fc 9701 27787264 = 3313211 := boundary boundary105 ok105

def q106 : List (ℕ × ℕ) := [(262144,3342689)]
theorem ok106 : Checked 27787264 3313211 q106 := by decide +kernel
theorem boundary107 : Fc 9701 28049408 = 3342689 := boundary boundary106 ok106

def q107 : List (ℕ × ℕ) := [(64926,3350048),(262144,3372047)]
theorem ok107 : Checked 28049408 3342689 q107 := by decide +kernel
theorem boundary108 : Fc 9701 28311552 = 3372047 := boundary boundary107 ok107

def q108 : List (ℕ × ℕ) := [(262144,3401508)]
theorem ok108 : Checked 28311552 3372047 q108 := by decide +kernel
theorem boundary109 : Fc 9701 28573696 = 3401508 := boundary boundary108 ok108

def q109 : List (ℕ × ℕ) := [(262144,3430883)]
theorem ok109 : Checked 28573696 3401508 q109 := by decide +kernel
theorem boundary110 : Fc 9701 28835840 = 3430883 := boundary boundary109 ok109

def q110 : List (ℕ × ℕ) := [(262144,3460107)]
theorem ok110 : Checked 28835840 3430883 q110 := by decide +kernel
theorem boundary111 : Fc 9701 29097984 = 3460107 := boundary boundary110 ok110

def q111 : List (ℕ × ℕ) := [(191756,3481591),(262144,3489458)]
theorem ok111 : Checked 29097984 3460107 q111 := by decide +kernel
theorem boundary112 : Fc 9701 29360128 = 3489458 := boundary boundary111 ok111

def q112 : List (ℕ × ℕ) := [(262144,3518720)]
theorem ok112 : Checked 29360128 3489458 q112 := by decide +kernel
theorem boundary113 : Fc 9701 29622272 = 3518720 := boundary boundary112 ok112

def q113 : List (ℕ × ℕ) := [(262144,3547991)]
theorem ok113 : Checked 29622272 3518720 q113 := by decide +kernel
theorem boundary114 : Fc 9701 29884416 = 3547991 := boundary boundary113 ok113

def q114 : List (ℕ × ℕ) := [(262144,3577240)]
theorem ok114 : Checked 29884416 3547991 q114 := by decide +kernel
theorem boundary115 : Fc 9701 30146560 = 3577240 := boundary boundary114 ok114

def q115 : List (ℕ × ℕ) := [(261295,3606501),(262144,3606595)]
theorem ok115 : Checked 30146560 3577240 q115 := by decide +kernel
theorem boundary116 : Fc 9701 30408704 = 3606595 := boundary boundary115 ok115

def q116 : List (ℕ × ℕ) := [(262144,3635744)]
theorem ok116 : Checked 30408704 3606595 q116 := by decide +kernel
theorem boundary117 : Fc 9701 30670848 = 3635744 := boundary boundary116 ok116

def q117 : List (ℕ × ℕ) := [(262144,3664937)]
theorem ok117 : Checked 30670848 3635744 q117 := by decide +kernel
theorem boundary118 : Fc 9701 30932992 = 3664937 := boundary boundary117 ok117

def q118 : List (ℕ × ℕ) := [(262144,3694200)]
theorem ok118 : Checked 30932992 3664937 q118 := by decide +kernel
theorem boundary119 : Fc 9701 31195136 = 3694200 := boundary boundary118 ok118

def q119 : List (ℕ × ℕ) := [(262144,3723382)]
theorem ok119 : Checked 31195136 3694200 q119 := by decide +kernel
theorem boundary120 : Fc 9701 31457280 = 3723382 := boundary boundary119 ok119

def q120 : List (ℕ × ℕ) := [(12310,3724737),(262144,3752560)]
theorem ok120 : Checked 31457280 3723382 q120 := by decide +kernel
theorem boundary121 : Fc 9701 31719424 = 3752560 := boundary boundary120 ok120

def q121 : List (ℕ × ℕ) := [(262144,3781844)]
theorem ok121 : Checked 31719424 3752560 q121 := by decide +kernel
theorem boundary122 : Fc 9701 31981568 = 3781844 := boundary boundary121 ok121

def q122 : List (ℕ × ℕ) := [(262144,3810982)]
theorem ok122 : Checked 31981568 3781844 q122 := by decide +kernel
theorem boundary123 : Fc 9701 32243712 = 3810982 := boundary boundary122 ok122

def q123 : List (ℕ × ℕ) := [(230884,3836536),(262144,3839999)]
theorem ok123 : Checked 32243712 3810982 q123 := by decide +kernel
theorem boundary124 : Fc 9701 32505856 = 3839999 := boundary boundary123 ok123

def q124 : List (ℕ × ℕ) := [(262144,3869170)]
theorem ok124 : Checked 32505856 3839999 q124 := by decide +kernel
theorem boundary125 : Fc 9701 32768000 = 3869170 := boundary boundary124 ok124

def q125 : List (ℕ × ℕ) := [(262144,3898313)]
theorem ok125 : Checked 32768000 3869170 q125 := by decide +kernel
theorem boundary126 : Fc 9701 33030144 = 3898313 := boundary boundary125 ok125

def q126 : List (ℕ × ℕ) := [(262144,3927502)]
theorem ok126 : Checked 33030144 3898313 q126 := by decide +kernel
theorem boundary127 : Fc 9701 33292288 = 3927502 := boundary boundary126 ok126

def q127 : List (ℕ × ℕ) := [(132600,3942216),(262144,3956613)]
theorem ok127 : Checked 33292288 3927502 q127 := by decide +kernel
theorem boundary128 : Fc 9701 33554432 = 3956613 := boundary boundary127 ok127

def q128 : List (ℕ × ℕ) := [(262144,3985746)]
theorem ok128 : Checked 33554432 3956613 q128 := by decide +kernel
theorem boundary129 : Fc 9701 33816576 = 3985746 := boundary boundary128 ok128

def q129 : List (ℕ × ℕ) := [(262144,4014847)]
theorem ok129 : Checked 33816576 3985746 q129 := by decide +kernel
theorem boundary130 : Fc 9701 34078720 = 4014847 := boundary boundary129 ok129

def q130 : List (ℕ × ℕ) := [(244448,4041893),(262144,4043865)]
theorem ok130 : Checked 34078720 4014847 q130 := by decide +kernel
theorem boundary131 : Fc 9701 34340864 = 4043865 := boundary boundary130 ok130

def q131 : List (ℕ × ℕ) := [(262144,4072847)]
theorem ok131 : Checked 34340864 4043865 q131 := by decide +kernel
theorem boundary132 : Fc 9701 34603008 = 4072847 := boundary boundary131 ok131

def q132 : List (ℕ × ℕ) := [(262144,4102006)]
theorem ok132 : Checked 34603008 4072847 q132 := by decide +kernel
theorem boundary133 : Fc 9701 34865152 = 4102006 := boundary boundary132 ok132

def q133 : List (ℕ × ℕ) := [(262144,4130962)]
theorem ok133 : Checked 34865152 4102006 q133 := by decide +kernel
theorem boundary134 : Fc 9701 35127296 = 4130962 := boundary boundary133 ok133

def q134 : List (ℕ × ℕ) := [(43126,4135745),(262144,4159952)]
theorem ok134 : Checked 35127296 4130962 q134 := by decide +kernel
theorem boundary135 : Fc 9701 35389440 = 4159952 := boundary boundary134 ok134

def q135 : List (ℕ × ℕ) := [(262144,4188955)]
theorem ok135 : Checked 35389440 4159952 q135 := by decide +kernel
theorem boundary136 : Fc 9701 35651584 = 4188955 := boundary boundary135 ok135

def q136 : List (ℕ × ℕ) := [(262144,4217953)]
theorem ok136 : Checked 35651584 4188955 q136 := by decide +kernel
theorem boundary137 : Fc 9701 35913728 = 4217953 := boundary boundary136 ok136

def q137 : List (ℕ × ℕ) := [(54436,4223999),(262144,4247073)]
theorem ok137 : Checked 35913728 4217953 q137 := by decide +kernel
theorem boundary138 : Fc 9701 36175872 = 4247073 := boundary boundary137 ok137

def q138 : List (ℕ × ℕ) := [(262144,4275990)]
theorem ok138 : Checked 36175872 4247073 q138 := by decide +kernel
theorem boundary139 : Fc 9701 36438016 = 4275990 := boundary boundary138 ok138

def q139 : List (ℕ × ℕ) := [(262144,4304943)]
theorem ok139 : Checked 36438016 4275990 q139 := by decide +kernel
theorem boundary140 : Fc 9701 36700160 = 4304943 := boundary boundary139 ok139

def q140 : List (ℕ × ℕ) := [(18163,4306907),(262144,4333915)]
theorem ok140 : Checked 36700160 4304943 q140 := by decide +kernel
theorem boundary141 : Fc 9701 36962304 = 4333915 := boundary boundary140 ok140

def q141 : List (ℕ × ℕ) := [(262144,4362748)]
theorem ok141 : Checked 36962304 4333915 q141 := by decide +kernel
theorem boundary142 : Fc 9701 37224448 = 4362748 := boundary boundary141 ok141

def q142 : List (ℕ × ℕ) := [(198593,4384628),(262144,4391644)]
theorem ok142 : Checked 37224448 4362748 q142 := by decide +kernel
theorem boundary143 : Fc 9701 37486592 = 4391644 := boundary boundary142 ok142

def q143 : List (ℕ × ℕ) := [(262144,4420622)]
theorem ok143 : Checked 37486592 4391644 q143 := by decide +kernel
theorem boundary144 : Fc 9701 37748736 = 4420622 := boundary boundary143 ok143

def q144 : List (ℕ × ℕ) := [(262144,4449626)]
theorem ok144 : Checked 37748736 4420622 q144 := by decide +kernel
theorem boundary145 : Fc 9701 38010880 = 4449626 := boundary boundary144 ok144

def q145 : List (ℕ × ℕ) := [(72790,4457614),(262144,4478384)]
theorem ok145 : Checked 38010880 4449626 q145 := by decide +kernel
theorem boundary146 : Fc 9701 38273024 = 4478384 := boundary boundary145 ok145

def q146 : List (ℕ × ℕ) := [(262144,4507209)]
theorem ok146 : Checked 38273024 4478384 q146 := by decide +kernel
theorem boundary147 : Fc 9701 38535168 = 4507209 := boundary boundary146 ok146

def q147 : List (ℕ × ℕ) := [(168883,4525817),(262144,4536080)]
theorem ok147 : Checked 38535168 4507209 q147 := by decide +kernel
theorem boundary148 : Fc 9701 38797312 = 4536080 := boundary boundary147 ok147

def q148 : List (ℕ × ℕ) := [(262144,4564911)]
theorem ok148 : Checked 38797312 4536080 q148 := by decide +kernel
theorem boundary149 : Fc 9701 39059456 = 4564911 := boundary boundary148 ok148

def q149 : List (ℕ × ℕ) := [(224320,4589491),(262144,4593637)]
theorem ok149 : Checked 39059456 4564911 q149 := by decide +kernel
theorem boundary150 : Fc 9701 39321600 = 4593637 := boundary boundary149 ok149

def q150 : List (ℕ × ℕ) := [(262144,4622489)]
theorem ok150 : Checked 39321600 4593637 q150 := by decide +kernel
theorem boundary151 : Fc 9701 39583744 = 4622489 := boundary boundary150 ok150

def q151 : List (ℕ × ℕ) := [(241261,4649023),(262144,4651292)]
theorem ok151 : Checked 39583744 4622489 q151 := by decide +kernel
theorem boundary152 : Fc 9701 39845888 = 4651292 := boundary boundary151 ok151

def q152 : List (ℕ × ℕ) := [(262144,4679998)]
theorem ok152 : Checked 39845888 4651292 q152 := by decide +kernel
theorem boundary153 : Fc 9701 40108032 = 4679998 := boundary boundary152 ok152

def q153 : List (ℕ × ℕ) := [(222995,4704583),(262144,4708865)]
theorem ok153 : Checked 40108032 4679998 q153 := by decide +kernel
theorem boundary154 : Fc 9701 40370176 = 4708865 := boundary boundary153 ok153

def q154 : List (ℕ × ℕ) := [(262144,4737882)]
theorem ok154 : Checked 40370176 4708865 q154 := by decide +kernel
theorem boundary155 : Fc 9701 40632320 = 4737882 := boundary boundary154 ok154

def q155 : List (ℕ × ℕ) := [(170967,4756613),(262144,4766608)]
theorem ok155 : Checked 40632320 4737882 q155 := by decide +kernel
theorem boundary156 : Fc 9701 40894464 = 4766608 := boundary boundary155 ok155

def q156 : List (ℕ × ℕ) := [(262144,4795329)]
theorem ok156 : Checked 40894464 4766608 q156 := by decide +kernel
theorem boundary157 : Fc 9701 41156608 = 4795329 := boundary boundary156 ok156

def q157 : List (ℕ × ℕ) := [(88934,4805105),(262144,4824182)]
theorem ok157 : Checked 41156608 4795329 q157 := by decide +kernel
theorem boundary158 : Fc 9701 41418752 = 4824182 := boundary boundary157 ok157

def q158 : List (ℕ × ℕ) := [(238972,4850296),(262144,4852834)]
theorem ok158 : Checked 41418752 4824182 q158 := by decide +kernel
theorem boundary159 : Fc 9701 41680896 = 4852834 := boundary boundary158 ok158

def q159 : List (ℕ × ℕ) := [(262144,4881610)]
theorem ok159 : Checked 41680896 4852834 q159 := by decide +kernel
theorem boundary160 : Fc 9701 41943040 = 4881610 := boundary boundary159 ok159

def q160 : List (ℕ × ℕ) := [(98808,4892452),(262144,4910273)]
theorem ok160 : Checked 41943040 4881610 q160 := by decide +kernel
theorem boundary161 : Fc 9701 42205184 = 4910273 := boundary boundary160 ok160

def q161 : List (ℕ × ℕ) := [(194990,4931650),(262144,4938919)]
theorem ok161 : Checked 42205184 4910273 q161 := by decide +kernel
theorem boundary162 : Fc 9701 42467328 = 4938919 := boundary boundary161 ok161

def q162 : List (ℕ × ℕ) := [(262144,4967667)]
theorem ok162 : Checked 42467328 4938919 q162 := by decide +kernel
theorem boundary163 : Fc 9701 42729472 = 4967667 := boundary boundary162 ok162

def q163 : List (ℕ × ℕ) := [(3885,4968098),(262144,4996368)]
theorem ok163 : Checked 42729472 4967667 q163 := by decide +kernel
theorem boundary164 : Fc 9701 42991616 = 4996368 := boundary boundary163 ok163

def q164 : List (ℕ × ℕ) := [(51549,5002061),(262144,5025047)]
theorem ok164 : Checked 42991616 4996368 q164 := by decide +kernel
theorem boundary165 : Fc 9701 43253760 = 5025047 := boundary boundary164 ok164

def q165 : List (ℕ × ℕ) := [(78090,5033605),(262144,5053764)]
theorem ok165 : Checked 43253760 5025047 q165 := by decide +kernel
theorem boundary166 : Fc 9701 43515904 = 5053764 := boundary boundary165 ok165

def q166 : List (ℕ × ℕ) := [(84070,5062922),(262144,5082373)]
theorem ok166 : Checked 43515904 5053764 q166 := by decide +kernel
theorem boundary167 : Fc 9701 43778048 = 5082373 := boundary boundary166 ok166

def q167 : List (ℕ × ℕ) := [(71121,5090121),(262144,5111082)]
theorem ok167 : Checked 43778048 5082373 q167 := by decide +kernel
theorem boundary168 : Fc 9701 44040192 = 5111082 := boundary boundary167 ok167

def q168 : List (ℕ × ℕ) := [(40168,5115441),(255388,5138906),(262144,5139662)]
theorem ok168 : Checked 44040192 5111082 q168 := by decide +kernel
theorem boundary169 : Fc 9701 44302336 = 5139662 := boundary boundary168 ok168

def q169 : List (ℕ × ℕ) := [(192697,5160826),(262144,5168389)]
theorem ok169 : Checked 44302336 5139662 q169 := by decide +kernel
theorem boundary170 : Fc 9701 44564480 = 5168389 := boundary boundary169 ok169

def q170 : List (ℕ × ℕ) := [(116873,5181187),(262144,5196936)]
theorem ok170 : Checked 44564480 5168389 q170 := by decide +kernel
theorem boundary171 : Fc 9701 44826624 = 5196936 := boundary boundary170 ok170

def q171 : List (ℕ × ℕ) := [(27797,5199936),(187164,5217295),(262144,5225540)]
theorem ok171 : Checked 44826624 5196936 q171 := by decide +kernel
theorem boundary172 : Fc 9701 45088768 = 5225540 := boundary boundary171 ok171

def q172 : List (ℕ × ℕ) := [(72571,5233495),(210271,5248523),(262144,5254175)]
theorem ok172 : Checked 45088768 5225540 q172 := by decide +kernel
theorem boundary173 : Fc 9701 45350912 = 5254175 := boundary boundary172 ok172

def q173 : List (ℕ × ℕ) := [(75865,5262453),(194270,5275396),(262144,5282840)]
theorem ok173 : Checked 45350912 5254175 q173 := by decide +kernel
theorem boundary174 : Fc 9701 45613056 = 5282840 := boundary boundary173 ok173

def q174 : List (ℕ × ℕ) := [(42142,5287508),(145094,5298657),(239860,5309049),(262144,5311485)]
theorem ok174 : Checked 45613056 5282840 q174 := by decide +kernel
theorem boundary175 : Fc 9701 45875200 = 5311485 := boundary boundary174 ok174

def q175 : List (ℕ × ℕ) := [(66048,5318603),(147257,5327474),(222661,5335709),(262144,5340000)]
theorem ok175 : Checked 45875200 5311485 q175 := by decide +kernel
theorem boundary176 : Fc 9701 46137344 = 5340000 := boundary boundary175 ok175

def q176 : List (ℕ × ℕ) := [(30514,5343303),(95063,5350348),(154946,5356871),(210391,5362940),(261978,5368564),(262144,5368586)]
theorem ok176 : Checked 46137344 5340000 q176 := by decide +kernel
theorem boundary177 : Fc 9701 46399488 = 5368586 := boundary boundary176 ok176

def q177 : List (ℕ × ℕ) := [(47638,5373804),(92178,5378612),(133046,5382997),(170318,5387029),(204590,5390826),(236865,5394323),(262144,5397048)]
theorem ok177 : Checked 46399488 5368586 q177 := by decide +kernel
theorem boundary178 : Fc 9701 46661632 = 5397048 := boundary boundary177 ok177

def q178 : List (ℕ × ℕ) := [(4445,5397557),(31934,5400590),(57715,5403363),(81285,5405977),(103504,5408386),(123981,5410601),(142808,5412620),(159970,5414504),(175984,5416243),(190765,5417815),(204127,5419274),(216529,5420636),(228106,5421876),(238646,5422996),(248166,5424080),(257380,5425073),(262144,5425591)]
theorem ok178 : Checked 46661632 5397048 q178 := by decide +kernel
theorem boundary179 : Fc 9701 46923776 = 5425591 := boundary boundary178 ok178

def q179 : List (ℕ × ℕ) := [(3676,5425990),(11471,5426836),(18662,5427634),(25445,5428392),(31888,5429099),(37897,5429770),(43601,5430397),(48930,5430962),(53733,5431466),(58017,5431956),(62182,5432399),(65947,5432804),(69390,5433171),(72509,5433516),(75442,5433825),(78068,5434125),(80618,5434401),(82964,5434641),(85004,5434872),(86968,5435091),(88829,5435322),(90793,5435548),(92714,5435759),(94507,5435963),(96241,5436150),(97831,5436316),(99242,5436468),(100534,5436614),(101775,5436735),(102803,5436855),(103823,5436969),(104792,5437079),(105727,5437183),(106611,5437292),(107538,5437401),(108464,5437500),(109306,5437586),(110037,5437667),(110725,5437748),(111414,5437829),(112102,5437901),(112714,5437959),(113207,5438021),(113734,5438080),(114236,5438125),(114618,5438167),(114975,5438216),(115392,5438265),(115808,5438306),(116157,5438340),(116446,5438372),(116718,5438409),(117032,5438446),(117347,5438475),(117593,5438500),(117806,5438523),(118001,5438537),(118120,5438550),(118231,5438561),(118324,5438570),(118401,5438581),(118494,5438588),(118554,5438592),(118588,5438595),(118613,5438597),(118630,5438599),(118647,5438600),(118656,5438602),(118673,5438605),(118698,5438609),(118732,5438611),(118749,5438613),(118766,5438618),(118809,5438622),(118843,5438625),(118868,5438626),(118877,5438628),(118894,5438631),(118919,5438632),(118928,5438633),(118936,5438634),(262144,5454183)]
theorem ok179 : Checked 46923776 5425591 q179 := by decide +kernel
theorem boundary180 : Fc 9701 47185920 = 5454183 := boundary boundary179 ok179

theorem rank16_1 : Nat.primeCounting' 286167 = 24931 := point 143083 23735 boundary0 ok0
theorem rank16_2 : Nat.primeCounting' 685063 = 55438 := point 80387 54242 boundary1 ok1
theorem rank16_3 : Nat.primeCounting' 1173175 = 90991 := point 62299 89795 boundary2 ok2
theorem rank17_1 : Nat.primeCounting' 1608332 = 121733 := point 17734 120537 boundary3 ok3
theorem rank16_4 : Nat.primeCounting' 1742023 = 131039 := point 84579 129843 boundary3 ok3
theorem rank16_5 : Nat.primeCounting' 2382791 = 175121 := point 142819 173925 boundary4 ok4
theorem rank16_6 : Nat.primeCounting' 3088103 = 222704 := point 233331 221508 boundary5 ok5
theorem rank17_2 : Nat.primeCounting' 3677793 = 261913 := point 3888 260717 boundary7 ok7
theorem rank16_7 : Nat.primeCounting' 3849431 = 273286 := point 89707 272090 boundary7 ok7
theorem rank16_8 : Nat.primeCounting' 4658743 = 326246 := point 232219 325050 boundary8 ok8
theorem rank16_9 : Nat.primeCounting' 5506103 = 381196 := point 131611 380000 boundary10 ok10
theorem rank17_3 : Nat.primeCounting' 6060853 = 416750 := point 146842 415554 boundary11 ok11
theorem rank16_10 : Nat.primeCounting' 6385303 = 437478 := point 46923 436282 boundary12 ok12
theorem rank16_11 : Nat.primeCounting' 7285815 = 494759 := point 235035 493563 boundary13 ok13
theorem rank16_12 : Nat.primeCounting' 8202311 = 552460 := point 168995 551264 boundary15 ok15
theorem rank17_4 : Nat.primeCounting' 8693082 = 583282 := point 152237 582086 boundary16 ok16
theorem rank16_13 : Nat.primeCounting' 9125527 = 610241 := point 106315 609045 boundary17 ok17
theorem rank16_14 : Nat.primeCounting' 10050023 = 667711 := point 44275 666515 boundary19 ok19
theorem rank16_15 : Nat.primeCounting' 10969543 = 724656 := point 241891 723460 boundary20 ok20
theorem rank17_5 : Nat.primeCounting' 11524126 = 758755 := point 257039 757559 boundary21 ok21
theorem rank16_16 : Nat.primeCounting' 11880663 = 780731 := point 173163 779535 boundary22 ok22
theorem rank16_17 : Nat.primeCounting' 12777863 = 835740 := point 97475 834544 boundary24 ok24
theorem rank16_18 : Nat.primeCounting' 13658007 = 889266 := point 13259 888070 boundary26 ok26
theorem rank17_6 : Nat.primeCounting' 14507167 = 940896 := point 175695 939700 boundary27 ok27
theorem rank16_19 : Nat.primeCounting' 14514423 = 941333 := point 179323 940137 boundary27 ok27
theorem rank16_20 : Nat.primeCounting' 15347495 = 991721 := point 71571 990525 boundary29 ok29
theorem rank16_21 : Nat.primeCounting' 16153703 = 1040354 := point 212531 1039158 boundary30 ok30
theorem rank16_22 : Nat.primeCounting' 16931831 = 1087154 := point 77307 1085958 boundary32 ok32
theorem rank17_7 : Nat.primeCounting' 17603564 = 1127602 := point 151030 1126406 boundary33 ok33
theorem rank16_23 : Nat.primeCounting' 17680631 = 1132191 := point 189563 1130995 boundary33 ok33
theorem rank16_24 : Nat.primeCounting' 18401223 = 1175290 := point 25571 1174094 boundary35 ok35
theorem rank16_25 : Nat.primeCounting' 19090807 = 1216451 := point 108219 1215255 boundary36 ok36
theorem rank16_26 : Nat.primeCounting' 19749383 = 1255640 := point 175363 1254444 boundary37 ok37
theorem rank16_27 : Nat.primeCounting' 20376407 = 1292963 := point 226731 1291767 boundary38 ok38
theorem rank17_8 : Nat.primeCounting' 20777566 = 1316807 := point 165167 1315611 boundary39 ok39
theorem rank16_28 : Nat.primeCounting' 20973575 = 1328358 := point 1027 1327162 boundary40 ok40
theorem rank16_29 : Nat.primeCounting' 21539895 = 1361939 := point 22043 1360743 boundary41 ok41
theorem rank16_30 : Nat.primeCounting' 22077191 = 1393847 := point 28547 1392651 boundary42 ok42
theorem rank16_31 : Nat.primeCounting' 22587719 = 1423888 := point 21667 1422692 boundary43 ok43
theorem rank16_32 : Nat.primeCounting' 23068375 = 1452297 := point 261995 1451101 boundary43 ok43
theorem rank16_33 : Nat.primeCounting' 23522919 = 1479057 := point 227123 1477861 boundary44 ok44
theorem rank16_34 : Nat.primeCounting' 23951079 = 1504248 := point 179059 1503052 boundary45 ok45
theorem rank17_9 : Nat.primeCounting' 23994051 = 1506768 := point 200545 1505572 boundary45 ok45
theorem rank16_35 : Nat.primeCounting' 24354135 = 1528013 := point 118443 1526817 boundary46 ok46
theorem rank16_36 : Nat.primeCounting' 24734375 = 1550407 := point 46419 1549211 boundary47 ok47
theorem rank16_37 : Nat.primeCounting' 25092679 = 1571381 := point 225571 1570185 boundary47 ok47
theorem rank16_38 : Nat.primeCounting' 25428263 = 1590940 := point 131219 1589744 boundary48 ok48
theorem rank16_39 : Nat.primeCounting' 25741207 = 1609309 := point 25547 1608113 boundary49 ok49
theorem rank16_40 : Nat.primeCounting' 26035111 = 1626568 := point 172499 1625372 boundary49 ok49
theorem rank16_41 : Nat.primeCounting' 26311255 = 1642699 := point 48427 1641503 boundary50 ok50
theorem rank16_42 : Nat.primeCounting' 26569351 = 1657890 := point 177475 1656694 boundary50 ok50
theorem rank16_43 : Nat.primeCounting' 26812407 = 1672046 := point 36859 1670850 boundary51 ok51
theorem rank16_44 : Nat.primeCounting' 27038903 = 1685321 := point 150107 1684125 boundary51 ok51
theorem rank17_10 : Nat.primeCounting' 27223388 = 1696124 := point 242350 1694928 boundary51 ok51
theorem rank16_45 : Nat.primeCounting' 27251303 = 1697747 := point 256307 1696551 boundary51 ok51
theorem rank16_46 : Nat.primeCounting' 27450119 = 1709347 := point 93571 1708151 boundary52 ok52
theorem rank16_47 : Nat.primeCounting' 27635719 = 1720208 := point 186371 1719012 boundary52 ok52
theorem rank16_48 : Nat.primeCounting' 27809495 = 1730336 := point 11115 1729140 boundary53 ok53
theorem rank16_49 : Nat.primeCounting' 27971543 = 1739799 := point 92139 1738603 boundary53 ok53
theorem rank16_50 : Nat.primeCounting' 28122951 = 1748596 := point 167843 1747400 boundary53 ok53
theorem rank16_51 : Nat.primeCounting' 28263703 = 1756815 := point 238219 1755619 boundary53 ok53
theorem rank16_52 : Nat.primeCounting' 28395207 = 1764493 := point 41827 1763297 boundary54 ok54
theorem rank16_53 : Nat.primeCounting' 28518055 = 1771674 := point 103251 1770478 boundary54 ok54
theorem rank16_54 : Nat.primeCounting' 28632951 = 1778373 := point 160699 1777177 boundary54 ok54
theorem rank16_55 : Nat.primeCounting' 28740135 = 1784601 := point 214291 1783405 boundary54 ok54
theorem rank16_56 : Nat.primeCounting' 28839783 = 1790340 := point 1971 1789144 boundary55 ok55
theorem rank16_57 : Nat.primeCounting' 28931607 = 1795720 := point 47883 1794524 boundary55 ok55
theorem rank16_58 : Nat.primeCounting' 29017687 = 1800704 := point 90923 1799508 boundary55 ok55
theorem rank16_59 : Nat.primeCounting' 29097431 = 1805323 := point 130795 1804127 boundary55 ok55
theorem rank16_60 : Nat.primeCounting' 29171335 = 1809589 := point 167747 1808393 boundary55 ok55
theorem rank16_61 : Nat.primeCounting' 29239591 = 1813522 := point 201875 1812326 boundary55 ok55
theorem rank16_62 : Nat.primeCounting' 29302519 = 1817240 := point 233339 1816044 boundary55 ok55
theorem rank16_63 : Nat.primeCounting' 29362007 = 1820757 := point 939 1819561 boundary56 ok56
theorem rank16_64 : Nat.primeCounting' 29418279 = 1823986 := point 29075 1822790 boundary56 ok56
theorem rank16_65 : Nat.primeCounting' 29469943 = 1826939 := point 54907 1825743 boundary56 ok56
theorem rank16_66 : Nat.primeCounting' 29517191 = 1829693 := point 78531 1828497 boundary56 ok56
theorem rank16_67 : Nat.primeCounting' 29561255 = 1832257 := point 100563 1831061 boundary56 ok56
theorem rank16_68 : Nat.primeCounting' 29602279 = 1834656 := point 121075 1833460 boundary56 ok56
theorem rank16_69 : Nat.primeCounting' 29640663 = 1836877 := point 140267 1835681 boundary56 ok56
theorem rank16_70 : Nat.primeCounting' 29676199 = 1838959 := point 158035 1837763 boundary56 ok56
theorem rank16_71 : Nat.primeCounting' 29709511 = 1840907 := point 174691 1839711 boundary56 ok56
theorem rank16_72 : Nat.primeCounting' 29740679 = 1842759 := point 190275 1841563 boundary56 ok56
theorem rank16_73 : Nat.primeCounting' 29770311 = 1844408 := point 205091 1843212 boundary56 ok56
theorem rank16_74 : Nat.primeCounting' 29796695 = 1845929 := point 218283 1844733 boundary56 ok56
theorem rank16_75 : Nat.primeCounting' 29821031 = 1847330 := point 230451 1846134 boundary56 ok56
theorem rank16_76 : Nat.primeCounting' 29843447 = 1848636 := point 241659 1847440 boundary56 ok56
theorem rank16_77 : Nat.primeCounting' 29864343 = 1849895 := point 252107 1848699 boundary56 ok56
theorem rank16_78 : Nat.primeCounting' 29884487 = 1851083 := point 35 1849887 boundary57 ok57
theorem rank16_79 : Nat.primeCounting' 29903495 = 1852201 := point 9539 1851005 boundary57 ok57
theorem rank16_80 : Nat.primeCounting' 29921383 = 1853234 := point 18483 1852038 boundary57 ok57
theorem rank16_81 : Nat.primeCounting' 29937911 = 1854208 := point 26747 1853012 boundary57 ok57
theorem rank16_82 : Nat.primeCounting' 29953495 = 1855151 := point 34539 1853955 boundary57 ok57
theorem rank16_83 : Nat.primeCounting' 29968583 = 1856012 := point 42083 1854816 boundary57 ok57
theorem rank16_84 : Nat.primeCounting' 29982359 = 1856810 := point 48971 1855614 boundary57 ok57
theorem rank16_85 : Nat.primeCounting' 29995127 = 1857573 := point 55355 1856377 boundary57 ok57
theorem rank16_86 : Nat.primeCounting' 30007335 = 1858293 := point 61459 1857097 boundary57 ok57
theorem rank16_87 : Nat.primeCounting' 30018855 = 1858982 := point 67219 1857786 boundary57 ok57
theorem rank16_88 : Nat.primeCounting' 30029879 = 1859620 := point 72731 1858424 boundary57 ok57
theorem rank16_89 : Nat.primeCounting' 30040087 = 1860211 := point 77835 1859015 boundary57 ok57
theorem rank16_90 : Nat.primeCounting' 30049543 = 1860764 := point 82563 1859568 boundary57 ok57
theorem rank16_91 : Nat.primeCounting' 30058391 = 1861271 := point 86987 1860075 boundary57 ok57
theorem rank16_92 : Nat.primeCounting' 30066503 = 1861750 := point 91043 1860554 boundary57 ok57
theorem rank16_93 : Nat.primeCounting' 30074167 = 1862194 := point 94875 1860998 boundary57 ok57
theorem rank16_94 : Nat.primeCounting' 30081271 = 1862622 := point 98427 1861426 boundary57 ok57
theorem rank16_95 : Nat.primeCounting' 30088119 = 1863045 := point 101851 1861849 boundary57 ok57
theorem rank16_96 : Nat.primeCounting' 30094887 = 1863433 := point 105235 1862237 boundary57 ok57
theorem rank16_97 : Nat.primeCounting' 30101095 = 1863783 := point 108339 1862587 boundary57 ok57
theorem rank16_98 : Nat.primeCounting' 30106695 = 1864096 := point 111139 1862900 boundary57 ok57
theorem rank16_99 : Nat.primeCounting' 30111703 = 1864384 := point 113643 1863188 boundary57 ok57
theorem rank16_100 : Nat.primeCounting' 30116311 = 1864637 := point 115947 1863441 boundary57 ok57
theorem rank16_101 : Nat.primeCounting' 30120359 = 1864891 := point 117971 1863695 boundary57 ok57
theorem rank16_102 : Nat.primeCounting' 30124423 = 1865112 := point 120003 1863916 boundary57 ok57
theorem rank16_103 : Nat.primeCounting' 30127959 = 1865328 := point 121771 1864132 boundary57 ok57
theorem rank16_104 : Nat.primeCounting' 30131415 = 1865540 := point 123499 1864344 boundary57 ok57
theorem rank16_105 : Nat.primeCounting' 30134807 = 1865743 := point 125195 1864547 boundary57 ok57
theorem rank16_106 : Nat.primeCounting' 30138055 = 1865932 := point 126819 1864736 boundary57 ok57
theorem rank16_107 : Nat.primeCounting' 30141079 = 1866099 := point 128331 1864903 boundary57 ok57
theorem rank16_108 : Nat.primeCounting' 30143751 = 1866274 := point 129667 1865078 boundary57 ok57
theorem rank16_109 : Nat.primeCounting' 30146551 = 1866444 := point 131067 1865248 boundary57 ok57
theorem rank16_110 : Nat.primeCounting' 30149271 = 1866609 := point 132427 1865413 boundary57 ok57
theorem rank16_111 : Nat.primeCounting' 30151911 = 1866753 := point 133747 1865557 boundary57 ok57
theorem rank16_112 : Nat.primeCounting' 30154215 = 1866882 := point 134899 1865686 boundary57 ok57
theorem rank16_113 : Nat.primeCounting' 30156279 = 1866998 := point 135931 1865802 boundary57 ok57
theorem rank16_114 : Nat.primeCounting' 30158135 = 1867117 := point 136859 1865921 boundary57 ok57
theorem rank16_115 : Nat.primeCounting' 30160039 = 1867220 := point 137811 1866024 boundary57 ok57
theorem rank16_116 : Nat.primeCounting' 30161687 = 1867306 := point 138635 1866110 boundary57 ok57
theorem rank16_117 : Nat.primeCounting' 30163063 = 1867382 := point 139323 1866186 boundary57 ok57
theorem rank16_118 : Nat.primeCounting' 30164279 = 1867449 := point 139931 1866253 boundary57 ok57
theorem rank16_119 : Nat.primeCounting' 30165351 = 1867505 := point 140467 1866309 boundary57 ok57
theorem rank16_120 : Nat.primeCounting' 30166247 = 1867553 := point 140915 1866357 boundary57 ok57
theorem rank16_121 : Nat.primeCounting' 30167015 = 1867600 := point 141299 1866404 boundary57 ok57
theorem rank16_122 : Nat.primeCounting' 30167767 = 1867645 := point 141675 1866449 boundary57 ok57
theorem rank16_123 : Nat.primeCounting' 30168487 = 1867684 := point 142035 1866488 boundary57 ok57
theorem rank16_124 : Nat.primeCounting' 30169111 = 1867711 := point 142347 1866515 boundary57 ok57
theorem rank16_125 : Nat.primeCounting' 30169543 = 1867743 := point 142563 1866547 boundary57 ok57
theorem rank16_126 : Nat.primeCounting' 30170055 = 1867776 := point 142819 1866580 boundary57 ok57
theorem rank16_127 : Nat.primeCounting' 30170583 = 1867807 := point 143083 1866611 boundary57 ok57
theorem rank16_128 : Nat.primeCounting' 30171079 = 1867834 := point 143331 1866638 boundary57 ok57
theorem rank16_129 : Nat.primeCounting' 30171511 = 1867861 := point 143547 1866665 boundary57 ok57
theorem rank16_130 : Nat.primeCounting' 30171943 = 1867886 := point 143763 1866690 boundary57 ok57
theorem rank16_131 : Nat.primeCounting' 30172343 = 1867914 := point 143963 1866718 boundary57 ok57
theorem rank16_132 : Nat.primeCounting' 30172791 = 1867944 := point 144187 1866748 boundary57 ok57
theorem rank16_133 : Nat.primeCounting' 30173271 = 1867961 := point 144427 1866765 boundary57 ok57
theorem rank16_134 : Nat.primeCounting' 30173543 = 1867976 := point 144563 1866780 boundary57 ok57
theorem rank16_135 : Nat.primeCounting' 30173783 = 1867994 := point 144683 1866798 boundary57 ok57
theorem rank16_136 : Nat.primeCounting' 30174071 = 1868014 := point 144827 1866818 boundary57 ok57
theorem rank16_137 : Nat.primeCounting' 30174391 = 1868033 := point 144987 1866837 boundary57 ok57
theorem rank16_138 : Nat.primeCounting' 30174695 = 1868052 := point 145139 1866856 boundary57 ok57
theorem rank16_139 : Nat.primeCounting' 30174999 = 1868066 := point 145291 1866870 boundary57 ok57
theorem rank16_140 : Nat.primeCounting' 30175223 = 1868079 := point 145403 1866883 boundary57 ok57
theorem rank16_141 : Nat.primeCounting' 30175431 = 1868091 := point 145507 1866895 boundary57 ok57
theorem rank16_142 : Nat.primeCounting' 30175623 = 1868099 := point 145603 1866903 boundary57 ok57
theorem rank16_143 : Nat.primeCounting' 30175751 = 1868107 := point 145667 1866911 boundary57 ok57
theorem rank16_144 : Nat.primeCounting' 30175879 = 1868115 := point 145731 1866919 boundary57 ok57
theorem rank16_145 : Nat.primeCounting' 30176007 = 1868124 := point 145795 1866928 boundary57 ok57
theorem rank16_146 : Nat.primeCounting' 30176151 = 1868135 := point 145867 1866939 boundary57 ok57
theorem rank16_147 : Nat.primeCounting' 30176327 = 1868142 := point 145955 1866946 boundary57 ok57
theorem rank16_148 : Nat.primeCounting' 30176439 = 1868152 := point 146011 1866956 boundary57 ok57
theorem rank16_149 : Nat.primeCounting' 30176599 = 1868164 := point 146091 1866968 boundary57 ok57
theorem rank16_150 : Nat.primeCounting' 30176791 = 1868176 := point 146187 1866980 boundary57 ok57
theorem rank16_151 : Nat.primeCounting' 30176983 = 1868183 := point 146283 1866987 boundary57 ok57
theorem rank16_152 : Nat.primeCounting' 30177095 = 1868190 := point 146339 1866994 boundary57 ok57
theorem rank16_153 : Nat.primeCounting' 30177207 = 1868195 := point 146395 1866999 boundary57 ok57
theorem rank16_154 : Nat.primeCounting' 30177287 = 1868201 := point 146435 1867005 boundary57 ok57
theorem rank16_155 : Nat.primeCounting' 30177383 = 1868205 := point 146483 1867009 boundary57 ok57
theorem rank16_156 : Nat.primeCounting' 30177447 = 1868209 := point 146515 1867013 boundary57 ok57
theorem rank16_157 : Nat.primeCounting' 30177511 = 1868217 := point 146547 1867021 boundary57 ok57
theorem rank16_158 : Nat.primeCounting' 30177639 = 1868227 := point 146611 1867031 boundary57 ok57
theorem rank16_159 : Nat.primeCounting' 30177799 = 1868236 := point 146691 1867040 boundary57 ok57
theorem rank16_160 : Nat.primeCounting' 30177943 = 1868244 := point 146763 1867048 boundary57 ok57
theorem rank16_161 : Nat.primeCounting' 30178071 = 1868252 := point 146827 1867056 boundary57 ok57
theorem rank16_162 : Nat.primeCounting' 30178199 = 1868255 := point 146891 1867059 boundary57 ok57
theorem rank16_163 : Nat.primeCounting' 30178247 = 1868257 := point 146915 1867061 boundary57 ok57
theorem rank16_164 : Nat.primeCounting' 30178279 = 1868259 := point 146931 1867063 boundary57 ok57
theorem rank16_165 : Nat.primeCounting' 30178311 = 1868261 := point 146947 1867065 boundary57 ok57
theorem rank16_166 : Nat.primeCounting' 30178343 = 1868263 := point 146963 1867067 boundary57 ok57
theorem rank16_167 : Nat.primeCounting' 30178375 = 1868265 := point 146979 1867069 boundary57 ok57
theorem rank16_168 : Nat.primeCounting' 30178407 = 1868267 := point 146995 1867071 boundary57 ok57
theorem rank16_169 : Nat.primeCounting' 30178439 = 1868270 := point 147011 1867074 boundary57 ok57
theorem rank16_170 : Nat.primeCounting' 30178487 = 1868275 := point 147035 1867079 boundary57 ok57
theorem rank16_171 : Nat.primeCounting' 30178567 = 1868280 := point 147075 1867084 boundary57 ok57
theorem rank16_172 : Nat.primeCounting' 30178647 = 1868285 := point 147115 1867089 boundary57 ok57
theorem rank16_173 : Nat.primeCounting' 30178727 = 1868291 := point 147155 1867095 boundary57 ok57
theorem rank16_174 : Nat.primeCounting' 30178823 = 1868298 := point 147203 1867102 boundary57 ok57
theorem rank16_175 : Nat.primeCounting' 30178935 = 1868304 := point 147259 1867108 boundary57 ok57
theorem rank16_176 : Nat.primeCounting' 30179031 = 1868308 := point 147307 1867112 boundary57 ok57
theorem rank16_177 : Nat.primeCounting' 30179095 = 1868310 := point 147339 1867114 boundary57 ok57
theorem rank16_178 : Nat.primeCounting' 30179127 = 1868312 := point 147355 1867116 boundary57 ok57
theorem rank16_179 : Nat.primeCounting' 30179159 = 1868315 := point 147371 1867119 boundary57 ok57
theorem rank16_180 : Nat.primeCounting' 30179207 = 1868318 := point 147395 1867122 boundary57 ok57
theorem rank16_181 : Nat.primeCounting' 30179255 = 1868319 := point 147419 1867123 boundary57 ok57
theorem rank16_182 : Nat.primeCounting' 30179271 = 1868320 := point 147427 1867124 boundary57 ok57
theorem rank16_183 : Nat.primeCounting' 30179287 = 1868321 := point 147435 1867125 boundary57 ok57
theorem rank17_11 : Nat.primeCounting' 30442440 = 1883590 := point 16868 1882394 boundary58 ok58
theorem rank17_12 : Nat.primeCounting' 33629362 = 2067989 := point 37465 2066793 boundary64 ok64
theorem rank17_13 : Nat.primeCounting' 36764145 = 2248156 := point 31992 2246960 boundary70 ok70
theorem rank17_14 : Nat.primeCounting' 39826984 = 2423822 := point 252692 2422626 boundary75 ok75
theorem rank17_15 : Nat.primeCounting' 42813306 = 2594009 := point 172989 2592813 boundary81 ok81
theorem rank17_16 : Nat.primeCounting' 45706485 = 2758409 := point 46714 2757213 boundary87 ok87
theorem rank17_17 : Nat.primeCounting' 48501285 = 2916416 := point 133394 2915220 boundary92 ok92
theorem rank17_18 : Nat.primeCounting' 51187404 = 3068008 := point 165734 3066812 boundary97 ok97
theorem rank17_19 : Nat.primeCounting' 53764468 = 3212961 := point 143546 3211765 boundary102 ok102
theorem rank17_20 : Nat.primeCounting' 56228669 = 3351244 := point 64926 3350048 boundary107 ok107
theorem rank17_21 : Nat.primeCounting' 58579480 = 3482787 := point 191756 3481591 boundary111 ok111
theorem rank17_22 : Nat.primeCounting' 60815711 = 3607697 := point 261295 3606501 boundary115 ok115
theorem rank17_23 : Nat.primeCounting' 62939181 = 3725933 := point 12310 3724737 boundary120 ok120
theorem rank17_24 : Nat.primeCounting' 64949193 = 3837732 := point 230884 3836536 boundary123 ok123
theorem rank17_25 : Nat.primeCounting' 66849776 = 3943412 := point 132600 3942216 boundary127 ok127
theorem rank17_26 : Nat.primeCounting' 68646336 = 4043089 := point 244448 4041893 boundary130 ok130
theorem rank17_27 : Nat.primeCounting' 70340845 = 4136941 := point 43126 4135745 boundary134 ok134
theorem rank17_28 : Nat.primeCounting' 71936329 = 4225195 := point 54436 4223999 boundary137 ok137
theorem rank17_29 : Nat.primeCounting' 73436647 = 4308103 := point 18163 4306907 boundary140 ok140
theorem rank17_30 : Nat.primeCounting' 74846083 = 4385824 := point 198593 4384628 boundary142 ok142
theorem rank17_31 : Nat.primeCounting' 76167340 = 4458810 := point 72790 4457614 boundary145 ok145
theorem rank17_32 : Nat.primeCounting' 77408102 = 4527013 := point 168883 4525817 boundary147 ok147
theorem rank17_33 : Nat.primeCounting' 78567553 = 4590687 := point 224320 4589491 boundary149 ok149
theorem rank17_34 : Nat.primeCounting' 79650011 = 4650219 := point 241261 4649023 boundary151 ok151
theorem rank17_35 : Nat.primeCounting' 80662055 = 4705779 := point 222995 4704583 boundary153 ok153
theorem rank17_36 : Nat.primeCounting' 81606575 = 4757809 := point 170967 4756613 boundary155 ok155
theorem rank17_37 : Nat.primeCounting' 82491085 = 4806301 := point 88934 4805105 boundary157 ok157
theorem rank17_38 : Nat.primeCounting' 83315449 = 4851492 := point 238972 4850296 boundary158 ok158
theorem rank17_39 : Nat.primeCounting' 84083696 = 4893648 := point 98808 4892452 boundary160 ok160
theorem rank17_40 : Nat.primeCounting' 84800348 = 4932846 := point 194990 4931650 boundary161 ok161
theorem rank17_41 : Nat.primeCounting' 85466714 = 4969294 := point 3885 4968098 boundary163 ok163
theorem rank17_42 : Nat.primeCounting' 86086330 = 5003257 := point 51549 5002061 boundary164 ok164
theorem rank17_43 : Nat.primeCounting' 86663701 = 5034801 := point 78090 5033605 boundary165 ok165
theorem rank17_44 : Nat.primeCounting' 87199949 = 5064118 := point 84070 5062922 boundary166 ok166
theorem rank17_45 : Nat.primeCounting' 87698338 = 5091317 := point 71121 5090121 boundary167 ok167
theorem rank17_46 : Nat.primeCounting' 88160721 = 5116637 := point 40168 5115441 boundary168 ok168
theorem rank17_47 : Nat.primeCounting' 88591161 = 5140102 := point 255388 5138906 boundary168 ok168
theorem rank17_48 : Nat.primeCounting' 88990066 = 5162022 := point 192697 5160826 boundary169 ok169
theorem rank17_49 : Nat.primeCounting' 89362706 = 5182383 := point 116873 5181187 boundary170 ok170
theorem rank17_50 : Nat.primeCounting' 89708843 = 5201132 := point 27797 5199936 boundary171 ok171
theorem rank17_51 : Nat.primeCounting' 90027576 = 5218491 := point 187164 5217295 boundary171 ok171
theorem rank17_52 : Nat.primeCounting' 90322679 = 5234691 := point 72571 5233495 boundary172 ok172
theorem rank17_53 : Nat.primeCounting' 90598079 = 5249719 := point 210271 5248523 boundary172 ok172
theorem rank17_54 : Nat.primeCounting' 90853555 = 5263649 := point 75865 5262453 boundary173 ok173
theorem rank17_55 : Nat.primeCounting' 91090365 = 5276592 := point 194270 5275396 boundary173 ok173
theorem rank17_56 : Nat.primeCounting' 91310396 = 5288704 := point 42142 5287508 boundary174 ok174
theorem rank17_57 : Nat.primeCounting' 91516300 = 5299853 := point 145094 5298657 boundary174 ok174
theorem rank17_58 : Nat.primeCounting' 91705833 = 5310245 := point 239860 5309049 boundary174 ok174
theorem rank17_59 : Nat.primeCounting' 91882497 = 5319799 := point 66048 5318603 boundary175 ok175
theorem rank17_60 : Nat.primeCounting' 92044915 = 5328670 := point 147257 5327474 boundary175 ok175
theorem rank17_61 : Nat.primeCounting' 92195722 = 5336905 := point 222661 5335709 boundary175 ok175
theorem rank17_62 : Nat.primeCounting' 92335717 = 5344499 := point 30514 5343303 boundary176 ok176
theorem rank17_63 : Nat.primeCounting' 92464815 = 5351544 := point 95063 5350348 boundary176 ok176
theorem rank17_64 : Nat.primeCounting' 92584580 = 5358067 := point 154946 5356871 boundary176 ok176
theorem rank17_65 : Nat.primeCounting' 92695471 = 5364136 := point 210391 5362940 boundary176 ok176
theorem rank17_66 : Nat.primeCounting' 92798644 = 5369760 := point 261978 5368564 boundary176 ok176
theorem rank17_67 : Nat.primeCounting' 92894252 = 5375000 := point 47638 5373804 boundary177 ok177
theorem rank17_68 : Nat.primeCounting' 92983332 = 5379808 := point 92178 5378612 boundary177 ok177
theorem rank17_69 : Nat.primeCounting' 93065068 = 5384193 := point 133046 5382997 boundary177 ok177
theorem rank17_70 : Nat.primeCounting' 93139613 = 5388225 := point 170318 5387029 boundary177 ok177
theorem rank17_71 : Nat.primeCounting' 93208157 = 5392022 := point 204590 5390826 boundary177 ok177
theorem rank17_72 : Nat.primeCounting' 93272706 = 5395519 := point 236865 5394323 boundary177 ok177
theorem rank17_73 : Nat.primeCounting' 93332155 = 5398753 := point 4445 5397557 boundary178 ok178
theorem rank17_74 : Nat.primeCounting' 93387133 = 5401786 := point 31934 5400590 boundary178 ok178
theorem rank17_75 : Nat.primeCounting' 93438694 = 5404559 := point 57715 5403363 boundary178 ok178
theorem rank17_76 : Nat.primeCounting' 93485835 = 5407173 := point 81285 5405977 boundary178 ok178
theorem rank17_77 : Nat.primeCounting' 93530273 = 5409582 := point 103504 5408386 boundary178 ok178
theorem rank17_78 : Nat.primeCounting' 93571226 = 5411797 := point 123981 5410601 boundary178 ok178
theorem rank17_79 : Nat.primeCounting' 93608881 = 5413816 := point 142808 5412620 boundary178 ok178
theorem rank17_80 : Nat.primeCounting' 93643204 = 5415700 := point 159970 5414504 boundary178 ok178
theorem rank17_81 : Nat.primeCounting' 93675232 = 5417439 := point 175984 5416243 boundary178 ok178
theorem rank17_82 : Nat.primeCounting' 93704795 = 5419011 := point 190765 5417815 boundary178 ok178
theorem rank17_83 : Nat.primeCounting' 93731519 = 5420470 := point 204127 5419274 boundary178 ok178
theorem rank17_84 : Nat.primeCounting' 93756322 = 5421832 := point 216529 5420636 boundary178 ok178
theorem rank17_85 : Nat.primeCounting' 93779476 = 5423072 := point 228106 5421876 boundary178 ok178
theorem rank17_86 : Nat.primeCounting' 93800556 = 5424192 := point 238646 5422996 boundary178 ok178
theorem rank17_87 : Nat.primeCounting' 93819596 = 5425276 := point 248166 5424080 boundary178 ok178
theorem rank17_88 : Nat.primeCounting' 93838024 = 5426269 := point 257380 5425073 boundary178 ok178
theorem rank17_89 : Nat.primeCounting' 93854905 = 5427186 := point 3676 5425990 boundary179 ok179
theorem rank17_90 : Nat.primeCounting' 93870494 = 5428032 := point 11471 5426836 boundary179 ok179
theorem rank17_91 : Nat.primeCounting' 93884876 = 5428830 := point 18662 5427634 boundary179 ok179
theorem rank17_92 : Nat.primeCounting' 93898442 = 5429588 := point 25445 5428392 boundary179 ok179
theorem rank17_93 : Nat.primeCounting' 93911328 = 5430295 := point 31888 5429099 boundary179 ok179
theorem rank17_94 : Nat.primeCounting' 93923347 = 5430966 := point 37897 5429770 boundary179 ok179
theorem rank17_95 : Nat.primeCounting' 93934754 = 5431593 := point 43601 5430397 boundary179 ok179
theorem rank17_96 : Nat.primeCounting' 93945413 = 5432158 := point 48930 5430962 boundary179 ok179
theorem rank17_97 : Nat.primeCounting' 93955018 = 5432662 := point 53733 5431466 boundary179 ok179
theorem rank17_98 : Nat.primeCounting' 93963586 = 5433152 := point 58017 5431956 boundary179 ok179
theorem rank17_99 : Nat.primeCounting' 93971916 = 5433595 := point 62182 5432399 boundary179 ok179
theorem rank17_100 : Nat.primeCounting' 93979447 = 5434000 := point 65947 5432804 boundary179 ok179
theorem rank17_101 : Nat.primeCounting' 93986332 = 5434367 := point 69390 5433171 boundary179 ok179
theorem rank17_102 : Nat.primeCounting' 93992571 = 5434712 := point 72509 5433516 boundary179 ok179
theorem rank17_103 : Nat.primeCounting' 93998436 = 5435021 := point 75442 5433825 boundary179 ok179
theorem rank17_104 : Nat.primeCounting' 94003689 = 5435321 := point 78068 5434125 boundary179 ok179
theorem rank17_105 : Nat.primeCounting' 94008789 = 5435597 := point 80618 5434401 boundary179 ok179
theorem rank17_106 : Nat.primeCounting' 94013481 = 5435837 := point 82964 5434641 boundary179 ok179
theorem rank17_107 : Nat.primeCounting' 94017561 = 5436068 := point 85004 5434872 boundary179 ok179
theorem rank17_108 : Nat.primeCounting' 94021488 = 5436287 := point 86968 5435091 boundary179 ok179
theorem rank17_109 : Nat.primeCounting' 94025211 = 5436518 := point 88829 5435322 boundary179 ok179
theorem rank17_110 : Nat.primeCounting' 94029138 = 5436744 := point 90793 5435548 boundary179 ok179
theorem rank17_111 : Nat.primeCounting' 94032980 = 5436955 := point 92714 5435759 boundary179 ok179
theorem rank17_112 : Nat.primeCounting' 94036567 = 5437159 := point 94507 5435963 boundary179 ok179
theorem rank17_113 : Nat.primeCounting' 94040035 = 5437346 := point 96241 5436150 boundary179 ok179
theorem rank17_114 : Nat.primeCounting' 94043214 = 5437512 := point 97831 5436316 boundary179 ok179
theorem rank17_115 : Nat.primeCounting' 94046036 = 5437664 := point 99242 5436468 boundary179 ok179
theorem rank17_116 : Nat.primeCounting' 94048620 = 5437810 := point 100534 5436614 boundary179 ok179
theorem rank17_117 : Nat.primeCounting' 94051102 = 5437931 := point 101775 5436735 boundary179 ok179
theorem rank17_118 : Nat.primeCounting' 94053159 = 5438051 := point 102803 5436855 boundary179 ok179
theorem rank17_119 : Nat.primeCounting' 94055199 = 5438165 := point 103823 5436969 boundary179 ok179
theorem rank17_120 : Nat.primeCounting' 94057137 = 5438275 := point 104792 5437079 boundary179 ok179
theorem rank17_121 : Nat.primeCounting' 94059007 = 5438379 := point 105727 5437183 boundary179 ok179
theorem rank17_122 : Nat.primeCounting' 94060775 = 5438488 := point 106611 5437292 boundary179 ok179
theorem rank17_123 : Nat.primeCounting' 94062628 = 5438597 := point 107538 5437401 boundary179 ok179
theorem rank17_124 : Nat.primeCounting' 94064481 = 5438696 := point 108464 5437500 boundary179 ok179
theorem rank17_125 : Nat.primeCounting' 94066164 = 5438782 := point 109306 5437586 boundary179 ok179
theorem rank17_126 : Nat.primeCounting' 94067626 = 5438863 := point 110037 5437667 boundary179 ok179
theorem rank17_127 : Nat.primeCounting' 94069003 = 5438944 := point 110725 5437748 boundary179 ok179
theorem rank17_128 : Nat.primeCounting' 94070380 = 5439025 := point 111414 5437829 boundary179 ok179
theorem rank17_129 : Nat.primeCounting' 94071757 = 5439097 := point 112102 5437901 boundary179 ok179
theorem rank17_130 : Nat.primeCounting' 94072981 = 5439155 := point 112714 5437959 boundary179 ok179
theorem rank17_131 : Nat.primeCounting' 94073967 = 5439217 := point 113207 5438021 boundary179 ok179
theorem rank17_132 : Nat.primeCounting' 94075021 = 5439276 := point 113734 5438080 boundary179 ok179
theorem rank17_133 : Nat.primeCounting' 94076024 = 5439321 := point 114236 5438125 boundary179 ok179
theorem rank17_134 : Nat.primeCounting' 94076789 = 5439363 := point 114618 5438167 boundary179 ok179
theorem rank17_135 : Nat.primeCounting' 94077503 = 5439412 := point 114975 5438216 boundary179 ok179
theorem rank17_136 : Nat.primeCounting' 94078336 = 5439461 := point 115392 5438265 boundary179 ok179
theorem rank17_137 : Nat.primeCounting' 94079169 = 5439502 := point 115808 5438306 boundary179 ok179
theorem rank17_138 : Nat.primeCounting' 94079866 = 5439536 := point 116157 5438340 boundary179 ok179
theorem rank17_139 : Nat.primeCounting' 94080444 = 5439568 := point 116446 5438372 boundary179 ok179
theorem rank17_140 : Nat.primeCounting' 94080988 = 5439605 := point 116718 5438409 boundary179 ok179
theorem rank17_141 : Nat.primeCounting' 94081617 = 5439642 := point 117032 5438446 boundary179 ok179
theorem rank17_142 : Nat.primeCounting' 94082246 = 5439671 := point 117347 5438475 boundary179 ok179
theorem rank17_143 : Nat.primeCounting' 94082739 = 5439696 := point 117593 5438500 boundary179 ok179
theorem rank17_144 : Nat.primeCounting' 94083164 = 5439719 := point 117806 5438523 boundary179 ok179
theorem rank17_145 : Nat.primeCounting' 94083555 = 5439733 := point 118001 5438537 boundary179 ok179
theorem rank17_146 : Nat.primeCounting' 94083793 = 5439746 := point 118120 5438550 boundary179 ok179
theorem rank17_147 : Nat.primeCounting' 94084014 = 5439757 := point 118231 5438561 boundary179 ok179
theorem rank17_148 : Nat.primeCounting' 94084201 = 5439766 := point 118324 5438570 boundary179 ok179
theorem rank17_149 : Nat.primeCounting' 94084354 = 5439777 := point 118401 5438581 boundary179 ok179
theorem rank17_150 : Nat.primeCounting' 94084541 = 5439784 := point 118494 5438588 boundary179 ok179
theorem rank17_151 : Nat.primeCounting' 94084660 = 5439788 := point 118554 5438592 boundary179 ok179
theorem rank17_152 : Nat.primeCounting' 94084728 = 5439791 := point 118588 5438595 boundary179 ok179
theorem rank17_153 : Nat.primeCounting' 94084779 = 5439793 := point 118613 5438597 boundary179 ok179
theorem rank17_154 : Nat.primeCounting' 94084813 = 5439795 := point 118630 5438599 boundary179 ok179
theorem rank17_155 : Nat.primeCounting' 94084847 = 5439796 := point 118647 5438600 boundary179 ok179
theorem rank17_156 : Nat.primeCounting' 94084864 = 5439798 := point 118656 5438602 boundary179 ok179
theorem rank17_157 : Nat.primeCounting' 94084898 = 5439801 := point 118673 5438605 boundary179 ok179
theorem rank17_158 : Nat.primeCounting' 94084949 = 5439805 := point 118698 5438609 boundary179 ok179
theorem rank17_159 : Nat.primeCounting' 94085017 = 5439807 := point 118732 5438611 boundary179 ok179
theorem rank17_160 : Nat.primeCounting' 94085051 = 5439809 := point 118749 5438613 boundary179 ok179
theorem rank17_161 : Nat.primeCounting' 94085085 = 5439814 := point 118766 5438618 boundary179 ok179
theorem rank17_162 : Nat.primeCounting' 94085170 = 5439818 := point 118809 5438622 boundary179 ok179
theorem rank17_163 : Nat.primeCounting' 94085238 = 5439821 := point 118843 5438625 boundary179 ok179
theorem rank17_164 : Nat.primeCounting' 94085289 = 5439822 := point 118868 5438626 boundary179 ok179
theorem rank17_165 : Nat.primeCounting' 94085306 = 5439824 := point 118877 5438628 boundary179 ok179
theorem rank17_166 : Nat.primeCounting' 94085340 = 5439827 := point 118894 5438631 boundary179 ok179
theorem rank17_167 : Nat.primeCounting' 94085391 = 5439828 := point 118919 5438632 boundary179 ok179
theorem rank17_168 : Nat.primeCounting' 94085408 = 5439829 := point 118928 5438633 boundary179 ok179
theorem rank17_169 : Nat.primeCounting' 94085425 = 5439830 := point 118936 5438634 boundary179 ok179

end W854.SmallRanks
