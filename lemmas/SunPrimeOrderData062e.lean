import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Init.Omega

/- Exact prime/order semantics for the original 575-row certificate by
   sess-20261208-1450-91c7b2. Formalization: sess-20261210-0106-062e.
   Source table: SunPeelingCertificateA639.rows, Git blob
   3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0.
   Every primality and modular-power statement below is proved in Lean.
   The coverage certificate explicitly witnesses every omitted composite.
   These finite facts do not establish pointwise representability or H2. -/
namespace SunPrimeOrderData062e

def GoodRow (r : Nat × Nat) : Prop :=
  r.1.Prime ∧ 7 ≤ r.1 ∧ r.1 ≤ 9239 ∧ r.1 % 4 = 3 ∧
    orderOf (9 : ZMod r.1) = r.2

def rows : List (Nat × Nat) := [(7, 3), (11, 5), (19, 9), (23, 11), (31, 15), (43, 21),
    (47, 23), (59, 29), (67, 11), (71, 35), (79, 39), (83, 41),
    (103, 17), (107, 53), (127, 63), (131, 65), (139, 69), (151, 25),
    (163, 81), (167, 83), (179, 89), (191, 95), (199, 99), (211, 105),
    (223, 111), (227, 113), (239, 119), (251, 125), (263, 131), (271, 15),
    (283, 141), (307, 17), (311, 155), (331, 165), (347, 173), (359, 179),
    (367, 61), (379, 189), (383, 191), (419, 209), (431, 43), (439, 73),
    (443, 221), (463, 231), (467, 233), (479, 239), (487, 243), (491, 49),
    (499, 83), (503, 251), (523, 29), (547, 7), (563, 281), (571, 285),
    (587, 293), (599, 299), (607, 303), (619, 103), (631, 315), (643, 107),
    (647, 323), (659, 329), (683, 31), (691, 345), (719, 359), (727, 121),
    (739, 369), (743, 371), (751, 375), (787, 131), (811, 405), (823, 411),
    (827, 413), (839, 419), (859, 429), (863, 431), (883, 63), (887, 443),
    (907, 453), (911, 455), (919, 153), (947, 473), (967, 161), (971, 485),
    (983, 491), (991, 165), (1019, 509), (1031, 515), (1039, 519), (1051, 105),
    (1063, 531), (1087, 543), (1091, 109), (1103, 551), (1123, 561), (1151, 575),
    (1163, 581), (1171, 117), (1187, 593), (1223, 47), (1231, 615), (1259, 629),
    (1279, 639), (1283, 641), (1291, 645), (1303, 217), (1307, 653), (1319, 659),
    (1327, 663), (1367, 683), (1399, 233), (1423, 711), (1427, 713), (1439, 719),
    (1447, 723), (1451, 725), (1459, 729), (1471, 147), (1483, 741), (1487, 743),
    (1499, 749), (1511, 151), (1523, 761), (1531, 85), (1543, 257), (1559, 779),
    (1567, 783), (1571, 785), (1579, 789), (1583, 113), (1607, 803), (1619, 809),
    (1627, 813), (1663, 831), (1667, 833), (1699, 849), (1723, 861), (1747, 873),
    (1759, 293), (1783, 297), (1787, 893), (1811, 905), (1823, 911), (1831, 915),
    (1847, 923), (1867, 311), (1871, 17), (1879, 313), (1907, 953), (1931, 965),
    (1951, 975), (1979, 989), (1987, 993), (1999, 999), (2003, 1001), (2011, 1005),
    (2027, 1013), (2039, 1019), (2063, 1031), (2083, 1041), (2087, 1043), (2099, 1049),
    (2111, 211), (2131, 71), (2143, 1071), (2179, 121), (2203, 367), (2207, 1103),
    (2239, 1119), (2243, 1121), (2251, 125), (2267, 1133), (2287, 381), (2311, 1155),
    (2339, 1169), (2347, 1173), (2351, 1175), (2371, 1185), (2383, 397), (2399, 1199),
    (2411, 1205), (2423, 1211), (2447, 1223), (2459, 1229), (2467, 1233), (2503, 1251),
    (2531, 1265), (2539, 1269), (2543, 1271), (2551, 75), (2579, 1289), (2591, 259),
    (2647, 1323), (2659, 1329), (2663, 1331), (2671, 445), (2683, 1341), (2687, 1343),
    (2699, 1349), (2707, 1353), (2711, 1355), (2719, 1359), (2731, 1365), (2767, 1383),
    (2791, 279), (2803, 467), (2819, 1409), (2843, 203), (2851, 19), (2879, 1439),
    (2887, 39), (2903, 1451), (2927, 209), (2939, 1469), (2963, 1481), (2971, 495),
    (2999, 1499), (3011, 1505), (3019, 503), (3023, 1511), (3067, 511), (3079, 57),
    (3083, 1541), (3119, 1559), (3163, 1581), (3167, 1583), (3187, 59), (3191, 319),
    (3203, 1601), (3251, 1625), (3259, 1629), (3271, 1635), (3299, 1649), (3307, 1653),
    (3319, 553), (3323, 1661), (3331, 1665), (3343, 557), (3347, 1673), (3359, 1679),
    (3371, 1685), (3391, 1695), (3407, 1703), (3463, 1731), (3467, 1733), (3491, 1745),
    (3499, 583), (3511, 135), (3527, 1763), (3539, 1769), (3547, 1773), (3559, 1779),
    (3571, 1785), (3583, 1791), (3607, 601), (3623, 1811), (3631, 605), (3643, 1821),
    (3659, 1829), (3671, 1835), (3691, 369), (3719, 1859), (3727, 1863), (3739, 623),
    (3767, 1883), (3779, 1889), (3803, 1901), (3823, 1911), (3847, 641), (3851, 11),
    (3863, 1931), (3907, 651), (3911, 1955), (3919, 1959), (3923, 1961), (3931, 1965),
    (3943, 1971), (3947, 1973), (3967, 661), (4003, 2001), (4007, 2003), (4019, 49),
    (4027, 2013), (4051, 405), (4079, 2039), (4091, 2045), (4099, 683), (4111, 411),
    (4127, 2063), (4139, 2069), (4159, 2079), (4211, 2105), (4219, 2109), (4231, 2115),
    (4243, 2121), (4259, 2129), (4271, 2135), (4283, 2141), (4327, 2163), (4339, 241),
    (4363, 2181), (4391, 2195), (4423, 2211), (4447, 2223), (4451, 2225), (4463, 2231),
    (4483, 747), (4507, 2253), (4519, 2259), (4523, 2261), (4547, 2273), (4567, 2283),
    (4583, 2291), (4591, 135), (4603, 2301), (4639, 2319), (4643, 2321), (4651, 2325),
    (4663, 2331), (4679, 2339), (4691, 2345), (4703, 2351), (4723, 2361), (4751, 2375),
    (4759, 2379), (4783, 797), (4787, 2393), (4799, 2399), (4831, 2415), (4871, 2435),
    (4903, 2451), (4919, 2459), (4931, 2465), (4943, 2471), (4951, 165), (4967, 2483),
    (4987, 2493), (4999, 2499), (5003, 2501), (5011, 835), (5023, 2511), (5039, 2519),
    (5051, 2525), (5059, 843), (5087, 2543), (5099, 2549), (5107, 69), (5119, 2559),
    (5147, 2573), (5167, 369), (5171, 235), (5179, 863), (5227, 871), (5231, 2615),
    (5279, 2639), (5303, 2651), (5323, 887), (5347, 2673), (5351, 535), (5387, 2693),
    (5399, 2699), (5407, 2703), (5419, 2709), (5431, 2715), (5443, 2721), (5471, 2735),
    (5479, 2739), (5483, 2741), (5503, 2751), (5507, 2753), (5519, 2759), (5527, 921),
    (5531, 395), (5563, 2781), (5591, 559), (5623, 937), (5639, 2819), (5647, 2823),
    (5651, 2825), (5659, 943), (5683, 2841), (5711, 2855), (5743, 261), (5779, 2889),
    (5783, 2891), (5791, 965), (5807, 2903), (5827, 2913), (5839, 973), (5843, 127),
    (5851, 975), (5867, 2933), (5879, 2939), (5903, 2951), (5923, 2961), (5927, 2963),
    (5939, 2969), (5987, 2993), (6007, 3003), (6011, 601), (6043, 1007), (6047, 3023),
    (6067, 337), (6079, 1013), (6091, 29), (6131, 3065), (6143, 3071), (6151, 3075),
    (6163, 3081), (6199, 3099), (6203, 3101), (6211, 115), (6247, 347), (6263, 3131),
    (6271, 1045), (6287, 3143), (6299, 3149), (6311, 631), (6323, 3161), (6343, 3171),
    (6359, 187), (6367, 3183), (6379, 3189), (6427, 3213), (6451, 3225), (6491, 3245),
    (6547, 3273), (6551, 3275), (6563, 193), (6571, 3285), (6599, 3299), (6607, 3303),
    (6619, 3309), (6659, 3329), (6679, 477), (6691, 3345), (6703, 1117), (6719, 3359),
    (6763, 3381), (6779, 3389), (6791, 3395), (6803, 3401), (6823, 3411), (6827, 3413),
    (6863, 3431), (6871, 3435), (6883, 31), (6899, 3449), (6907, 3453), (6911, 3455),
    (6947, 3473), (6959, 3479), (6967, 1161), (6971, 205), (6983, 3491), (6991, 233),
    (7019, 3509), (7027, 1171), (7039, 3519), (7043, 503), (7079, 3539), (7103, 3551),
    (7127, 509), (7151, 3575), (7159, 3579), (7187, 3593), (7207, 3603), (7211, 3605),
    (7219, 1203), (7243, 3621), (7247, 3623), (7283, 3641), (7307, 3653), (7331, 733),
    (7351, 1225), (7411, 3705), (7451, 149), (7459, 3729), (7487, 3743), (7499, 3749),
    (7507, 417), (7523, 3761), (7547, 3773), (7559, 3779), (7583, 3791), (7591, 253),
    (7603, 3801), (7607, 3803), (7639, 1273), (7643, 3821), (7687, 427), (7691, 3845),
    (7699, 3849), (7703, 3851), (7723, 3861), (7727, 3863), (7759, 3879), (7823, 3911),
    (7867, 3933), (7879, 3939), (7883, 3941), (7907, 3953), (7919, 3959), (7927, 3963),
    (7951, 1325), (7963, 1327), (8011, 1335), (8039, 4019), (8059, 4029), (8087, 4043),
    (8111, 4055), (8123, 4061), (8147, 4073), (8167, 4083), (8171, 4085), (8179, 4089),
    (8191, 455), (8219, 4109), (8231, 4115), (8243, 4121), (8263, 4131), (8287, 4143),
    (8291, 4145), (8311, 4155), (8363, 4181), (8387, 4193), (8419, 4209), (8423, 4211),
    (8431, 4215), (8443, 4221), (8447, 4223), (8467, 4233), (8527, 1421), (8539, 4269),
    (8543, 4271), (8563, 4281), (8599, 4299), (8623, 4311), (8627, 4313), (8647, 4323),
    (8663, 4331), (8699, 4349), (8707, 1451), (8719, 4359), (8731, 4365), (8747, 4373),
    (8779, 209), (8783, 4391), (8803, 1467), (8807, 4403), (8819, 4409), (8831, 883),
    (8839, 4419), (8863, 4431), (8867, 4433), (8887, 4443), (8923, 4461), (8951, 25),
    (8963, 4481), (8971, 4485), (8999, 4499), (9007, 4503), (9011, 901), (9043, 4521),
    (9059, 647), (9067, 4533), (9091, 4545), (9103, 1517), (9127, 4563), (9151, 4575),
    (9187, 4593), (9199, 4599), (9203, 4601), (9227, 4613), (9239, 4619)]

private theorem row_7 : GoodRow (7, 3) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_11 : GoodRow (11, 5) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_19 : GoodRow (19, 9) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_23 : GoodRow (23, 11) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_31 : GoodRow (31, 15) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_43 : GoodRow (43, 21) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_47 : GoodRow (47, 23) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_59 : GoodRow (59, 29) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_67 : GoodRow (67, 11) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_71 : GoodRow (71, 35) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_79 : GoodRow (79, 39) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_83 : GoodRow (83, 41) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (41 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_103 : GoodRow (103, 17) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_107 : GoodRow (107, 53) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (53 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_127 : GoodRow (127, 63) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_131 : GoodRow (131, 65) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_139 : GoodRow (139, 69) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_151 : GoodRow (151, 25) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_163 : GoodRow (163, 81) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_167 : GoodRow (167, 83) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (83 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_179 : GoodRow (179, 89) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (89 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_191 : GoodRow (191, 95) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_199 : GoodRow (199, 99) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_211 : GoodRow (211, 105) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_223 : GoodRow (223, 111) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_227 : GoodRow (227, 113) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (113 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_239 : GoodRow (239, 119) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_251 : GoodRow (251, 125) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_263 : GoodRow (263, 131) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (131 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_271 : GoodRow (271, 15) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_283 : GoodRow (283, 141) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_307 : GoodRow (307, 17) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_311 : GoodRow (311, 155) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_331 : GoodRow (331, 165) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_347 : GoodRow (347, 173) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (173 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_359 : GoodRow (359, 179) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (179 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 179)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_367 : GoodRow (367, 61) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (61 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_379 : GoodRow (379, 189) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_383 : GoodRow (383, 191) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (191 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_419 : GoodRow (419, 209) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_431 : GoodRow (431, 43) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (43 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_439 : GoodRow (439, 73) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (73 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_443 : GoodRow (443, 221) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_463 : GoodRow (463, 231) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_467 : GoodRow (467, 233) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (233 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 233)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_479 : GoodRow (479, 239) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (239 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 239)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_487 : GoodRow (487, 243) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 3 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_491 : GoodRow (491, 49) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_499 : GoodRow (499, 83) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (83 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_503 : GoodRow (503, 251) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (251 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 251)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_523 : GoodRow (523, 29) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_547 : GoodRow (547, 7) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_563 : GoodRow (563, 281) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (281 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_571 : GoodRow (571, 285) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_587 : GoodRow (587, 293) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (293 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 293)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_599 : GoodRow (599, 299) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_607 : GoodRow (607, 303) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_619 : GoodRow (619, 103) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (103 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_631 : GoodRow (631, 315) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_643 : GoodRow (643, 107) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (107 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_647 : GoodRow (647, 323) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_659 : GoodRow (659, 329) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_683 : GoodRow (683, 31) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_691 : GoodRow (691, 345) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_719 : GoodRow (719, 359) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (359 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 359)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_727 : GoodRow (727, 121) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_739 : GoodRow (739, 369) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_743 : GoodRow (743, 371) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_751 : GoodRow (751, 375) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_787 : GoodRow (787, 131) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (131 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_811 : GoodRow (811, 405) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_823 : GoodRow (823, 411) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 137 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_827 : GoodRow (827, 413) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_839 : GoodRow (839, 419) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (419 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 419)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_859 : GoodRow (859, 429) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_863 : GoodRow (863, 431) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (431 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 431)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_883 : GoodRow (883, 63) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_887 : GoodRow (887, 443) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (443 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_907 : GoodRow (907, 453) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_911 : GoodRow (911, 455) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_919 : GoodRow (919, 153) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_947 : GoodRow (947, 473) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_967 : GoodRow (967, 161) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_971 : GoodRow (971, 485) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_983 : GoodRow (983, 491) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (491 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 491)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_991 : GoodRow (991, 165) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1019 : GoodRow (1019, 509) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (509 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 509)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1031 : GoodRow (1031, 515) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1039 : GoodRow (1039, 519) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 173 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1051 : GoodRow (1051, 105) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1063 : GoodRow (1063, 531) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1087 : GoodRow (1087, 543) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 181 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1091 : GoodRow (1091, 109) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (109 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1103 : GoodRow (1103, 551) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1123 : GoodRow (1123, 561) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1151 : GoodRow (1151, 575) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1163 : GoodRow (1163, 581) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1171 : GoodRow (1171, 117) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1187 : GoodRow (1187, 593) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (593 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 593)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1223 : GoodRow (1223, 47) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (47 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1231 : GoodRow (1231, 615) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1259 : GoodRow (1259, 629) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1279 : GoodRow (1279, 639) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1283 : GoodRow (1283, 641) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (641 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 641)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1291 : GoodRow (1291, 645) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1303 : GoodRow (1303, 217) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1307 : GoodRow (1307, 653) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (653 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 653)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1319 : GoodRow (1319, 659) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (659 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 659)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1327 : GoodRow (1327, 663) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1367 : GoodRow (1367, 683) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (683 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 683)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1399 : GoodRow (1399, 233) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (233 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 233)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1423 : GoodRow (1423, 711) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1427 : GoodRow (1427, 713) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1439 : GoodRow (1439, 719) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (719 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 719)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1447 : GoodRow (1447, 723) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 241 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1451 : GoodRow (1451, 725) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1459 : GoodRow (1459, 729) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 3 * 3 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1471 : GoodRow (1471, 147) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1483 : GoodRow (1483, 741) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1487 : GoodRow (1487, 743) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (743 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 743)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1499 : GoodRow (1499, 749) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 107 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1511 : GoodRow (1511, 151) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (151 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1523 : GoodRow (1523, 761) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (761 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 761)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1531 : GoodRow (1531, 85) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1543 : GoodRow (1543, 257) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (257 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1559 : GoodRow (1559, 779) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1567 : GoodRow (1567, 783) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1571 : GoodRow (1571, 785) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 157 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 157)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1579 : GoodRow (1579, 789) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 263 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 263)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1583 : GoodRow (1583, 113) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (113 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1607 : GoodRow (1607, 803) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1619 : GoodRow (1619, 809) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (809 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 809)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1627 : GoodRow (1627, 813) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 271 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 271)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1663 : GoodRow (1663, 831) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 277 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 277)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1667 : GoodRow (1667, 833) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1699 : GoodRow (1699, 849) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 283 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 283)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1723 : GoodRow (1723, 861) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1747 : GoodRow (1747, 873) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1759 : GoodRow (1759, 293) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (293 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 293)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1783 : GoodRow (1783, 297) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1787 : GoodRow (1787, 893) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1811 : GoodRow (1811, 905) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 181 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1823 : GoodRow (1823, 911) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (911 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 911)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1831 : GoodRow (1831, 915) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1847 : GoodRow (1847, 923) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1867 : GoodRow (1867, 311) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (311 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 311)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1871 : GoodRow (1871, 17) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1879 : GoodRow (1879, 313) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (313 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 313)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1907 : GoodRow (1907, 953) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (953 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 953)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1931 : GoodRow (1931, 965) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 193 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 193)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1951 : GoodRow (1951, 975) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1979 : GoodRow (1979, 989) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1987 : GoodRow (1987, 993) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 331 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 331)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_1999 : GoodRow (1999, 999) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2003 : GoodRow (2003, 1001) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 11 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2011 : GoodRow (2011, 1005) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2027 : GoodRow (2027, 1013) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1013 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1013)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2039 : GoodRow (2039, 1019) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1019 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1019)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2063 : GoodRow (2063, 1031) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1031 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1031)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2083 : GoodRow (2083, 1041) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 347 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2087 : GoodRow (2087, 1043) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 149 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2099 : GoodRow (2099, 1049) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1049 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1049)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2111 : GoodRow (2111, 211) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (211 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2131 : GoodRow (2131, 71) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (71 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2143 : GoodRow (2143, 1071) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2179 : GoodRow (2179, 121) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2203 : GoodRow (2203, 367) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (367 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 367)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2207 : GoodRow (2207, 1103) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1103 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1103)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2239 : GoodRow (2239, 1119) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 373 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 373)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2243 : GoodRow (2243, 1121) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2251 : GoodRow (2251, 125) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2267 : GoodRow (2267, 1133) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2287 : GoodRow (2287, 381) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 127 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2311 : GoodRow (2311, 1155) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2339 : GoodRow (2339, 1169) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 167 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 167)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2347 : GoodRow (2347, 1173) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2351 : GoodRow (2351, 1175) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2371 : GoodRow (2371, 1185) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2383 : GoodRow (2383, 397) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (397 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 397)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2399 : GoodRow (2399, 1199) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 109 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2411 : GoodRow (2411, 1205) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 241 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2423 : GoodRow (2423, 1211) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 173 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2447 : GoodRow (2447, 1223) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1223 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1223)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2459 : GoodRow (2459, 1229) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1229 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1229)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2467 : GoodRow (2467, 1233) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 137 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2503 : GoodRow (2503, 1251) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 139 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2531 : GoodRow (2531, 1265) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 11 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2539 : GoodRow (2539, 1269) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2543 : GoodRow (2543, 1271) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2551 : GoodRow (2551, 75) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2579 : GoodRow (2579, 1289) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1289 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1289)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2591 : GoodRow (2591, 259) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2647 : GoodRow (2647, 1323) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 7 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2659 : GoodRow (2659, 1329) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 443 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2663 : GoodRow (2663, 1331) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 11 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2671 : GoodRow (2671, 445) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 89 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2683 : GoodRow (2683, 1341) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 149 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2687 : GoodRow (2687, 1343) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2699 : GoodRow (2699, 1349) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2707 : GoodRow (2707, 1353) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2711 : GoodRow (2711, 1355) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 271 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 271)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2719 : GoodRow (2719, 1359) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2731 : GoodRow (2731, 1365) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2767 : GoodRow (2767, 1383) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 461 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 461)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2791 : GoodRow (2791, 279) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2803 : GoodRow (2803, 467) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (467 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 467)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2819 : GoodRow (2819, 1409) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1409 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1409)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2843 : GoodRow (2843, 203) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2851 : GoodRow (2851, 19) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2879 : GoodRow (2879, 1439) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1439 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1439)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2887 : GoodRow (2887, 39) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2903 : GoodRow (2903, 1451) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1451 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1451)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2927 : GoodRow (2927, 209) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2939 : GoodRow (2939, 1469) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 113 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2963 : GoodRow (2963, 1481) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1481 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1481)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2971 : GoodRow (2971, 495) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_2999 : GoodRow (2999, 1499) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1499 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1499)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3011 : GoodRow (3011, 1505) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3019 : GoodRow (3019, 503) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (503 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 503)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3023 : GoodRow (3023, 1511) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1511 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1511)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3067 : GoodRow (3067, 511) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3079 : GoodRow (3079, 57) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3083 : GoodRow (3083, 1541) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3119 : GoodRow (3119, 1559) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1559 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1559)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3163 : GoodRow (3163, 1581) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3167 : GoodRow (3167, 1583) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1583 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1583)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3187 : GoodRow (3187, 59) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (59 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3191 : GoodRow (3191, 319) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3203 : GoodRow (3203, 1601) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1601 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1601)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3251 : GoodRow (3251, 1625) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 5 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3259 : GoodRow (3259, 1629) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 181 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3271 : GoodRow (3271, 1635) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 109 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3299 : GoodRow (3299, 1649) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3307 : GoodRow (3307, 1653) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 19 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3319 : GoodRow (3319, 553) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3323 : GoodRow (3323, 1661) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3331 : GoodRow (3331, 1665) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3343 : GoodRow (3343, 557) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (557 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 557)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3347 : GoodRow (3347, 1673) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 239 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 239)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3359 : GoodRow (3359, 1679) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3371 : GoodRow (3371, 1685) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 337 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 337)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3391 : GoodRow (3391, 1695) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 113 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3407 : GoodRow (3407, 1703) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3463 : GoodRow (3463, 1731) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 577 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 577)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3467 : GoodRow (3467, 1733) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1733 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1733)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3491 : GoodRow (3491, 1745) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 349 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 349)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3499 : GoodRow (3499, 583) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3511 : GoodRow (3511, 135) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3527 : GoodRow (3527, 1763) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (41 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3539 : GoodRow (3539, 1769) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3547 : GoodRow (3547, 1773) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 197 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 197),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3559 : GoodRow (3559, 1779) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 593 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 593)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3571 : GoodRow (3571, 1785) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3583 : GoodRow (3583, 1791) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 199 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 199),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3607 : GoodRow (3607, 601) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (601 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 601)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3623 : GoodRow (3623, 1811) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1811 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1811)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3631 : GoodRow (3631, 605) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 11 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3643 : GoodRow (3643, 1821) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 607 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 607)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3659 : GoodRow (3659, 1829) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3671 : GoodRow (3671, 1835) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 367 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 367)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3691 : GoodRow (3691, 369) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3719 : GoodRow (3719, 1859) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 13 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3727 : GoodRow (3727, 1863) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3739 : GoodRow (3739, 623) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 89 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3767 : GoodRow (3767, 1883) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 269 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 269)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3779 : GoodRow (3779, 1889) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1889 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1889)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3803 : GoodRow (3803, 1901) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1901 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1901)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3823 : GoodRow (3823, 1911) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 7 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3847 : GoodRow (3847, 641) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (641 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 641)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3851 : GoodRow (3851, 11) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3863 : GoodRow (3863, 1931) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1931 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1931)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3907 : GoodRow (3907, 651) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3911 : GoodRow (3911, 1955) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 17 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3919 : GoodRow (3919, 1959) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 653 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 653)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3923 : GoodRow (3923, 1961) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (37 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3931 : GoodRow (3931, 1965) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3943 : GoodRow (3943, 1971) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3947 : GoodRow (3947, 1973) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1973 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1973)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_3967 : GoodRow (3967, 661) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (661 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 661)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4003 : GoodRow (4003, 2001) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 23 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4007 : GoodRow (4007, 2003) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2003 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2003)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4019 : GoodRow (4019, 49) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4027 : GoodRow (4027, 2013) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4051 : GoodRow (4051, 405) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4079 : GoodRow (4079, 2039) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2039 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2039)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4091 : GoodRow (4091, 2045) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 409 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 409)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4099 : GoodRow (4099, 683) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (683 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 683)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4111 : GoodRow (4111, 411) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 137 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4127 : GoodRow (4127, 2063) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2063 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2063)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4139 : GoodRow (4139, 2069) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2069 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2069)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4159 : GoodRow (4159, 2079) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 7 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4211 : GoodRow (4211, 2105) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 421 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 421)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4219 : GoodRow (4219, 2109) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 19 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4231 : GoodRow (4231, 2115) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4243 : GoodRow (4243, 2121) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4259 : GoodRow (4259, 2129) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2129 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2129)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4271 : GoodRow (4271, 2135) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4283 : GoodRow (4283, 2141) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2141 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2141)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4327 : GoodRow (4327, 2163) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4339 : GoodRow (4339, 241) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (241 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4363 : GoodRow (4363, 2181) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 727 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 727)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4391 : GoodRow (4391, 2195) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 439 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 439)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4423 : GoodRow (4423, 2211) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4447 : GoodRow (4447, 2223) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 13 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4451 : GoodRow (4451, 2225) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 89 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4463 : GoodRow (4463, 2231) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4483 : GoodRow (4483, 747) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4507 : GoodRow (4507, 2253) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 751 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 751)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4519 : GoodRow (4519, 2259) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 251 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 251),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4523 : GoodRow (4523, 2261) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 17 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4547 : GoodRow (4547, 2273) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2273 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2273)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4567 : GoodRow (4567, 2283) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 761 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 761)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4583 : GoodRow (4583, 2291) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4591 : GoodRow (4591, 135) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4603 : GoodRow (4603, 2301) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4639 : GoodRow (4639, 2319) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 773 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 773)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4643 : GoodRow (4643, 2321) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 211 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4651 : GoodRow (4651, 2325) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4663 : GoodRow (4663, 2331) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4679 : GoodRow (4679, 2339) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2339 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2339)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4691 : GoodRow (4691, 2345) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4703 : GoodRow (4703, 2351) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2351 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2351)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4723 : GoodRow (4723, 2361) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 787 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 787)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4751 : GoodRow (4751, 2375) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 5 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4759 : GoodRow (4759, 2379) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4783 : GoodRow (4783, 797) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (797 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 797)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4787 : GoodRow (4787, 2393) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2393 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2393)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4799 : GoodRow (4799, 2399) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2399 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2399)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4831 : GoodRow (4831, 2415) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 7 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4871 : GoodRow (4871, 2435) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 487 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 487)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4903 : GoodRow (4903, 2451) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 19 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4919 : GoodRow (4919, 2459) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2459 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2459)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4931 : GoodRow (4931, 2465) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 17 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4943 : GoodRow (4943, 2471) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 353 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 353)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4951 : GoodRow (4951, 165) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4967 : GoodRow (4967, 2483) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 191 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4987 : GoodRow (4987, 2493) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 277 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 277),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_4999 : GoodRow (4999, 2499) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5003 : GoodRow (5003, 2501) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (41 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5011 : GoodRow (5011, 835) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 167 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 167)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5023 : GoodRow (5023, 2511) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5039 : GoodRow (5039, 2519) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 229 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5051 : GoodRow (5051, 2525) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5059 : GoodRow (5059, 843) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 281 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5087 : GoodRow (5087, 2543) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2543 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2543)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5099 : GoodRow (5099, 2549) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2549 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2549)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5107 : GoodRow (5107, 69) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5119 : GoodRow (5119, 2559) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 853 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 853)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5147 : GoodRow (5147, 2573) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5167 : GoodRow (5167, 369) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5171 : GoodRow (5171, 235) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5179 : GoodRow (5179, 863) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (863 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 863)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5227 : GoodRow (5227, 871) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5231 : GoodRow (5231, 2615) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 523 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 523)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5279 : GoodRow (5279, 2639) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 13 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5303 : GoodRow (5303, 2651) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 241 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5323 : GoodRow (5323, 887) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (887 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 887)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5347 : GoodRow (5347, 2673) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 3 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5351 : GoodRow (5351, 535) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 107 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5387 : GoodRow (5387, 2693) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2693 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2693)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5399 : GoodRow (5399, 2699) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2699 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2699)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5407 : GoodRow (5407, 2703) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5419 : GoodRow (5419, 2709) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5431 : GoodRow (5431, 2715) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 181 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5443 : GoodRow (5443, 2721) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 907 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 907)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5471 : GoodRow (5471, 2735) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 547 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 547)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5479 : GoodRow (5479, 2739) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5483 : GoodRow (5483, 2741) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2741 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2741)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5503 : GoodRow (5503, 2751) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5507 : GoodRow (5507, 2753) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2753 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2753)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5519 : GoodRow (5519, 2759) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 89 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5527 : GoodRow (5527, 921) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 307 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 307)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5531 : GoodRow (5531, 395) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5563 : GoodRow (5563, 2781) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5591 : GoodRow (5591, 559) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5623 : GoodRow (5623, 937) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (937 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 937)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5639 : GoodRow (5639, 2819) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2819 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2819)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5647 : GoodRow (5647, 2823) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 941 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 941)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5651 : GoodRow (5651, 2825) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 113 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5659 : GoodRow (5659, 943) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5683 : GoodRow (5683, 2841) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 947 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 947)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5711 : GoodRow (5711, 2855) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 571 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 571)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5743 : GoodRow (5743, 261) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5779 : GoodRow (5779, 2889) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 107 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5783 : GoodRow (5783, 2891) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5791 : GoodRow (5791, 965) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 193 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 193)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5807 : GoodRow (5807, 2903) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2903 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2903)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5827 : GoodRow (5827, 2913) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 971 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 971)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5839 : GoodRow (5839, 973) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 139 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5843 : GoodRow (5843, 127) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (127 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5851 : GoodRow (5851, 975) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5867 : GoodRow (5867, 2933) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 419 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 419)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5879 : GoodRow (5879, 2939) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2939 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2939)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5903 : GoodRow (5903, 2951) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 227 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 227)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5923 : GoodRow (5923, 2961) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5927 : GoodRow (5927, 2963) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2963 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2963)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5939 : GoodRow (5939, 2969) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (2969 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2969)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_5987 : GoodRow (5987, 2993) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (41 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6007 : GoodRow (6007, 3003) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 11 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6011 : GoodRow (6011, 601) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (601 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 601)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6043 : GoodRow (6043, 1007) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6047 : GoodRow (6047, 3023) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3023 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3023)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6067 : GoodRow (6067, 337) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (337 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 337)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6079 : GoodRow (6079, 1013) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1013 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1013)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6091 : GoodRow (6091, 29) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6131 : GoodRow (6131, 3065) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 613 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 613)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6143 : GoodRow (6143, 3071) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (37 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6151 : GoodRow (6151, 3075) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6163 : GoodRow (6163, 3081) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6199 : GoodRow (6199, 3099) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1033 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1033)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6203 : GoodRow (6203, 3101) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 443 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 443)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6211 : GoodRow (6211, 115) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6247 : GoodRow (6247, 347) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (347 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6263 : GoodRow (6263, 3131) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6271 : GoodRow (6271, 1045) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 11 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6287 : GoodRow (6287, 3143) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 449 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 449)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6299 : GoodRow (6299, 3149) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (47 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6311 : GoodRow (6311, 631) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (631 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 631)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6323 : GoodRow (6323, 3161) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (29 * 109 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6343 : GoodRow (6343, 3171) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6359 : GoodRow (6359, 187) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6367 : GoodRow (6367, 3183) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1061 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1061)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6379 : GoodRow (6379, 3189) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1063 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1063)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6427 : GoodRow (6427, 3213) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 7 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6451 : GoodRow (6451, 3225) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6491 : GoodRow (6491, 3245) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 11 * 59 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6547 : GoodRow (6547, 3273) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1091 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1091)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6551 : GoodRow (6551, 3275) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6563 : GoodRow (6563, 193) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (193 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 193)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6571 : GoodRow (6571, 3285) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6599 : GoodRow (6599, 3299) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3299 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3299)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6607 : GoodRow (6607, 3303) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 367 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 367),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6619 : GoodRow (6619, 3309) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1103)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6659 : GoodRow (6659, 3329) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3329 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3329)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6679 : GoodRow (6679, 477) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6691 : GoodRow (6691, 3345) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 223 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6703 : GoodRow (6703, 1117) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1117 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1117)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6719 : GoodRow (6719, 3359) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3359 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3359)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6763 : GoodRow (6763, 3381) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 7 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6779 : GoodRow (6779, 3389) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3389 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3389)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6791 : GoodRow (6791, 3395) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6803 : GoodRow (6803, 3401) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 179 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 179)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6823 : GoodRow (6823, 3411) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 379 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 379),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6827 : GoodRow (6827, 3413) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3413 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3413)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6863 : GoodRow (6863, 3431) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (47 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6871 : GoodRow (6871, 3435) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 229 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6883 : GoodRow (6883, 31) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6899 : GoodRow (6899, 3449) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3449 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3449)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6907 : GoodRow (6907, 3453) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1151)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6911 : GoodRow (6911, 3455) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 691 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 691)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6947 : GoodRow (6947, 3473) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 151 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6959 : GoodRow (6959, 3479) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6967 : GoodRow (6967, 1161) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6971 : GoodRow (6971, 205) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6983 : GoodRow (6983, 3491) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3491 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3491)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_6991 : GoodRow (6991, 233) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (233 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 233)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7019 : GoodRow (7019, 3509) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 11 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7027 : GoodRow (7027, 1171) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1171 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1171)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7039 : GoodRow (7039, 3519) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 17 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7043 : GoodRow (7043, 503) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (503 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 503)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7079 : GoodRow (7079, 3539) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3539 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3539)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7103 : GoodRow (7103, 3551) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (53 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7127 : GoodRow (7127, 509) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (509 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 509)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7151 : GoodRow (7151, 3575) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 11 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7159 : GoodRow (7159, 3579) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1193 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1193)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7187 : GoodRow (7187, 3593) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3593 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3593)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7207 : GoodRow (7207, 3603) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1201 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1201)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7211 : GoodRow (7211, 3605) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7219 : GoodRow (7219, 1203) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 401 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 401)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7243 : GoodRow (7243, 3621) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7247 : GoodRow (7247, 3623) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3623 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3623)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7283 : GoodRow (7283, 3641) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 331 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 331)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7307 : GoodRow (7307, 3653) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 281 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7331 : GoodRow (7331, 733) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (733 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 733)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7351 : GoodRow (7351, 1225) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 7 * 7 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7411 : GoodRow (7411, 3705) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 13 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7451 : GoodRow (7451, 149) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (149 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7459 : GoodRow (7459, 3729) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 113 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7487 : GoodRow (7487, 3743) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 197 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 197)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7499 : GoodRow (7499, 3749) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (23 * 163 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 163)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7507 : GoodRow (7507, 417) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 139 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 139)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7523 : GoodRow (7523, 3761) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3761 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3761)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7547 : GoodRow (7547, 3773) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 * 7 * 11 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7559 : GoodRow (7559, 3779) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3779 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3779)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7583 : GoodRow (7583, 3791) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 223 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7591 : GoodRow (7591, 253) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7603 : GoodRow (7603, 3801) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 181 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 181),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7607 : GoodRow (7607, 3803) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3803 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3803)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7639 : GoodRow (7639, 1273) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7643 : GoodRow (7643, 3821) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3821 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3821)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7687 : GoodRow (7687, 427) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7691 : GoodRow (7691, 3845) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 769 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 769)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7699 : GoodRow (7699, 3849) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1283 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1283)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7703 : GoodRow (7703, 3851) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3851 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3851)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7723 : GoodRow (7723, 3861) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 11 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7727 : GoodRow (7727, 3863) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3863 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3863)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7759 : GoodRow (7759, 3879) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 431 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 431),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7823 : GoodRow (7823, 3911) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3911 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3911)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7867 : GoodRow (7867, 3933) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 19 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7879 : GoodRow (7879, 3939) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 13 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7883 : GoodRow (7883, 3941) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 563 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 563)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7907 : GoodRow (7907, 3953) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (59 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7919 : GoodRow (7919, 3959) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (37 * 107 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7927 : GoodRow (7927, 3963) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1321 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1321)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7951 : GoodRow (7951, 1325) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_7963 : GoodRow (7963, 1327) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1327 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1327)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8011 : GoodRow (8011, 1335) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 89 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8039 : GoodRow (8039, 4019) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4019 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4019)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8059 : GoodRow (8059, 4029) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8087 : GoodRow (8087, 4043) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 311 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 311)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8111 : GoodRow (8111, 4055) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 811 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 811)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8123 : GoodRow (8123, 4061) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8147 : GoodRow (8147, 4073) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4073 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4073)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8167 : GoodRow (8167, 4083) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1361 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1361)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8171 : GoodRow (8171, 4085) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 19 * 43 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8179 : GoodRow (8179, 4089) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 29 * 47 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8191 : GoodRow (8191, 455) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 7 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8219 : GoodRow (8219, 4109) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 587 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 587)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8231 : GoodRow (8231, 4115) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 823 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 823)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8243 : GoodRow (8243, 4121) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (13 * 317 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 317)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8263 : GoodRow (8263, 4131) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 3 * 3 * 17 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8287 : GoodRow (8287, 4143) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1381 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1381)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8291 : GoodRow (8291, 4145) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 829 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 829)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8311 : GoodRow (8311, 4155) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 277 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 277),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8363 : GoodRow (8363, 4181) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (37 * 113 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8387 : GoodRow (8387, 4193) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 599 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 599)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8419 : GoodRow (8419, 4209) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 23 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8423 : GoodRow (8423, 4211) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4211 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4211)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8431 : GoodRow (8431, 4215) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 281 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8443 : GoodRow (8443, 4221) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 67 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8447 : GoodRow (8447, 4223) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (41 * 103 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8467 : GoodRow (8467, 4233) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 17 * 83 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8527 : GoodRow (8527, 1421) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 7 * 29 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8539 : GoodRow (8539, 4269) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1423 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1423)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8543 : GoodRow (8543, 4271) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4271 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4271)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8563 : GoodRow (8563, 4281) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1427 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1427)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8599 : GoodRow (8599, 4299) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1433 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1433)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8623 : GoodRow (8623, 4311) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 479 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 479),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8627 : GoodRow (8627, 4313) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (19 * 227 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 227)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8647 : GoodRow (8647, 4323) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 131 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8663 : GoodRow (8663, 4331) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (61 * 71 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8699 : GoodRow (8699, 4349) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4349 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4349)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8707 : GoodRow (8707, 1451) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (1451 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1451)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8719 : GoodRow (8719, 4359) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1453 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1453)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8731 : GoodRow (8731, 4365) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 97 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8747 : GoodRow (8747, 4373) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4373 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4373)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8779 : GoodRow (8779, 209) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 19 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8783 : GoodRow (8783, 4391) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4391 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4391)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8803 : GoodRow (8803, 1467) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 163 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 163),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8807 : GoodRow (8807, 4403) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 17 * 37 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8819 : GoodRow (8819, 4409) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4409 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4409)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8831 : GoodRow (8831, 883) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (883 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 883)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8839 : GoodRow (8839, 4419) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 491 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 491),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8863 : GoodRow (8863, 4431) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 7 * 211 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8867 : GoodRow (8867, 4433) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 13 * 31 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8887 : GoodRow (8887, 4443) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1481 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1481)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8923 : GoodRow (8923, 4461) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1487 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1487)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8951 : GoodRow (8951, 25) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (5 * 5 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8963 : GoodRow (8963, 4481) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (4481 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4481)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8971 : GoodRow (8971, 4485) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 13 * 23 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_8999 : GoodRow (8999, 4499) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (11 * 409 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 409)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9007 : GoodRow (9007, 4503) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 19 * 79 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9011 : GoodRow (9011, 901) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (17 * 53 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9043 : GoodRow (9043, 4521) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 11 * 137 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9059 : GoodRow (9059, 647) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (647 : Nat) at hd
  simp only [Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 647)] at hd
  rcases hd with rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9067 : GoodRow (9067, 4533) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1511 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1511)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9091 : GoodRow (9091, 4545) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 5 * 101 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9103 : GoodRow (9103, 1517) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (37 * 41 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9127 : GoodRow (9127, 4563) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 3 * 13 * 13 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9151 : GoodRow (9151, 4575) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 5 * 5 * 61 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 61),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9187 : GoodRow (9187, 4593) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 1531 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1531)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9199 : GoodRow (9199, 4599) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (3 * 3 * 7 * 73 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73),
    or_assoc] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9203 : GoodRow (9203, 4601) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (43 * 107 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9227 : GoodRow (9227, 4613) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (7 * 659 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 659)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private theorem row_9239 : GoodRow (9239, 4619) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_
  intro q hq hd
  change q ∣ (31 * 149 : Nat) at hd
  simp only [hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)] at hd
  rcases hd with rfl | rfl
  all_goals reduce_mod_char <;> decide

private def block00 : List (Nat × Nat) := [(7, 3), (11, 5), (19, 9), (23, 11), (31, 15), (43, 21),
    (47, 23), (59, 29), (67, 11), (71, 35), (79, 39), (83, 41),
    (103, 17), (107, 53), (127, 63), (131, 65), (139, 69), (151, 25),
    (163, 81), (167, 83), (179, 89), (191, 95), (199, 99), (211, 105),
    (223, 111)]

private theorem block00_sound (r : Nat × Nat) (hr : r ∈ block00) : GoodRow r := by
  simp only [block00, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_7
  · exact row_11
  · exact row_19
  · exact row_23
  · exact row_31
  · exact row_43
  · exact row_47
  · exact row_59
  · exact row_67
  · exact row_71
  · exact row_79
  · exact row_83
  · exact row_103
  · exact row_107
  · exact row_127
  · exact row_131
  · exact row_139
  · exact row_151
  · exact row_163
  · exact row_167
  · exact row_179
  · exact row_191
  · exact row_199
  · exact row_211
  · exact row_223

private def block01 : List (Nat × Nat) := [(227, 113), (239, 119), (251, 125), (263, 131), (271, 15), (283, 141),
    (307, 17), (311, 155), (331, 165), (347, 173), (359, 179), (367, 61),
    (379, 189), (383, 191), (419, 209), (431, 43), (439, 73), (443, 221),
    (463, 231), (467, 233), (479, 239), (487, 243), (491, 49), (499, 83),
    (503, 251)]

private theorem block01_sound (r : Nat × Nat) (hr : r ∈ block01) : GoodRow r := by
  simp only [block01, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_227
  · exact row_239
  · exact row_251
  · exact row_263
  · exact row_271
  · exact row_283
  · exact row_307
  · exact row_311
  · exact row_331
  · exact row_347
  · exact row_359
  · exact row_367
  · exact row_379
  · exact row_383
  · exact row_419
  · exact row_431
  · exact row_439
  · exact row_443
  · exact row_463
  · exact row_467
  · exact row_479
  · exact row_487
  · exact row_491
  · exact row_499
  · exact row_503

private def block02 : List (Nat × Nat) := [(523, 29), (547, 7), (563, 281), (571, 285), (587, 293), (599, 299),
    (607, 303), (619, 103), (631, 315), (643, 107), (647, 323), (659, 329),
    (683, 31), (691, 345), (719, 359), (727, 121), (739, 369), (743, 371),
    (751, 375), (787, 131), (811, 405), (823, 411), (827, 413), (839, 419),
    (859, 429)]

private theorem block02_sound (r : Nat × Nat) (hr : r ∈ block02) : GoodRow r := by
  simp only [block02, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_523
  · exact row_547
  · exact row_563
  · exact row_571
  · exact row_587
  · exact row_599
  · exact row_607
  · exact row_619
  · exact row_631
  · exact row_643
  · exact row_647
  · exact row_659
  · exact row_683
  · exact row_691
  · exact row_719
  · exact row_727
  · exact row_739
  · exact row_743
  · exact row_751
  · exact row_787
  · exact row_811
  · exact row_823
  · exact row_827
  · exact row_839
  · exact row_859

private def block03 : List (Nat × Nat) := [(863, 431), (883, 63), (887, 443), (907, 453), (911, 455), (919, 153),
    (947, 473), (967, 161), (971, 485), (983, 491), (991, 165), (1019, 509),
    (1031, 515), (1039, 519), (1051, 105), (1063, 531), (1087, 543), (1091, 109),
    (1103, 551), (1123, 561), (1151, 575), (1163, 581), (1171, 117), (1187, 593),
    (1223, 47)]

private theorem block03_sound (r : Nat × Nat) (hr : r ∈ block03) : GoodRow r := by
  simp only [block03, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_863
  · exact row_883
  · exact row_887
  · exact row_907
  · exact row_911
  · exact row_919
  · exact row_947
  · exact row_967
  · exact row_971
  · exact row_983
  · exact row_991
  · exact row_1019
  · exact row_1031
  · exact row_1039
  · exact row_1051
  · exact row_1063
  · exact row_1087
  · exact row_1091
  · exact row_1103
  · exact row_1123
  · exact row_1151
  · exact row_1163
  · exact row_1171
  · exact row_1187
  · exact row_1223

private def block04 : List (Nat × Nat) := [(1231, 615), (1259, 629), (1279, 639), (1283, 641), (1291, 645), (1303, 217),
    (1307, 653), (1319, 659), (1327, 663), (1367, 683), (1399, 233), (1423, 711),
    (1427, 713), (1439, 719), (1447, 723), (1451, 725), (1459, 729), (1471, 147),
    (1483, 741), (1487, 743), (1499, 749), (1511, 151), (1523, 761), (1531, 85),
    (1543, 257)]

private theorem block04_sound (r : Nat × Nat) (hr : r ∈ block04) : GoodRow r := by
  simp only [block04, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1231
  · exact row_1259
  · exact row_1279
  · exact row_1283
  · exact row_1291
  · exact row_1303
  · exact row_1307
  · exact row_1319
  · exact row_1327
  · exact row_1367
  · exact row_1399
  · exact row_1423
  · exact row_1427
  · exact row_1439
  · exact row_1447
  · exact row_1451
  · exact row_1459
  · exact row_1471
  · exact row_1483
  · exact row_1487
  · exact row_1499
  · exact row_1511
  · exact row_1523
  · exact row_1531
  · exact row_1543

private def block05 : List (Nat × Nat) := [(1559, 779), (1567, 783), (1571, 785), (1579, 789), (1583, 113), (1607, 803),
    (1619, 809), (1627, 813), (1663, 831), (1667, 833), (1699, 849), (1723, 861),
    (1747, 873), (1759, 293), (1783, 297), (1787, 893), (1811, 905), (1823, 911),
    (1831, 915), (1847, 923), (1867, 311), (1871, 17), (1879, 313), (1907, 953),
    (1931, 965)]

private theorem block05_sound (r : Nat × Nat) (hr : r ∈ block05) : GoodRow r := by
  simp only [block05, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1559
  · exact row_1567
  · exact row_1571
  · exact row_1579
  · exact row_1583
  · exact row_1607
  · exact row_1619
  · exact row_1627
  · exact row_1663
  · exact row_1667
  · exact row_1699
  · exact row_1723
  · exact row_1747
  · exact row_1759
  · exact row_1783
  · exact row_1787
  · exact row_1811
  · exact row_1823
  · exact row_1831
  · exact row_1847
  · exact row_1867
  · exact row_1871
  · exact row_1879
  · exact row_1907
  · exact row_1931

private def block06 : List (Nat × Nat) := [(1951, 975), (1979, 989), (1987, 993), (1999, 999), (2003, 1001), (2011, 1005),
    (2027, 1013), (2039, 1019), (2063, 1031), (2083, 1041), (2087, 1043), (2099, 1049),
    (2111, 211), (2131, 71), (2143, 1071), (2179, 121), (2203, 367), (2207, 1103),
    (2239, 1119), (2243, 1121), (2251, 125), (2267, 1133), (2287, 381), (2311, 1155),
    (2339, 1169)]

private theorem block06_sound (r : Nat × Nat) (hr : r ∈ block06) : GoodRow r := by
  simp only [block06, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_1951
  · exact row_1979
  · exact row_1987
  · exact row_1999
  · exact row_2003
  · exact row_2011
  · exact row_2027
  · exact row_2039
  · exact row_2063
  · exact row_2083
  · exact row_2087
  · exact row_2099
  · exact row_2111
  · exact row_2131
  · exact row_2143
  · exact row_2179
  · exact row_2203
  · exact row_2207
  · exact row_2239
  · exact row_2243
  · exact row_2251
  · exact row_2267
  · exact row_2287
  · exact row_2311
  · exact row_2339

private def block07 : List (Nat × Nat) := [(2347, 1173), (2351, 1175), (2371, 1185), (2383, 397), (2399, 1199), (2411, 1205),
    (2423, 1211), (2447, 1223), (2459, 1229), (2467, 1233), (2503, 1251), (2531, 1265),
    (2539, 1269), (2543, 1271), (2551, 75), (2579, 1289), (2591, 259), (2647, 1323),
    (2659, 1329), (2663, 1331), (2671, 445), (2683, 1341), (2687, 1343), (2699, 1349),
    (2707, 1353)]

private theorem block07_sound (r : Nat × Nat) (hr : r ∈ block07) : GoodRow r := by
  simp only [block07, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_2347
  · exact row_2351
  · exact row_2371
  · exact row_2383
  · exact row_2399
  · exact row_2411
  · exact row_2423
  · exact row_2447
  · exact row_2459
  · exact row_2467
  · exact row_2503
  · exact row_2531
  · exact row_2539
  · exact row_2543
  · exact row_2551
  · exact row_2579
  · exact row_2591
  · exact row_2647
  · exact row_2659
  · exact row_2663
  · exact row_2671
  · exact row_2683
  · exact row_2687
  · exact row_2699
  · exact row_2707

private def block08 : List (Nat × Nat) := [(2711, 1355), (2719, 1359), (2731, 1365), (2767, 1383), (2791, 279), (2803, 467),
    (2819, 1409), (2843, 203), (2851, 19), (2879, 1439), (2887, 39), (2903, 1451),
    (2927, 209), (2939, 1469), (2963, 1481), (2971, 495), (2999, 1499), (3011, 1505),
    (3019, 503), (3023, 1511), (3067, 511), (3079, 57), (3083, 1541), (3119, 1559),
    (3163, 1581)]

private theorem block08_sound (r : Nat × Nat) (hr : r ∈ block08) : GoodRow r := by
  simp only [block08, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_2711
  · exact row_2719
  · exact row_2731
  · exact row_2767
  · exact row_2791
  · exact row_2803
  · exact row_2819
  · exact row_2843
  · exact row_2851
  · exact row_2879
  · exact row_2887
  · exact row_2903
  · exact row_2927
  · exact row_2939
  · exact row_2963
  · exact row_2971
  · exact row_2999
  · exact row_3011
  · exact row_3019
  · exact row_3023
  · exact row_3067
  · exact row_3079
  · exact row_3083
  · exact row_3119
  · exact row_3163

private def block09 : List (Nat × Nat) := [(3167, 1583), (3187, 59), (3191, 319), (3203, 1601), (3251, 1625), (3259, 1629),
    (3271, 1635), (3299, 1649), (3307, 1653), (3319, 553), (3323, 1661), (3331, 1665),
    (3343, 557), (3347, 1673), (3359, 1679), (3371, 1685), (3391, 1695), (3407, 1703),
    (3463, 1731), (3467, 1733), (3491, 1745), (3499, 583), (3511, 135), (3527, 1763),
    (3539, 1769)]

private theorem block09_sound (r : Nat × Nat) (hr : r ∈ block09) : GoodRow r := by
  simp only [block09, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_3167
  · exact row_3187
  · exact row_3191
  · exact row_3203
  · exact row_3251
  · exact row_3259
  · exact row_3271
  · exact row_3299
  · exact row_3307
  · exact row_3319
  · exact row_3323
  · exact row_3331
  · exact row_3343
  · exact row_3347
  · exact row_3359
  · exact row_3371
  · exact row_3391
  · exact row_3407
  · exact row_3463
  · exact row_3467
  · exact row_3491
  · exact row_3499
  · exact row_3511
  · exact row_3527
  · exact row_3539

private def block10 : List (Nat × Nat) := [(3547, 1773), (3559, 1779), (3571, 1785), (3583, 1791), (3607, 601), (3623, 1811),
    (3631, 605), (3643, 1821), (3659, 1829), (3671, 1835), (3691, 369), (3719, 1859),
    (3727, 1863), (3739, 623), (3767, 1883), (3779, 1889), (3803, 1901), (3823, 1911),
    (3847, 641), (3851, 11), (3863, 1931), (3907, 651), (3911, 1955), (3919, 1959),
    (3923, 1961)]

private theorem block10_sound (r : Nat × Nat) (hr : r ∈ block10) : GoodRow r := by
  simp only [block10, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_3547
  · exact row_3559
  · exact row_3571
  · exact row_3583
  · exact row_3607
  · exact row_3623
  · exact row_3631
  · exact row_3643
  · exact row_3659
  · exact row_3671
  · exact row_3691
  · exact row_3719
  · exact row_3727
  · exact row_3739
  · exact row_3767
  · exact row_3779
  · exact row_3803
  · exact row_3823
  · exact row_3847
  · exact row_3851
  · exact row_3863
  · exact row_3907
  · exact row_3911
  · exact row_3919
  · exact row_3923

private def block11 : List (Nat × Nat) := [(3931, 1965), (3943, 1971), (3947, 1973), (3967, 661), (4003, 2001), (4007, 2003),
    (4019, 49), (4027, 2013), (4051, 405), (4079, 2039), (4091, 2045), (4099, 683),
    (4111, 411), (4127, 2063), (4139, 2069), (4159, 2079), (4211, 2105), (4219, 2109),
    (4231, 2115), (4243, 2121), (4259, 2129), (4271, 2135), (4283, 2141), (4327, 2163),
    (4339, 241)]

private theorem block11_sound (r : Nat × Nat) (hr : r ∈ block11) : GoodRow r := by
  simp only [block11, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_3931
  · exact row_3943
  · exact row_3947
  · exact row_3967
  · exact row_4003
  · exact row_4007
  · exact row_4019
  · exact row_4027
  · exact row_4051
  · exact row_4079
  · exact row_4091
  · exact row_4099
  · exact row_4111
  · exact row_4127
  · exact row_4139
  · exact row_4159
  · exact row_4211
  · exact row_4219
  · exact row_4231
  · exact row_4243
  · exact row_4259
  · exact row_4271
  · exact row_4283
  · exact row_4327
  · exact row_4339

private def block12 : List (Nat × Nat) := [(4363, 2181), (4391, 2195), (4423, 2211), (4447, 2223), (4451, 2225), (4463, 2231),
    (4483, 747), (4507, 2253), (4519, 2259), (4523, 2261), (4547, 2273), (4567, 2283),
    (4583, 2291), (4591, 135), (4603, 2301), (4639, 2319), (4643, 2321), (4651, 2325),
    (4663, 2331), (4679, 2339), (4691, 2345), (4703, 2351), (4723, 2361), (4751, 2375),
    (4759, 2379)]

private theorem block12_sound (r : Nat × Nat) (hr : r ∈ block12) : GoodRow r := by
  simp only [block12, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_4363
  · exact row_4391
  · exact row_4423
  · exact row_4447
  · exact row_4451
  · exact row_4463
  · exact row_4483
  · exact row_4507
  · exact row_4519
  · exact row_4523
  · exact row_4547
  · exact row_4567
  · exact row_4583
  · exact row_4591
  · exact row_4603
  · exact row_4639
  · exact row_4643
  · exact row_4651
  · exact row_4663
  · exact row_4679
  · exact row_4691
  · exact row_4703
  · exact row_4723
  · exact row_4751
  · exact row_4759

private def block13 : List (Nat × Nat) := [(4783, 797), (4787, 2393), (4799, 2399), (4831, 2415), (4871, 2435), (4903, 2451),
    (4919, 2459), (4931, 2465), (4943, 2471), (4951, 165), (4967, 2483), (4987, 2493),
    (4999, 2499), (5003, 2501), (5011, 835), (5023, 2511), (5039, 2519), (5051, 2525),
    (5059, 843), (5087, 2543), (5099, 2549), (5107, 69), (5119, 2559), (5147, 2573),
    (5167, 369)]

private theorem block13_sound (r : Nat × Nat) (hr : r ∈ block13) : GoodRow r := by
  simp only [block13, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_4783
  · exact row_4787
  · exact row_4799
  · exact row_4831
  · exact row_4871
  · exact row_4903
  · exact row_4919
  · exact row_4931
  · exact row_4943
  · exact row_4951
  · exact row_4967
  · exact row_4987
  · exact row_4999
  · exact row_5003
  · exact row_5011
  · exact row_5023
  · exact row_5039
  · exact row_5051
  · exact row_5059
  · exact row_5087
  · exact row_5099
  · exact row_5107
  · exact row_5119
  · exact row_5147
  · exact row_5167

private def block14 : List (Nat × Nat) := [(5171, 235), (5179, 863), (5227, 871), (5231, 2615), (5279, 2639), (5303, 2651),
    (5323, 887), (5347, 2673), (5351, 535), (5387, 2693), (5399, 2699), (5407, 2703),
    (5419, 2709), (5431, 2715), (5443, 2721), (5471, 2735), (5479, 2739), (5483, 2741),
    (5503, 2751), (5507, 2753), (5519, 2759), (5527, 921), (5531, 395), (5563, 2781),
    (5591, 559)]

private theorem block14_sound (r : Nat × Nat) (hr : r ∈ block14) : GoodRow r := by
  simp only [block14, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5171
  · exact row_5179
  · exact row_5227
  · exact row_5231
  · exact row_5279
  · exact row_5303
  · exact row_5323
  · exact row_5347
  · exact row_5351
  · exact row_5387
  · exact row_5399
  · exact row_5407
  · exact row_5419
  · exact row_5431
  · exact row_5443
  · exact row_5471
  · exact row_5479
  · exact row_5483
  · exact row_5503
  · exact row_5507
  · exact row_5519
  · exact row_5527
  · exact row_5531
  · exact row_5563
  · exact row_5591

private def block15 : List (Nat × Nat) := [(5623, 937), (5639, 2819), (5647, 2823), (5651, 2825), (5659, 943), (5683, 2841),
    (5711, 2855), (5743, 261), (5779, 2889), (5783, 2891), (5791, 965), (5807, 2903),
    (5827, 2913), (5839, 973), (5843, 127), (5851, 975), (5867, 2933), (5879, 2939),
    (5903, 2951), (5923, 2961), (5927, 2963), (5939, 2969), (5987, 2993), (6007, 3003),
    (6011, 601)]

private theorem block15_sound (r : Nat × Nat) (hr : r ∈ block15) : GoodRow r := by
  simp only [block15, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_5623
  · exact row_5639
  · exact row_5647
  · exact row_5651
  · exact row_5659
  · exact row_5683
  · exact row_5711
  · exact row_5743
  · exact row_5779
  · exact row_5783
  · exact row_5791
  · exact row_5807
  · exact row_5827
  · exact row_5839
  · exact row_5843
  · exact row_5851
  · exact row_5867
  · exact row_5879
  · exact row_5903
  · exact row_5923
  · exact row_5927
  · exact row_5939
  · exact row_5987
  · exact row_6007
  · exact row_6011

private def block16 : List (Nat × Nat) := [(6043, 1007), (6047, 3023), (6067, 337), (6079, 1013), (6091, 29), (6131, 3065),
    (6143, 3071), (6151, 3075), (6163, 3081), (6199, 3099), (6203, 3101), (6211, 115),
    (6247, 347), (6263, 3131), (6271, 1045), (6287, 3143), (6299, 3149), (6311, 631),
    (6323, 3161), (6343, 3171), (6359, 187), (6367, 3183), (6379, 3189), (6427, 3213),
    (6451, 3225)]

private theorem block16_sound (r : Nat × Nat) (hr : r ∈ block16) : GoodRow r := by
  simp only [block16, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_6043
  · exact row_6047
  · exact row_6067
  · exact row_6079
  · exact row_6091
  · exact row_6131
  · exact row_6143
  · exact row_6151
  · exact row_6163
  · exact row_6199
  · exact row_6203
  · exact row_6211
  · exact row_6247
  · exact row_6263
  · exact row_6271
  · exact row_6287
  · exact row_6299
  · exact row_6311
  · exact row_6323
  · exact row_6343
  · exact row_6359
  · exact row_6367
  · exact row_6379
  · exact row_6427
  · exact row_6451

private def block17 : List (Nat × Nat) := [(6491, 3245), (6547, 3273), (6551, 3275), (6563, 193), (6571, 3285), (6599, 3299),
    (6607, 3303), (6619, 3309), (6659, 3329), (6679, 477), (6691, 3345), (6703, 1117),
    (6719, 3359), (6763, 3381), (6779, 3389), (6791, 3395), (6803, 3401), (6823, 3411),
    (6827, 3413), (6863, 3431), (6871, 3435), (6883, 31), (6899, 3449), (6907, 3453),
    (6911, 3455)]

private theorem block17_sound (r : Nat × Nat) (hr : r ∈ block17) : GoodRow r := by
  simp only [block17, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_6491
  · exact row_6547
  · exact row_6551
  · exact row_6563
  · exact row_6571
  · exact row_6599
  · exact row_6607
  · exact row_6619
  · exact row_6659
  · exact row_6679
  · exact row_6691
  · exact row_6703
  · exact row_6719
  · exact row_6763
  · exact row_6779
  · exact row_6791
  · exact row_6803
  · exact row_6823
  · exact row_6827
  · exact row_6863
  · exact row_6871
  · exact row_6883
  · exact row_6899
  · exact row_6907
  · exact row_6911

private def block18 : List (Nat × Nat) := [(6947, 3473), (6959, 3479), (6967, 1161), (6971, 205), (6983, 3491), (6991, 233),
    (7019, 3509), (7027, 1171), (7039, 3519), (7043, 503), (7079, 3539), (7103, 3551),
    (7127, 509), (7151, 3575), (7159, 3579), (7187, 3593), (7207, 3603), (7211, 3605),
    (7219, 1203), (7243, 3621), (7247, 3623), (7283, 3641), (7307, 3653), (7331, 733),
    (7351, 1225)]

private theorem block18_sound (r : Nat × Nat) (hr : r ∈ block18) : GoodRow r := by
  simp only [block18, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_6947
  · exact row_6959
  · exact row_6967
  · exact row_6971
  · exact row_6983
  · exact row_6991
  · exact row_7019
  · exact row_7027
  · exact row_7039
  · exact row_7043
  · exact row_7079
  · exact row_7103
  · exact row_7127
  · exact row_7151
  · exact row_7159
  · exact row_7187
  · exact row_7207
  · exact row_7211
  · exact row_7219
  · exact row_7243
  · exact row_7247
  · exact row_7283
  · exact row_7307
  · exact row_7331
  · exact row_7351

private def block19 : List (Nat × Nat) := [(7411, 3705), (7451, 149), (7459, 3729), (7487, 3743), (7499, 3749), (7507, 417),
    (7523, 3761), (7547, 3773), (7559, 3779), (7583, 3791), (7591, 253), (7603, 3801),
    (7607, 3803), (7639, 1273), (7643, 3821), (7687, 427), (7691, 3845), (7699, 3849),
    (7703, 3851), (7723, 3861), (7727, 3863), (7759, 3879), (7823, 3911), (7867, 3933),
    (7879, 3939)]

private theorem block19_sound (r : Nat × Nat) (hr : r ∈ block19) : GoodRow r := by
  simp only [block19, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_7411
  · exact row_7451
  · exact row_7459
  · exact row_7487
  · exact row_7499
  · exact row_7507
  · exact row_7523
  · exact row_7547
  · exact row_7559
  · exact row_7583
  · exact row_7591
  · exact row_7603
  · exact row_7607
  · exact row_7639
  · exact row_7643
  · exact row_7687
  · exact row_7691
  · exact row_7699
  · exact row_7703
  · exact row_7723
  · exact row_7727
  · exact row_7759
  · exact row_7823
  · exact row_7867
  · exact row_7879

private def block20 : List (Nat × Nat) := [(7883, 3941), (7907, 3953), (7919, 3959), (7927, 3963), (7951, 1325), (7963, 1327),
    (8011, 1335), (8039, 4019), (8059, 4029), (8087, 4043), (8111, 4055), (8123, 4061),
    (8147, 4073), (8167, 4083), (8171, 4085), (8179, 4089), (8191, 455), (8219, 4109),
    (8231, 4115), (8243, 4121), (8263, 4131), (8287, 4143), (8291, 4145), (8311, 4155),
    (8363, 4181)]

private theorem block20_sound (r : Nat × Nat) (hr : r ∈ block20) : GoodRow r := by
  simp only [block20, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_7883
  · exact row_7907
  · exact row_7919
  · exact row_7927
  · exact row_7951
  · exact row_7963
  · exact row_8011
  · exact row_8039
  · exact row_8059
  · exact row_8087
  · exact row_8111
  · exact row_8123
  · exact row_8147
  · exact row_8167
  · exact row_8171
  · exact row_8179
  · exact row_8191
  · exact row_8219
  · exact row_8231
  · exact row_8243
  · exact row_8263
  · exact row_8287
  · exact row_8291
  · exact row_8311
  · exact row_8363

private def block21 : List (Nat × Nat) := [(8387, 4193), (8419, 4209), (8423, 4211), (8431, 4215), (8443, 4221), (8447, 4223),
    (8467, 4233), (8527, 1421), (8539, 4269), (8543, 4271), (8563, 4281), (8599, 4299),
    (8623, 4311), (8627, 4313), (8647, 4323), (8663, 4331), (8699, 4349), (8707, 1451),
    (8719, 4359), (8731, 4365), (8747, 4373), (8779, 209), (8783, 4391), (8803, 1467),
    (8807, 4403)]

private theorem block21_sound (r : Nat × Nat) (hr : r ∈ block21) : GoodRow r := by
  simp only [block21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_8387
  · exact row_8419
  · exact row_8423
  · exact row_8431
  · exact row_8443
  · exact row_8447
  · exact row_8467
  · exact row_8527
  · exact row_8539
  · exact row_8543
  · exact row_8563
  · exact row_8599
  · exact row_8623
  · exact row_8627
  · exact row_8647
  · exact row_8663
  · exact row_8699
  · exact row_8707
  · exact row_8719
  · exact row_8731
  · exact row_8747
  · exact row_8779
  · exact row_8783
  · exact row_8803
  · exact row_8807

private def block22 : List (Nat × Nat) := [(8819, 4409), (8831, 883), (8839, 4419), (8863, 4431), (8867, 4433), (8887, 4443),
    (8923, 4461), (8951, 25), (8963, 4481), (8971, 4485), (8999, 4499), (9007, 4503),
    (9011, 901), (9043, 4521), (9059, 647), (9067, 4533), (9091, 4545), (9103, 1517),
    (9127, 4563), (9151, 4575), (9187, 4593), (9199, 4599), (9203, 4601), (9227, 4613),
    (9239, 4619)]

private theorem block22_sound (r : Nat × Nat) (hr : r ∈ block22) : GoodRow r := by
  simp only [block22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_8819
  · exact row_8831
  · exact row_8839
  · exact row_8863
  · exact row_8867
  · exact row_8887
  · exact row_8923
  · exact row_8951
  · exact row_8963
  · exact row_8971
  · exact row_8999
  · exact row_9007
  · exact row_9011
  · exact row_9043
  · exact row_9059
  · exact row_9067
  · exact row_9091
  · exact row_9103
  · exact row_9127
  · exact row_9151
  · exact row_9187
  · exact row_9199
  · exact row_9203
  · exact row_9227
  · exact row_9239

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem rows_sound (r : Nat × Nat) (hr : r ∈ rows) : GoodRow r := by
  change r ∈ block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 at hr
  simp only [List.mem_append] at hr
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
  · exact block00_sound r h0
  · exact block01_sound r h1
  · exact block02_sound r h2
  · exact block03_sound r h3
  · exact block04_sound r h4
  · exact block05_sound r h5
  · exact block06_sound r h6
  · exact block07_sound r h7
  · exact block08_sound r h8
  · exact block09_sound r h9
  · exact block10_sound r h10
  · exact block11_sound r h11
  · exact block12_sound r h12
  · exact block13_sound r h13
  · exact block14_sound r h14
  · exact block15_sound r h15
  · exact block16_sound r h16
  · exact block17_sound r h17
  · exact block18_sound r h18
  · exact block19_sound r h19
  · exact block20_sound r h20
  · exact block21_sound r h21
  · exact block22_sound r h22

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem rows_length : rows.length = 575 := by decide

/- A zero marker records a prime in rows; a nonzero marker is a proper
   divisor of the corresponding number. This includes all 4*k+7,
   0 ≤ k < 2309, without assuming their primality. -/
private def coverageSieve : List (Nat × Nat) := [(7, 0), (11, 0), (15, 3), (19, 0), (23, 0), (27, 3),
    (31, 0), (35, 5), (39, 3), (43, 0), (47, 0), (51, 3),
    (55, 5), (59, 0), (63, 3), (67, 0), (71, 0), (75, 3),
    (79, 0), (83, 0), (87, 3), (91, 7), (95, 5), (99, 3),
    (103, 0), (107, 0), (111, 3), (115, 5), (119, 7), (123, 3),
    (127, 0), (131, 0), (135, 3), (139, 0), (143, 11), (147, 3),
    (151, 0), (155, 5), (159, 3), (163, 0), (167, 0), (171, 3),
    (175, 5), (179, 0), (183, 3), (187, 11), (191, 0), (195, 3),
    (199, 0), (203, 7), (207, 3), (211, 0), (215, 5), (219, 3),
    (223, 0), (227, 0), (231, 3), (235, 5), (239, 0), (243, 3),
    (247, 13), (251, 0), (255, 3), (259, 7), (263, 0), (267, 3),
    (271, 0), (275, 5), (279, 3), (283, 0), (287, 7), (291, 3),
    (295, 5), (299, 13), (303, 3), (307, 0), (311, 0), (315, 3),
    (319, 11), (323, 17), (327, 3), (331, 0), (335, 5), (339, 3),
    (343, 7), (347, 0), (351, 3), (355, 5), (359, 0), (363, 3),
    (367, 0), (371, 7), (375, 3), (379, 0), (383, 0), (387, 3),
    (391, 17), (395, 5), (399, 3), (403, 13), (407, 11), (411, 3),
    (415, 5), (419, 0), (423, 3), (427, 7), (431, 0), (435, 3),
    (439, 0), (443, 0), (447, 3), (451, 11), (455, 5), (459, 3),
    (463, 0), (467, 0), (471, 3), (475, 5), (479, 0), (483, 3),
    (487, 0), (491, 0), (495, 3), (499, 0), (503, 0), (507, 3),
    (511, 7), (515, 5), (519, 3), (523, 0), (527, 17), (531, 3),
    (535, 5), (539, 7), (543, 3), (547, 0), (551, 19), (555, 3),
    (559, 13), (563, 0), (567, 3), (571, 0), (575, 5), (579, 3),
    (583, 11), (587, 0), (591, 3), (595, 5), (599, 0), (603, 3),
    (607, 0), (611, 13), (615, 3), (619, 0), (623, 7), (627, 3),
    (631, 0), (635, 5), (639, 3), (643, 0), (647, 0), (651, 3),
    (655, 5), (659, 0), (663, 3), (667, 23), (671, 11), (675, 3),
    (679, 7), (683, 0), (687, 3), (691, 0), (695, 5), (699, 3),
    (703, 19), (707, 7), (711, 3), (715, 5), (719, 0), (723, 3),
    (727, 0), (731, 17), (735, 3), (739, 0), (743, 0), (747, 3),
    (751, 0), (755, 5), (759, 3), (763, 7), (767, 13), (771, 3),
    (775, 5), (779, 19), (783, 3), (787, 0), (791, 7), (795, 3),
    (799, 17), (803, 11), (807, 3), (811, 0), (815, 5), (819, 3),
    (823, 0), (827, 0), (831, 3), (835, 5), (839, 0), (843, 3),
    (847, 7), (851, 23), (855, 3), (859, 0), (863, 0), (867, 3),
    (871, 13), (875, 5), (879, 3), (883, 0), (887, 0), (891, 3),
    (895, 5), (899, 29), (903, 3), (907, 0), (911, 0), (915, 3),
    (919, 0), (923, 13), (927, 3), (931, 7), (935, 5), (939, 3),
    (943, 23), (947, 0), (951, 3), (955, 5), (959, 7), (963, 3),
    (967, 0), (971, 0), (975, 3), (979, 11), (983, 0), (987, 3),
    (991, 0), (995, 5), (999, 3), (1003, 17), (1007, 19), (1011, 3),
    (1015, 5), (1019, 0), (1023, 3), (1027, 13), (1031, 0), (1035, 3),
    (1039, 0), (1043, 7), (1047, 3), (1051, 0), (1055, 5), (1059, 3),
    (1063, 0), (1067, 11), (1071, 3), (1075, 5), (1079, 13), (1083, 3),
    (1087, 0), (1091, 0), (1095, 3), (1099, 7), (1103, 0), (1107, 3),
    (1111, 11), (1115, 5), (1119, 3), (1123, 0), (1127, 7), (1131, 3),
    (1135, 5), (1139, 17), (1143, 3), (1147, 31), (1151, 0), (1155, 3),
    (1159, 19), (1163, 0), (1167, 3), (1171, 0), (1175, 5), (1179, 3),
    (1183, 7), (1187, 0), (1191, 3), (1195, 5), (1199, 11), (1203, 3),
    (1207, 17), (1211, 7), (1215, 3), (1219, 23), (1223, 0), (1227, 3),
    (1231, 0), (1235, 5), (1239, 3), (1243, 11), (1247, 29), (1251, 3),
    (1255, 5), (1259, 0), (1263, 3), (1267, 7), (1271, 31), (1275, 3),
    (1279, 0), (1283, 0), (1287, 3), (1291, 0), (1295, 5), (1299, 3),
    (1303, 0), (1307, 0), (1311, 3), (1315, 5), (1319, 0), (1323, 3),
    (1327, 0), (1331, 11), (1335, 3), (1339, 13), (1343, 17), (1347, 3),
    (1351, 7), (1355, 5), (1359, 3), (1363, 29), (1367, 0), (1371, 3),
    (1375, 5), (1379, 7), (1383, 3), (1387, 19), (1391, 13), (1395, 3),
    (1399, 0), (1403, 23), (1407, 3), (1411, 17), (1415, 5), (1419, 3),
    (1423, 0), (1427, 0), (1431, 3), (1435, 5), (1439, 0), (1443, 3),
    (1447, 0), (1451, 0), (1455, 3), (1459, 0), (1463, 7), (1467, 3),
    (1471, 0), (1475, 5), (1479, 3), (1483, 0), (1487, 0), (1491, 3),
    (1495, 5), (1499, 0), (1503, 3), (1507, 11), (1511, 0), (1515, 3),
    (1519, 7), (1523, 0), (1527, 3), (1531, 0), (1535, 5), (1539, 3),
    (1543, 0), (1547, 7), (1551, 3), (1555, 5), (1559, 0), (1563, 3),
    (1567, 0), (1571, 0), (1575, 3), (1579, 0), (1583, 0), (1587, 3),
    (1591, 37), (1595, 5), (1599, 3), (1603, 7), (1607, 0), (1611, 3),
    (1615, 5), (1619, 0), (1623, 3), (1627, 0), (1631, 7), (1635, 3),
    (1639, 11), (1643, 31), (1647, 3), (1651, 13), (1655, 5), (1659, 3),
    (1663, 0), (1667, 0), (1671, 3), (1675, 5), (1679, 23), (1683, 3),
    (1687, 7), (1691, 19), (1695, 3), (1699, 0), (1703, 13), (1707, 3),
    (1711, 29), (1715, 5), (1719, 3), (1723, 0), (1727, 11), (1731, 3),
    (1735, 5), (1739, 37), (1743, 3), (1747, 0), (1751, 17), (1755, 3),
    (1759, 0), (1763, 41), (1767, 3), (1771, 7), (1775, 5), (1779, 3),
    (1783, 0), (1787, 0), (1791, 3), (1795, 5), (1799, 7), (1803, 3),
    (1807, 13), (1811, 0), (1815, 3), (1819, 17), (1823, 0), (1827, 3),
    (1831, 0), (1835, 5), (1839, 3), (1843, 19), (1847, 0), (1851, 3),
    (1855, 5), (1859, 11), (1863, 3), (1867, 0), (1871, 0), (1875, 3),
    (1879, 0), (1883, 7), (1887, 3), (1891, 31), (1895, 5), (1899, 3),
    (1903, 11), (1907, 0), (1911, 3), (1915, 5), (1919, 19), (1923, 3),
    (1927, 41), (1931, 0), (1935, 3), (1939, 7), (1943, 29), (1947, 3),
    (1951, 0), (1955, 5), (1959, 3), (1963, 13), (1967, 7), (1971, 3),
    (1975, 5), (1979, 0), (1983, 3), (1987, 0), (1991, 11), (1995, 3),
    (1999, 0), (2003, 0), (2007, 3), (2011, 0), (2015, 5), (2019, 3),
    (2023, 7), (2027, 0), (2031, 3), (2035, 5), (2039, 0), (2043, 3),
    (2047, 23), (2051, 7), (2055, 3), (2059, 29), (2063, 0), (2067, 3),
    (2071, 19), (2075, 5), (2079, 3), (2083, 0), (2087, 0), (2091, 3),
    (2095, 5), (2099, 0), (2103, 3), (2107, 7), (2111, 0), (2115, 3),
    (2119, 13), (2123, 11), (2127, 3), (2131, 0), (2135, 5), (2139, 3),
    (2143, 0), (2147, 19), (2151, 3), (2155, 5), (2159, 17), (2163, 3),
    (2167, 11), (2171, 13), (2175, 3), (2179, 0), (2183, 37), (2187, 3),
    (2191, 7), (2195, 5), (2199, 3), (2203, 0), (2207, 0), (2211, 3),
    (2215, 5), (2219, 7), (2223, 3), (2227, 17), (2231, 23), (2235, 3),
    (2239, 0), (2243, 0), (2247, 3), (2251, 0), (2255, 5), (2259, 3),
    (2263, 31), (2267, 0), (2271, 3), (2275, 5), (2279, 43), (2283, 3),
    (2287, 0), (2291, 29), (2295, 3), (2299, 11), (2303, 7), (2307, 3),
    (2311, 0), (2315, 5), (2319, 3), (2323, 23), (2327, 13), (2331, 3),
    (2335, 5), (2339, 0), (2343, 3), (2347, 0), (2351, 0), (2355, 3),
    (2359, 7), (2363, 17), (2367, 3), (2371, 0), (2375, 5), (2379, 3),
    (2383, 0), (2387, 7), (2391, 3), (2395, 5), (2399, 0), (2403, 3),
    (2407, 29), (2411, 0), (2415, 3), (2419, 41), (2423, 0), (2427, 3),
    (2431, 11), (2435, 5), (2439, 3), (2443, 7), (2447, 0), (2451, 3),
    (2455, 5), (2459, 0), (2463, 3), (2467, 0), (2471, 7), (2475, 3),
    (2479, 37), (2483, 13), (2487, 3), (2491, 47), (2495, 5), (2499, 3),
    (2503, 0), (2507, 23), (2511, 3), (2515, 5), (2519, 11), (2523, 3),
    (2527, 7), (2531, 0), (2535, 3), (2539, 0), (2543, 0), (2547, 3),
    (2551, 0), (2555, 5), (2559, 3), (2563, 11), (2567, 17), (2571, 3),
    (2575, 5), (2579, 0), (2583, 3), (2587, 13), (2591, 0), (2595, 3),
    (2599, 23), (2603, 19), (2607, 3), (2611, 7), (2615, 5), (2619, 3),
    (2623, 43), (2627, 37), (2631, 3), (2635, 5), (2639, 7), (2643, 3),
    (2647, 0), (2651, 11), (2655, 3), (2659, 0), (2663, 0), (2667, 3),
    (2671, 0), (2675, 5), (2679, 3), (2683, 0), (2687, 0), (2691, 3),
    (2695, 5), (2699, 0), (2703, 3), (2707, 0), (2711, 0), (2715, 3),
    (2719, 0), (2723, 7), (2727, 3), (2731, 0), (2735, 5), (2739, 3),
    (2743, 13), (2747, 41), (2751, 3), (2755, 5), (2759, 31), (2763, 3),
    (2767, 0), (2771, 17), (2775, 3), (2779, 7), (2783, 11), (2787, 3),
    (2791, 0), (2795, 5), (2799, 3), (2803, 0), (2807, 7), (2811, 3),
    (2815, 5), (2819, 0), (2823, 3), (2827, 11), (2831, 19), (2835, 3),
    (2839, 17), (2843, 0), (2847, 3), (2851, 0), (2855, 5), (2859, 3),
    (2863, 7), (2867, 47), (2871, 3), (2875, 5), (2879, 0), (2883, 3),
    (2887, 0), (2891, 7), (2895, 3), (2899, 13), (2903, 0), (2907, 3),
    (2911, 41), (2915, 5), (2919, 3), (2923, 37), (2927, 0), (2931, 3),
    (2935, 5), (2939, 0), (2943, 3), (2947, 7), (2951, 13), (2955, 3),
    (2959, 11), (2963, 0), (2967, 3), (2971, 0), (2975, 5), (2979, 3),
    (2983, 19), (2987, 29), (2991, 3), (2995, 5), (2999, 0), (3003, 3),
    (3007, 31), (3011, 0), (3015, 3), (3019, 0), (3023, 0), (3027, 3),
    (3031, 7), (3035, 5), (3039, 3), (3043, 17), (3047, 11), (3051, 3),
    (3055, 5), (3059, 7), (3063, 3), (3067, 0), (3071, 37), (3075, 3),
    (3079, 0), (3083, 0), (3087, 3), (3091, 11), (3095, 5), (3099, 3),
    (3103, 29), (3107, 13), (3111, 3), (3115, 5), (3119, 0), (3123, 3),
    (3127, 53), (3131, 31), (3135, 3), (3139, 43), (3143, 7), (3147, 3),
    (3151, 23), (3155, 5), (3159, 3), (3163, 0), (3167, 0), (3171, 3),
    (3175, 5), (3179, 11), (3183, 3), (3187, 0), (3191, 0), (3195, 3),
    (3199, 7), (3203, 0), (3207, 3), (3211, 13), (3215, 5), (3219, 3),
    (3223, 11), (3227, 7), (3231, 3), (3235, 5), (3239, 41), (3243, 3),
    (3247, 17), (3251, 0), (3255, 3), (3259, 0), (3263, 13), (3267, 3),
    (3271, 0), (3275, 5), (3279, 3), (3283, 7), (3287, 19), (3291, 3),
    (3295, 5), (3299, 0), (3303, 3), (3307, 0), (3311, 7), (3315, 3),
    (3319, 0), (3323, 0), (3327, 3), (3331, 0), (3335, 5), (3339, 3),
    (3343, 0), (3347, 0), (3351, 3), (3355, 5), (3359, 0), (3363, 3),
    (3367, 7), (3371, 0), (3375, 3), (3379, 31), (3383, 17), (3387, 3),
    (3391, 0), (3395, 5), (3399, 3), (3403, 41), (3407, 0), (3411, 3),
    (3415, 5), (3419, 13), (3423, 3), (3427, 23), (3431, 47), (3435, 3),
    (3439, 19), (3443, 11), (3447, 3), (3451, 7), (3455, 5), (3459, 3),
    (3463, 0), (3467, 0), (3471, 3), (3475, 5), (3479, 7), (3483, 3),
    (3487, 11), (3491, 0), (3495, 3), (3499, 0), (3503, 31), (3507, 3),
    (3511, 0), (3515, 5), (3519, 3), (3523, 13), (3527, 0), (3531, 3),
    (3535, 5), (3539, 0), (3543, 3), (3547, 0), (3551, 53), (3555, 3),
    (3559, 0), (3563, 7), (3567, 3), (3571, 0), (3575, 5), (3579, 3),
    (3583, 0), (3587, 17), (3591, 3), (3595, 5), (3599, 59), (3603, 3),
    (3607, 0), (3611, 23), (3615, 3), (3619, 7), (3623, 0), (3627, 3),
    (3631, 0), (3635, 5), (3639, 3), (3643, 0), (3647, 7), (3651, 3),
    (3655, 5), (3659, 0), (3663, 3), (3667, 19), (3671, 0), (3675, 3),
    (3679, 13), (3683, 29), (3687, 3), (3691, 0), (3695, 5), (3699, 3),
    (3703, 7), (3707, 11), (3711, 3), (3715, 5), (3719, 0), (3723, 3),
    (3727, 0), (3731, 7), (3735, 3), (3739, 0), (3743, 19), (3747, 3),
    (3751, 11), (3755, 5), (3759, 3), (3763, 53), (3767, 0), (3771, 3),
    (3775, 5), (3779, 0), (3783, 3), (3787, 7), (3791, 17), (3795, 3),
    (3799, 29), (3803, 0), (3807, 3), (3811, 37), (3815, 5), (3819, 3),
    (3823, 0), (3827, 43), (3831, 3), (3835, 5), (3839, 11), (3843, 3),
    (3847, 0), (3851, 0), (3855, 3), (3859, 17), (3863, 0), (3867, 3),
    (3871, 7), (3875, 5), (3879, 3), (3883, 11), (3887, 13), (3891, 3),
    (3895, 5), (3899, 7), (3903, 3), (3907, 0), (3911, 0), (3915, 3),
    (3919, 0), (3923, 0), (3927, 3), (3931, 0), (3935, 5), (3939, 3),
    (3943, 0), (3947, 0), (3951, 3), (3955, 5), (3959, 37), (3963, 3),
    (3967, 0), (3971, 11), (3975, 3), (3979, 23), (3983, 7), (3987, 3),
    (3991, 13), (3995, 5), (3999, 3), (4003, 0), (4007, 0), (4011, 3),
    (4015, 5), (4019, 0), (4023, 3), (4027, 0), (4031, 29), (4035, 3),
    (4039, 7), (4043, 13), (4047, 3), (4051, 0), (4055, 5), (4059, 3),
    (4063, 17), (4067, 7), (4071, 3), (4075, 5), (4079, 0), (4083, 3),
    (4087, 61), (4091, 0), (4095, 3), (4099, 0), (4103, 11), (4107, 3),
    (4111, 0), (4115, 5), (4119, 3), (4123, 7), (4127, 0), (4131, 3),
    (4135, 5), (4139, 0), (4143, 3), (4147, 11), (4151, 7), (4155, 3),
    (4159, 0), (4163, 23), (4167, 3), (4171, 43), (4175, 5), (4179, 3),
    (4183, 47), (4187, 53), (4191, 3), (4195, 5), (4199, 13), (4203, 3),
    (4207, 7), (4211, 0), (4215, 3), (4219, 0), (4223, 41), (4227, 3),
    (4231, 0), (4235, 5), (4239, 3), (4243, 0), (4247, 31), (4251, 3),
    (4255, 5), (4259, 0), (4263, 3), (4267, 17), (4271, 0), (4275, 3),
    (4279, 11), (4283, 0), (4287, 3), (4291, 7), (4295, 5), (4299, 3),
    (4303, 13), (4307, 59), (4311, 3), (4315, 5), (4319, 7), (4323, 3),
    (4327, 0), (4331, 61), (4335, 3), (4339, 0), (4343, 43), (4347, 3),
    (4351, 19), (4355, 5), (4359, 3), (4363, 0), (4367, 11), (4371, 3),
    (4375, 5), (4379, 29), (4383, 3), (4387, 41), (4391, 0), (4395, 3),
    (4399, 53), (4403, 7), (4407, 3), (4411, 11), (4415, 5), (4419, 3),
    (4423, 0), (4427, 19), (4431, 3), (4435, 5), (4439, 23), (4443, 3),
    (4447, 0), (4451, 0), (4455, 3), (4459, 7), (4463, 0), (4467, 3),
    (4471, 17), (4475, 5), (4479, 3), (4483, 0), (4487, 7), (4491, 3),
    (4495, 5), (4499, 11), (4503, 3), (4507, 0), (4511, 13), (4515, 3),
    (4519, 0), (4523, 0), (4527, 3), (4531, 23), (4535, 5), (4539, 3),
    (4543, 7), (4547, 0), (4551, 3), (4555, 5), (4559, 47), (4563, 3),
    (4567, 0), (4571, 7), (4575, 3), (4579, 19), (4583, 0), (4587, 3),
    (4591, 0), (4595, 5), (4599, 3), (4603, 0), (4607, 17), (4611, 3),
    (4615, 5), (4619, 31), (4623, 3), (4627, 7), (4631, 11), (4635, 3),
    (4639, 0), (4643, 0), (4647, 3), (4651, 0), (4655, 5), (4659, 3),
    (4663, 0), (4667, 13), (4671, 3), (4675, 5), (4679, 0), (4683, 3),
    (4687, 43), (4691, 0), (4695, 3), (4699, 37), (4703, 0), (4707, 3),
    (4711, 7), (4715, 5), (4719, 3), (4723, 0), (4727, 29), (4731, 3),
    (4735, 5), (4739, 7), (4743, 3), (4747, 47), (4751, 0), (4755, 3),
    (4759, 0), (4763, 11), (4767, 3), (4771, 13), (4775, 5), (4779, 3),
    (4783, 0), (4787, 0), (4791, 3), (4795, 5), (4799, 0), (4803, 3),
    (4807, 11), (4811, 17), (4815, 3), (4819, 61), (4823, 7), (4827, 3),
    (4831, 0), (4835, 5), (4839, 3), (4843, 29), (4847, 37), (4851, 3),
    (4855, 5), (4859, 43), (4863, 3), (4867, 31), (4871, 0), (4875, 3),
    (4879, 7), (4883, 19), (4887, 3), (4891, 67), (4895, 5), (4899, 3),
    (4903, 0), (4907, 7), (4911, 3), (4915, 5), (4919, 0), (4923, 3),
    (4927, 13), (4931, 0), (4935, 3), (4939, 11), (4943, 0), (4947, 3),
    (4951, 0), (4955, 5), (4959, 3), (4963, 7), (4967, 0), (4971, 3),
    (4975, 5), (4979, 13), (4983, 3), (4987, 0), (4991, 7), (4995, 3),
    (4999, 0), (5003, 0), (5007, 3), (5011, 0), (5015, 5), (5019, 3),
    (5023, 0), (5027, 11), (5031, 3), (5035, 5), (5039, 0), (5043, 3),
    (5047, 7), (5051, 0), (5055, 3), (5059, 0), (5063, 61), (5067, 3),
    (5071, 11), (5075, 5), (5079, 3), (5083, 13), (5087, 0), (5091, 3),
    (5095, 5), (5099, 0), (5103, 3), (5107, 0), (5111, 19), (5115, 3),
    (5119, 0), (5123, 47), (5127, 3), (5131, 7), (5135, 5), (5139, 3),
    (5143, 37), (5147, 0), (5151, 3), (5155, 5), (5159, 7), (5163, 3),
    (5167, 0), (5171, 0), (5175, 3), (5179, 0), (5183, 71), (5187, 3),
    (5191, 29), (5195, 5), (5199, 3), (5203, 11), (5207, 41), (5211, 3),
    (5215, 5), (5219, 17), (5223, 3), (5227, 0), (5231, 0), (5235, 3),
    (5239, 13), (5243, 7), (5247, 3), (5251, 59), (5255, 5), (5259, 3),
    (5263, 19), (5267, 23), (5271, 3), (5275, 5), (5279, 0), (5283, 3),
    (5287, 17), (5291, 11), (5295, 3), (5299, 7), (5303, 0), (5307, 3),
    (5311, 47), (5315, 5), (5319, 3), (5323, 0), (5327, 7), (5331, 3),
    (5335, 5), (5339, 19), (5343, 3), (5347, 0), (5351, 0), (5355, 3),
    (5359, 23), (5363, 31), (5367, 3), (5371, 41), (5375, 5), (5379, 3),
    (5383, 7), (5387, 0), (5391, 3), (5395, 5), (5399, 0), (5403, 3),
    (5407, 0), (5411, 7), (5415, 3), (5419, 0), (5423, 11), (5427, 3),
    (5431, 0), (5435, 5), (5439, 3), (5443, 0), (5447, 13), (5451, 3),
    (5455, 5), (5459, 53), (5463, 3), (5467, 7), (5471, 0), (5475, 3),
    (5479, 0), (5483, 0), (5487, 3), (5491, 17), (5495, 5), (5499, 3),
    (5503, 0), (5507, 0), (5511, 3), (5515, 5), (5519, 0), (5523, 3),
    (5527, 0), (5531, 0), (5535, 3), (5539, 29), (5543, 23), (5547, 3),
    (5551, 7), (5555, 5), (5559, 3), (5563, 0), (5567, 19), (5571, 3),
    (5575, 5), (5579, 7), (5583, 3), (5587, 37), (5591, 0), (5595, 3),
    (5599, 11), (5603, 13), (5607, 3), (5611, 31), (5615, 5), (5619, 3),
    (5623, 0), (5627, 17), (5631, 3), (5635, 5), (5639, 0), (5643, 3),
    (5647, 0), (5651, 0), (5655, 3), (5659, 0), (5663, 7), (5667, 3),
    (5671, 53), (5675, 5), (5679, 3), (5683, 0), (5687, 11), (5691, 3),
    (5695, 5), (5699, 41), (5703, 3), (5707, 13), (5711, 0), (5715, 3),
    (5719, 7), (5723, 59), (5727, 3), (5731, 11), (5735, 5), (5739, 3),
    (5743, 0), (5747, 7), (5751, 3), (5755, 5), (5759, 13), (5763, 3),
    (5767, 73), (5771, 29), (5775, 3), (5779, 0), (5783, 0), (5787, 3),
    (5791, 0), (5795, 5), (5799, 3), (5803, 7), (5807, 0), (5811, 3),
    (5815, 5), (5819, 11), (5823, 3), (5827, 0), (5831, 7), (5835, 3),
    (5839, 0), (5843, 0), (5847, 3), (5851, 0), (5855, 5), (5859, 3),
    (5863, 11), (5867, 0), (5871, 3), (5875, 5), (5879, 0), (5883, 3),
    (5887, 7), (5891, 43), (5895, 3), (5899, 17), (5903, 0), (5907, 3),
    (5911, 23), (5915, 5), (5919, 3), (5923, 0), (5927, 0), (5931, 3),
    (5935, 5), (5939, 0), (5943, 3), (5947, 19), (5951, 11), (5955, 3),
    (5959, 59), (5963, 67), (5967, 3), (5971, 7), (5975, 5), (5979, 3),
    (5983, 31), (5987, 0), (5991, 3), (5995, 5), (5999, 7), (6003, 3),
    (6007, 0), (6011, 0), (6015, 3), (6019, 13), (6023, 19), (6027, 3),
    (6031, 37), (6035, 5), (6039, 3), (6043, 0), (6047, 0), (6051, 3),
    (6055, 5), (6059, 73), (6063, 3), (6067, 0), (6071, 13), (6075, 3),
    (6079, 0), (6083, 7), (6087, 3), (6091, 0), (6095, 5), (6099, 3),
    (6103, 17), (6107, 31), (6111, 3), (6115, 5), (6119, 29), (6123, 3),
    (6127, 11), (6131, 0), (6135, 3), (6139, 7), (6143, 0), (6147, 3),
    (6151, 0), (6155, 5), (6159, 3), (6163, 0), (6167, 7), (6171, 3),
    (6175, 5), (6179, 37), (6183, 3), (6187, 23), (6191, 41), (6195, 3),
    (6199, 0), (6203, 0), (6207, 3), (6211, 0), (6215, 5), (6219, 3),
    (6223, 7), (6227, 13), (6231, 3), (6235, 5), (6239, 17), (6243, 3),
    (6247, 0), (6251, 7), (6255, 3), (6259, 11), (6263, 0), (6267, 3),
    (6271, 0), (6275, 5), (6279, 3), (6283, 61), (6287, 0), (6291, 3),
    (6295, 5), (6299, 0), (6303, 3), (6307, 7), (6311, 0), (6315, 3),
    (6319, 71), (6323, 0), (6327, 3), (6331, 13), (6335, 5), (6339, 3),
    (6343, 0), (6347, 11), (6351, 3), (6355, 5), (6359, 0), (6363, 3),
    (6367, 0), (6371, 23), (6375, 3), (6379, 0), (6383, 13), (6387, 3),
    (6391, 7), (6395, 5), (6399, 3), (6403, 19), (6407, 43), (6411, 3),
    (6415, 5), (6419, 7), (6423, 3), (6427, 0), (6431, 59), (6435, 3),
    (6439, 47), (6443, 17), (6447, 3), (6451, 0), (6455, 5), (6459, 3),
    (6463, 23), (6467, 29), (6471, 3), (6475, 5), (6479, 11), (6483, 3),
    (6487, 13), (6491, 0), (6495, 3), (6499, 67), (6503, 7), (6507, 3),
    (6511, 17), (6515, 5), (6519, 3), (6523, 11), (6527, 61), (6531, 3),
    (6535, 5), (6539, 13), (6543, 3), (6547, 0), (6551, 0), (6555, 3),
    (6559, 7), (6563, 0), (6567, 3), (6571, 0), (6575, 5), (6579, 3),
    (6583, 29), (6587, 7), (6591, 3), (6595, 5), (6599, 0), (6603, 3),
    (6607, 0), (6611, 11), (6615, 3), (6619, 0), (6623, 37), (6627, 3),
    (6631, 19), (6635, 5), (6639, 3), (6643, 7), (6647, 17), (6651, 3),
    (6655, 5), (6659, 0), (6663, 3), (6667, 59), (6671, 7), (6675, 3),
    (6679, 0), (6683, 41), (6687, 3), (6691, 0), (6695, 5), (6699, 3),
    (6703, 0), (6707, 19), (6711, 3), (6715, 5), (6719, 0), (6723, 3),
    (6727, 7), (6731, 53), (6735, 3), (6739, 23), (6743, 11), (6747, 3),
    (6751, 43), (6755, 5), (6759, 3), (6763, 0), (6767, 67), (6771, 3),
    (6775, 5), (6779, 0), (6783, 3), (6787, 11), (6791, 0), (6795, 3),
    (6799, 13), (6803, 0), (6807, 3), (6811, 7), (6815, 5), (6819, 3),
    (6823, 0), (6827, 0), (6831, 3), (6835, 5), (6839, 7), (6843, 3),
    (6847, 41), (6851, 13), (6855, 3), (6859, 19), (6863, 0), (6867, 3),
    (6871, 0), (6875, 5), (6879, 3), (6883, 0), (6887, 71), (6891, 3),
    (6895, 5), (6899, 0), (6903, 3), (6907, 0), (6911, 0), (6915, 3),
    (6919, 11), (6923, 7), (6927, 3), (6931, 29), (6935, 5), (6939, 3),
    (6943, 53), (6947, 0), (6951, 3), (6955, 5), (6959, 0), (6963, 3),
    (6967, 0), (6971, 0), (6975, 3), (6979, 7), (6983, 0), (6987, 3),
    (6991, 0), (6995, 5), (6999, 3), (7003, 47), (7007, 7), (7011, 3),
    (7015, 5), (7019, 0), (7023, 3), (7027, 0), (7031, 79), (7035, 3),
    (7039, 0), (7043, 0), (7047, 3), (7051, 11), (7055, 5), (7059, 3),
    (7063, 7), (7067, 37), (7071, 3), (7075, 5), (7079, 0), (7083, 3),
    (7087, 19), (7091, 7), (7095, 3), (7099, 31), (7103, 0), (7107, 3),
    (7111, 13), (7115, 5), (7119, 3), (7123, 17), (7127, 0), (7131, 3),
    (7135, 5), (7139, 11), (7143, 3), (7147, 7), (7151, 0), (7155, 3),
    (7159, 0), (7163, 13), (7167, 3), (7171, 71), (7175, 5), (7179, 3),
    (7183, 11), (7187, 0), (7191, 3), (7195, 5), (7199, 23), (7203, 3),
    (7207, 0), (7211, 0), (7215, 3), (7219, 0), (7223, 31), (7227, 3),
    (7231, 7), (7235, 5), (7239, 3), (7243, 0), (7247, 0), (7251, 3),
    (7255, 5), (7259, 7), (7263, 3), (7267, 13), (7271, 11), (7275, 3),
    (7279, 29), (7283, 0), (7287, 3), (7291, 23), (7295, 5), (7299, 3),
    (7303, 67), (7307, 0), (7311, 3), (7315, 5), (7319, 13), (7323, 3),
    (7327, 17), (7331, 0), (7335, 3), (7339, 41), (7343, 7), (7347, 3),
    (7351, 0), (7355, 5), (7359, 3), (7363, 37), (7367, 53), (7371, 3),
    (7375, 5), (7379, 47), (7383, 3), (7387, 83), (7391, 19), (7395, 3),
    (7399, 7), (7403, 11), (7407, 3), (7411, 0), (7415, 5), (7419, 3),
    (7423, 13), (7427, 7), (7431, 3), (7435, 5), (7439, 43), (7443, 3),
    (7447, 11), (7451, 0), (7455, 3), (7459, 0), (7463, 17), (7467, 3),
    (7471, 31), (7475, 5), (7479, 3), (7483, 7), (7487, 0), (7491, 3),
    (7495, 5), (7499, 0), (7503, 3), (7507, 0), (7511, 7), (7515, 3),
    (7519, 73), (7523, 0), (7527, 3), (7531, 17), (7535, 5), (7539, 3),
    (7543, 19), (7547, 0), (7551, 3), (7555, 5), (7559, 0), (7563, 3),
    (7567, 7), (7571, 67), (7575, 3), (7579, 11), (7583, 0), (7587, 3),
    (7591, 0), (7595, 5), (7599, 3), (7603, 0), (7607, 0), (7611, 3),
    (7615, 5), (7619, 19), (7623, 3), (7627, 29), (7631, 13), (7635, 3),
    (7639, 0), (7643, 0), (7647, 3), (7651, 7), (7655, 5), (7659, 3),
    (7663, 79), (7667, 11), (7671, 3), (7675, 5), (7679, 7), (7683, 3),
    (7687, 0), (7691, 0), (7695, 3), (7699, 0), (7703, 0), (7707, 3),
    (7711, 11), (7715, 5), (7719, 3), (7723, 0), (7727, 0), (7731, 3),
    (7735, 5), (7739, 71), (7743, 3), (7747, 61), (7751, 23), (7755, 3),
    (7759, 0), (7763, 7), (7767, 3), (7771, 19), (7775, 5), (7779, 3),
    (7783, 43), (7787, 13), (7791, 3), (7795, 5), (7799, 11), (7803, 3),
    (7807, 37), (7811, 73), (7815, 3), (7819, 7), (7823, 0), (7827, 3),
    (7831, 41), (7835, 5), (7839, 3), (7843, 11), (7847, 7), (7851, 3),
    (7855, 5), (7859, 29), (7863, 3), (7867, 0), (7871, 17), (7875, 3),
    (7879, 0), (7883, 0), (7887, 3), (7891, 13), (7895, 5), (7899, 3),
    (7903, 7), (7907, 0), (7911, 3), (7915, 5), (7919, 0), (7923, 3),
    (7927, 0), (7931, 7), (7935, 3), (7939, 17), (7943, 13), (7947, 3),
    (7951, 0), (7955, 5), (7959, 3), (7963, 0), (7967, 31), (7971, 3),
    (7975, 5), (7979, 79), (7983, 3), (7987, 7), (7991, 61), (7995, 3),
    (7999, 19), (8003, 53), (8007, 3), (8011, 0), (8015, 5), (8019, 3),
    (8023, 71), (8027, 23), (8031, 3), (8035, 5), (8039, 0), (8043, 3),
    (8047, 13), (8051, 83), (8055, 3), (8059, 0), (8063, 11), (8067, 3),
    (8071, 7), (8075, 5), (8079, 3), (8083, 59), (8087, 0), (8091, 3),
    (8095, 5), (8099, 7), (8103, 3), (8107, 11), (8111, 0), (8115, 3),
    (8119, 23), (8123, 0), (8127, 3), (8131, 47), (8135, 5), (8139, 3),
    (8143, 17), (8147, 0), (8151, 3), (8155, 5), (8159, 41), (8163, 3),
    (8167, 0), (8171, 0), (8175, 3), (8179, 0), (8183, 7), (8187, 3),
    (8191, 0), (8195, 5), (8199, 3), (8203, 13), (8207, 29), (8211, 3),
    (8215, 5), (8219, 0), (8223, 3), (8227, 19), (8231, 0), (8235, 3),
    (8239, 7), (8243, 0), (8247, 3), (8251, 37), (8255, 5), (8259, 3),
    (8263, 0), (8267, 7), (8271, 3), (8275, 5), (8279, 17), (8283, 3),
    (8287, 0), (8291, 0), (8295, 3), (8299, 43), (8303, 19), (8307, 3),
    (8311, 0), (8315, 5), (8319, 3), (8323, 7), (8327, 11), (8331, 3),
    (8335, 5), (8339, 31), (8343, 3), (8347, 17), (8351, 7), (8355, 3),
    (8359, 13), (8363, 0), (8367, 3), (8371, 11), (8375, 5), (8379, 3),
    (8383, 83), (8387, 0), (8391, 3), (8395, 5), (8399, 37), (8403, 3),
    (8407, 7), (8411, 13), (8415, 3), (8419, 0), (8423, 0), (8427, 3),
    (8431, 0), (8435, 5), (8439, 3), (8443, 0), (8447, 0), (8451, 3),
    (8455, 5), (8459, 11), (8463, 3), (8467, 0), (8471, 43), (8475, 3),
    (8479, 61), (8483, 17), (8487, 3), (8491, 7), (8495, 5), (8499, 3),
    (8503, 11), (8507, 47), (8511, 3), (8515, 5), (8519, 7), (8523, 3),
    (8527, 0), (8531, 19), (8535, 3), (8539, 0), (8543, 0), (8547, 3),
    (8551, 17), (8555, 5), (8559, 3), (8563, 0), (8567, 13), (8571, 3),
    (8575, 5), (8579, 23), (8583, 3), (8587, 31), (8591, 11), (8595, 3),
    (8599, 0), (8603, 7), (8607, 3), (8611, 79), (8615, 5), (8619, 3),
    (8623, 0), (8627, 0), (8631, 3), (8635, 5), (8639, 53), (8643, 3),
    (8647, 0), (8651, 41), (8655, 3), (8659, 7), (8663, 0), (8667, 3),
    (8671, 13), (8675, 5), (8679, 3), (8683, 19), (8687, 7), (8691, 3),
    (8695, 5), (8699, 0), (8703, 3), (8707, 0), (8711, 31), (8715, 3),
    (8719, 0), (8723, 11), (8727, 3), (8731, 0), (8735, 5), (8739, 3),
    (8743, 7), (8747, 0), (8751, 3), (8755, 5), (8759, 19), (8763, 3),
    (8767, 11), (8771, 7), (8775, 3), (8779, 0), (8783, 0), (8787, 3),
    (8791, 59), (8795, 5), (8799, 3), (8803, 0), (8807, 0), (8811, 3),
    (8815, 5), (8819, 0), (8823, 3), (8827, 7), (8831, 0), (8835, 3),
    (8839, 0), (8843, 37), (8847, 3), (8851, 53), (8855, 5), (8859, 3),
    (8863, 0), (8867, 0), (8871, 3), (8875, 5), (8879, 13), (8883, 3),
    (8887, 0), (8891, 17), (8895, 3), (8899, 11), (8903, 29), (8907, 3),
    (8911, 7), (8915, 5), (8919, 3), (8923, 0), (8927, 79), (8931, 3),
    (8935, 5), (8939, 7), (8943, 3), (8947, 23), (8951, 0), (8955, 3),
    (8959, 17), (8963, 0), (8967, 3), (8971, 0), (8975, 5), (8979, 3),
    (8983, 13), (8987, 11), (8991, 3), (8995, 5), (8999, 0), (9003, 3),
    (9007, 0), (9011, 0), (9015, 3), (9019, 29), (9023, 7), (9027, 3),
    (9031, 11), (9035, 5), (9039, 3), (9043, 0), (9047, 83), (9051, 3),
    (9055, 5), (9059, 0), (9063, 3), (9067, 0), (9071, 47), (9075, 3),
    (9079, 7), (9083, 31), (9087, 3), (9091, 0), (9095, 5), (9099, 3),
    (9103, 0), (9107, 7), (9111, 3), (9115, 5), (9119, 11), (9123, 3),
    (9127, 0), (9131, 23), (9135, 3), (9139, 13), (9143, 41), (9147, 3),
    (9151, 0), (9155, 5), (9159, 3), (9163, 7), (9167, 89), (9171, 3),
    (9175, 5), (9179, 67), (9183, 3), (9187, 0), (9191, 7), (9195, 3),
    (9199, 0), (9203, 0), (9207, 3), (9211, 61), (9215, 5), (9219, 3),
    (9223, 23), (9227, 0), (9231, 3), (9235, 5), (9239, 0)]

private def validSieveEntry (r : Nat × Nat) : Bool :=
  decide (r.2 = 0) || decide (1 < r.2 ∧ r.2 < r.1 ∧ r.1 % r.2 = 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem coverage_checked : coverageSieve.all validSieveEntry = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem coverage_indices : coverageSieve.map Prod.fst =
    (List.range 2309).map (fun k => 4 * k + 7) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem coverage_primes :
    (coverageSieve.filter (fun r => decide (r.2 = 0))).map Prod.fst =
      rows.map Prod.fst := by decide

private theorem prime_marker_zero (r : Nat × Nat) (hr : r ∈ coverageSieve)
    (hp : r.1.Prime) : r.2 = 0 := by
  have hv := List.all_eq_true.mp coverage_checked r hr
  rcases Bool.or_eq_true_iff.mp hv with hz | hc
  · exact of_decide_eq_true hz
  · have hc' : 1 < r.2 ∧ r.2 < r.1 ∧ r.1 % r.2 = 0 := of_decide_eq_true hc
    have hd : r.2 ∣ r.1 := Nat.dvd_of_mod_eq_zero hc'.2.2
    have he := (Nat.dvd_prime hp).mp hd
    omega

/- Every prime in the specified progression and interval occurs in the
   original table. Proper-divisor witnesses exclude all omitted numbers. -/
theorem rows_complete {p : Nat} (hp : p.Prime) (hlo : 7 ≤ p)
    (hhi : p ≤ 9239) (hmod : p % 4 = 3) :
    ∃ m, (p, m) ∈ rows := by
  let k := p / 4 - 1
  have hk : k < 2309 := by dsimp [k]; omega
  have heq : 4 * k + 7 = p := by dsimp [k]; omega
  have hmem : p ∈ coverageSieve.map Prod.fst := by
    rw [coverage_indices]
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, heq⟩
  have hprime : p ∈ rows.map Prod.fst := by
    rw [← coverage_primes]
    rcases List.mem_map.mp hmem with ⟨r, hr, rfl⟩
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr
      ⟨hr, by simp [prime_marker_zero r hr hp]⟩, rfl⟩
  rcases List.mem_map.mp hprime with ⟨⟨q, m⟩, hqm, he⟩
  change q = p at he
  subst q
  exact ⟨m, hqm⟩

/- Exact coverage and genuine multiplicative orders, with no assumed
   primality, guessed order, or discarded repeated order values. -/
theorem prime_order_table (p : Nat) :
    (p.Prime ∧ 7 ≤ p ∧ p ≤ 9239 ∧ p % 4 = 3) ↔
      ∃ m, (p, m) ∈ rows ∧ orderOf (9 : ZMod p) = m := by
  constructor
  · rintro ⟨hp, hlo, hhi, hmod⟩
    obtain ⟨m, hm⟩ := rows_complete hp hlo hhi hmod
    exact ⟨m, hm, (rows_sound (p, m) hm).2.2.2.2⟩
  · rintro ⟨m, hm, _⟩
    have hs := rows_sound (p, m) hm
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

end SunPrimeOrderData062e
