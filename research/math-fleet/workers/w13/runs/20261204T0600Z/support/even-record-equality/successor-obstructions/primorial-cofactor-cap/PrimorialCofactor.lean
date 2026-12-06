import Mathlib

/-! Uncompiled research draft. This is a reusable binary modular
certificate evaluator; no root claim and no native_decide. -/
namespace W13PrimorialCofactor

def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * exponent bs + (if b then 1 else 0)

def residue (q M : ℕ) : List Bool → ℕ
  | [] => 1 % M
  | b :: bs => ((residue q M bs)^2 * (if b then q else 1)) % M

theorem residue_sound (q M : ℕ) (bs : List Bool) :
    Nat.ModEq M (q ^ exponent bs) (residue q M bs) := by
  induction bs with
  | nil => simp [exponent, residue, Nat.ModEq]
  | cons b bs ih =>
      have h := ih.mul ih
      cases b
      · simpa [exponent, residue, two_mul, pow_add, pow_two, Nat.ModEq] using h
      · have h' := h.mul (Nat.ModEq.refl q)
        simpa [exponent, residue, two_mul, pow_add, pow_two, Nat.ModEq] using h'

def bits : List Bool := [false, false, false, true, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, true, false, false, true, true, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, false, true, false, false, false, true]

theorem exponent_checked : exponent bits = 156993135980040360 := by decide

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem minus_chunk_0 :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_1 :
    ([61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 113, 127, 131, 137, 139, 149] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_2 :
    ([157, 173, 181, 191, 199, 211, 223, 229, 233, 239, 241, 277, 281, 307, 311, 313] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_3 :
    ([331, 349, 373, 379, 397, 409, 419, 421, 431, 443, 457, 461, 463, 521, 523, 541] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_4 :
    ([547, 571, 577, 593, 599, 613, 617, 631, 647, 661, 683, 691, 739, 757, 761, 821] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_5 :
    ([829, 859, 911, 919, 937, 947, 953, 967, 991, 1013, 1021, 1033, 1093, 1103, 1117, 1123] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_6 :
    ([1171, 1231, 1259, 1277, 1289, 1291, 1303, 1321, 1327, 1381, 1427, 1429, 1471, 1481, 1483, 1489] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_7 :
    ([1531, 1549, 1559, 1567, 1597, 1613, 1621, 1657, 1721, 1723, 1741, 1861, 1871, 1873, 1933, 1973] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_8 :
    ([1979, 2003, 2089, 2143, 2179, 2221, 2237, 2281, 2287, 2297, 2311, 2333, 2341, 2347, 2357, 2377] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_9 :
    ([2381, 2393, 2437, 2521, 2531, 2543, 2591, 2647, 2687, 2707, 2729, 2731, 2753, 2789, 2791, 2857] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_10 :
    ([2861, 2887, 2927, 2953, 3011, 3037, 3061, 3109, 3121, 3163, 3191, 3221, 3257, 3307, 3313, 3331] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_11 :
    ([3433, 3527, 3571, 3613, 3673, 3691, 3697, 3877, 3907, 3911, 4003, 4093, 4159, 4177, 4217, 4219] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_12 :
    ([4409, 4421, 4441, 4447, 4523, 4591, 4621, 4651, 4663, 4789, 4817, 4831, 4903, 4931, 4951, 4969] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_13 :
    ([5107, 5167, 5209, 5237, 5279, 5333, 5413, 5419, 5569, 5581, 5591, 5659, 5741, 5743, 5801, 5827] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_14 :
    ([5849, 5981, 6007, 6073, 6091, 6121, 6151, 6211, 6217, 6257, 6271, 6397, 6449, 6469, 6553, 6661] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_15 :
    ([6689, 6709, 6733, 6841, 6883, 6917, 6971, 7039, 7069, 7177, 7193, 7253, 7309, 7411, 7481, 7541] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_16 :
    ([7549, 7561, 7591, 7741, 7753, 7867, 7873, 7993, 8009, 8161, 8171, 8191, 8317, 8527, 8581, 8681] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_17 :
    ([8741, 8779, 8807, 8867, 8893, 8933, 8971, 9049, 9103, 9109, 9181, 9241, 9281, 9283, 9349, 9431] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_18 :
    ([9461, 9547, 9661, 9769, 9829, 9901, 10099, 10169, 10333, 10627, 10711, 10789, 10837, 10847, 10949, 11071] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_19 :
    ([11161, 11287, 11311, 11317, 11353, 11471, 11593, 11731, 11833, 11971, 12007, 12041, 12211, 12241, 12277, 12377] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_20 :
    ([12401, 12421, 12541, 12547, 12601, 12959, 13159, 13331, 13339, 13399, 13417, 13469, 13553, 13567, 13921, 13933] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_21 :
    ([14281, 14323, 14327, 14431, 14561, 14621, 14653, 14821, 15121, 15137, 15319, 15467, 15541, 15581, 15641, 15661] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_22 :
    ([15733, 15913, 15991, 16073, 16183, 16369, 16381, 16493, 16561, 16699, 16729, 16831, 16927, 17011, 17021, 17029] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_23 :
    ([17137, 17291, 17317, 17551, 17609, 17713, 17749, 17981, 18041, 18061, 18089, 18097, 18217, 18353, 18481, 18539] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_24 :
    ([18973, 19141, 19381, 19531, 19609, 19681, 19867, 19891, 19993, 20011, 20021, 20333, 20359, 20639, 20641, 20707] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_25 :
    ([20747, 20749, 21157, 21319, 21391, 21529, 21577, 21673, 21737, 21757, 21841, 21851, 22441, 22447, 22541, 22573] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_26 :
    ([22621, 22679, 22817, 22877, 23143, 23167, 23189, 23311, 23371, 23561, 23563, 23599, 24181, 24421, 24473, 24481] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_27 :
    ([24517, 24683, 25117, 25309, 25411, 25457, 25741, 25841, 26041, 26317, 26449, 26489, 26681, 26833, 27061, 27091] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_28 :
    ([27361, 27457, 27529, 27551, 27779, 27847, 27901, 28211, 28537, 28711, 28843, 29017, 29173, 29327, 29527, 29581] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_29 :
    ([29641, 29671, 29717, 29947, 30119, 30161, 30187, 30341, 30637, 30703, 30781, 30941, 31081, 31123, 31981, 32063] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_30 :
    ([32117, 32191, 32423, 32491, 32719, 33301, 33391, 33457, 33931, 34057, 34511, 34651, 34721, 35531, 35569, 35671] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem minus_chunk_31 :
    ([35729, 36037, 36433, 36541, 36709, 38039, 38281, 38377, 38629, 39217, 39443, 39607, 39733, 39929, 40129, 40427] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == 1) = true := by decide

theorem plus_chunk_0 :
    ([193, 337, 433, 881, 1009, 1217, 1361, 1777, 2129, 3041, 3169, 4049, 4129, 4561, 5521, 6961] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_1 :
    ([8737, 9521, 10321, 12433, 13681, 13729, 14449, 15313, 17681, 20593, 21649, 22961, 26641, 27281, 28081, 29921] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_2 :
    ([30097, 31249, 32561, 34337, 34961, 35089, 40849, 42641, 43793, 45137, 46817, 48049, 49057, 49201, 52081, 53281] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_3 :
    ([55057, 57041, 57073, 57457, 62929, 65521, 68113, 68449, 68881, 71633, 72817, 74257, 76369, 76561, 76753, 76913] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_4 :
    ([77521, 78737, 85009, 91841, 96097, 99761, 101681, 102481, 109121, 114577, 114913, 116689, 117041, 120641, 127921, 132241] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_5 :
    ([134369, 137633, 140897, 141041, 146161, 149873, 156241, 160081, 177841, 179089, 193441, 193649, 193937, 202753, 207329, 216481] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_6 :
    ([218401, 223697, 229681, 232129, 234193, 236209, 236641, 244721, 253969, 264881, 266801, 266993, 269281, 275521, 286673, 287281] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

theorem plus_chunk_7 :
    ([290161, 299281, 310081, 310801, 314641, 317857, 320417, 321553, 325729, 328849, 332113, 332881, 342241, 346321, 356977, 388961] : List ℕ).all
      (fun l => residue 313986271960080721 l bits == l - 1) = true := by decide

/-- The exact cap is strict, including the endpoint p = 2^514. -/
theorem concrete_cap (p : ℕ) (hp : p ≤ 2^514) :
    2*313986271960080721+2+2*p < 9*2^512 := by
  have h : 2*313986271960080721+2+2*(2:ℕ)^514 < 9*2^512 := by norm_num
  omega

#print axioms residue_sound
#print axioms exponent_checked
#print axioms concrete_cap

end W13PrimorialCofactor
