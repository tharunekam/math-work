import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
# Thirteen excesses for a primitive abundant integer with ten odd prime factors

If a prefix contains one of the listed divisor witnesses, removing its excess from the
proper divisors gives a pseudoperfect representation. Otherwise the remaining ordered
prime powers must satisfy the multiplicative divisor-sum equation. The finite verifier
uses the primitive-deficiency bound, increasing prime lower bounds and exact cofactor
congruences. The final declarations check the finite table and every numeric case in
the kernel. The sorted factorization setup follows the accepted parent reduction.
-/

section
namespace W9061584.Search

/-- Fixed branch primes. The evaluator rejects a proof attempt that exhausts this table. -/
def primes : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
  1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
  1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
  2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
  2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
  2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
  2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
  2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
  3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373,
  3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
  3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931,
  3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177,
  4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
  4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
  4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931,
  4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147,
  5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
  5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507,
  5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647,
  5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743,
  5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857,
  5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
  6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247,
  6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
  6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607,
  6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
  6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
  6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001
]

def goals : List ℕ := [2,6,14,18,22,26,34,38,42,46,54,58,62]

def cores : ℕ → List ℕ
  | 14 => [11, 13]
  | 18 => [17]
  | 22 => [7, 13, 19]
  | 26 => [13, 17, 23]
  | 34 => [7, 11, 31]
  | 38 => [7, 11, 29, 37]
  | 42 => [11, 13, 29, 41]
  | 46 => [7, 11, 19, 37, 43]
  | 54 => [11, 17, 23, 41, 53]
  | 58 => [7, 19, 31]
  | 62 => [13, 23, 31, 49, 53, 59, 61]
  | _ => []

end W9061584.Search
end

section
namespace W9061584.Search

def limit : ℕ := 10^21
def primeAt (i : ℕ) : ℕ := primes[i]?.getD 0

/-- Numerator and denominator of the upper abundancy bound for the next r primes. -/
def floorPair (i : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | r+1 =>
    let z := floorPair i r
    let p := primeAt (i+r)
    (z.1*p, z.2*(p-1))

def viable (a s i m : ℕ) : Bool :=
  let h := floorPair i m
  decide (a*h.1 < limit ∧ 2*a*h.2 < s*h.1)

def covered (a δ : ℕ) : Bool :=
  (cores δ).any fun k => a % k == 0

/-- Strip all powers of p and accumulate sigma(p^e). none refuses insufficient fuel. -/
def peel (p : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | f+1, r, s => if r%p=0 then peel p f (r/p) (s*p+1) else some (r,s)

/-- zero denotes a certified exhaustion of possible small factors, none a table overflow. -/
def smallFactor (r m : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, i =>
    let p := primeAt i
    if p < 2 then none else
    if r < p^(max 3 m) then some 0 else
    if r%p=0 then some p else smallFactor r m f (i+1)

def squarefreePairPossible (r z lo : ℕ) : Bool :=
  let b := z-r-1
  if b*b < 4*r then false else
  let D := b*b-4*r
  let q := Nat.sqrt D
  decide (q*q=D ∧ (b-q)%2=0 ∧ lo  ≤  (b-q)/2)

/-- The last cofactor is rejected solely by necessary conditions. -/
def tailReject : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m+1, r, z, lo =>
    if r < lo^(m+1) ∨ z  ≤  r ∨ r%2=0 then true else
    if m=0 then
      let d := z-r
      let p := (z-1)/d
      if (z-1)%d ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false
    else if m=1 && squarefreePairPossible r z lo then false else
      match smallFactor r (m+1) (primes.size+1) 0 with
      | none => false
      | some 0 => true
      | some p =>
        if p<lo then true else
        match peel p 74 r 1 with
        | none => false
        | some (rest,gs) =>
          if z%gs ≠ 0 then true else tailReject m rest (z/gs) (p+1)

def residueScan (a s δ m lo top step : ℕ) : ℕ → ℕ → Bool
  | 0, r => decide (top < r)
  | fuel+1, r =>
    if top<r then true else
    tailReject m r ((2*a*r+δ)/s) lo &&
      residueScan a s δ m lo top step fuel (r+step)

def crtCheck (a s g m lo top modl : ℕ) (ds : List ℕ) : Bool :=
  let inv := Nat.gcdA (2*a/g) modl
  ds.all fun δ =>
    let r : ℕ := ((-((δ/g : ℕ) : ℤ)*inv) % (modl : ℤ)).toNat
    residueScan a s δ m lo top modl 18 (if r=0 then modl else r)

/-- The continuation accepts larger prefixes with one fewer prime left. -/
def powerScan (cont : ℕ → ℕ → Bool) (p next a s idx left : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, pp, gs =>
    let aa := a*pp
    let ss := s*gs
    if limit ≤ aa ∨ 2*aa ≤ ss ∨ limit ≤ aa*next^left then true else
    (!viable aa ss idx left || cont aa ss) &&
      powerScan cont p next a s idx left f (pp*p) (gs*p+1)

def primeScan (cont : ℕ → ℕ → ℕ → Bool) (a s left : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, i =>
    if primes.size < i+left+1 then false else
    if !viable a s i (left+1) then true else
    let p := primeAt i
    let q := primeAt (i+1)
    powerScan (fun aa ss => cont aa ss (i+1)) p q a s (i+1) left 74 p (p+1) &&
      primeScan cont a s left f (i+1)

/-- A returns the product of earlier prime powers, S their multiplicative divisor sum.
The remaining primes are strictly increasing, with the first at least primeAt i. -/
def verify : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    if limit ≤ a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl ≤ 16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => verify m aa ss j ds) a s m primes.size i

def checkExponent (e : ℕ) : Bool :=
  let a := 3^e
  verify 9 a ((3*a-1)/2) 3 goals

end W9061584.Search
end

section
namespace W9061584.Tail

/-- The geometric sum appearing in the divisor sum of a prime power. -/
def geometric (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | e + 1 => p * geometric p e + 1

theorem geometric_succ (p : ℤ) (e : ℕ) :
    geometric p (e+1) = p^(e+1) + geometric p e := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change p * geometric p (e+1) + 1 = p^((e+1)+1) + (p * geometric p e + 1)
    rw [ih, pow_succ p (e+1)]
    ring

theorem geometric_mul_pred (p : ℤ) (e : ℕ) :
    (p-1) * geometric p e = p^(e+1)-1 := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    change (p-1) * (p * geometric p e + 1) = p^((e+1)+1)-1
    rw [pow_succ p (e+1)]
    linear_combination p * ih

private theorem geometric_one_le {p : ℤ} (hp : 0 ≤ p) (e : ℕ) :
    1 ≤ geometric p e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 1 ≤ p * geometric p e + 1
    nlinarith only [mul_nonneg hp (show 0 ≤ geometric p e by omega)]

/-- Here S is the divisor sum of a prefix and D is its deficiency 2a − S. -/
theorem one_prime (S D p E : ℤ)
    (h : S*(p+1) = (D+S)*p+E) : D*p = S-E := by
  linear_combination -h

/-- If the final exponent is at least two, its prime lies in a unit-width interval. -/
theorem one_prime_power {S D p E : ℤ} (e : ℕ) (hp : 1 < p)
    (hE : 0 ≤ E) (hS : E < S)
    (h : S*geometric p (e+2) = (D+S)*p^(e+2)+E) :
    S < D*p ∧ D*(p-1) < S := by
  have powpos : 0 < p^(e+1) := pow_pos (by omega) _
  have powpos2 : 0 < p^(e+2) := pow_pos (by omega) _
  have low : D*p * p^(e+1) = S*p^(e+1) + S*geometric p e - E := by
    rw [geometric_succ p (e+1), geometric_succ p e, pow_succ p (e+1)] at h
    linear_combination -h
  have geopos := geometric_one_le (show 0 ≤ p by omega) e
  have rest : 0 < S*geometric p e - E := by
    nlinarith only [hS, mul_nonneg (show 0 ≤ S by omega) (sub_nonneg.mpr geopos)]
  have hi : (S-D*(p-1))*p^(e+2) = S + E*(p-1) := by
    have hg := geometric_mul_pred p (e+2)
    rw [pow_succ p (e+2)] at hg
    linear_combination (p-1)*h - S*hg
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith only [low,rest] : S*p^(e+1) < D*p*p^(e+1)) powpos.le
  · by_contra! bad
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) powpos2.le
    nlinarith only [hi,hnonpos,hS,hE,mul_nonneg hE (show 0 ≤ p-1 by omega)]

/-- When both remaining primes occur to the first power, a single product controls the pair. -/
theorem two_primes {a S p q E : ℤ}
    (h : S*(p+1)*(q+1) = 2*a*p*q+E) :
    ((2*a-S)*p-S)*((2*a-S)*q-S) = 2*a*S-(2*a-S)*E := by
  linear_combination -(2*a-S)*h

end W9061584.Tail
end

section
namespace W9061584.Cofactor

open W9061584.Tail

/-- Divisor sum and value determine the base of a nontrivial prime power. -/
theorem recover_base (p : ℤ) (e : ℕ) :
    p*(geometric p (e+1)-p^(e+1)) = geometric p (e+1)-1 := by
  calc p*(geometric p (e+1)-p^(e+1)) = p*geometric p e := by
         rw [geometric_succ]; ring
       _ = geometric p (e+1)-1 := by change _ = p*geometric p e+1-1; ring

/-- For two distinct first powers, the sum of the primes is σ(R)−R−1. -/
theorem squarefree_pair {p q R T : ℤ} (hr : R=p*q) (ht : T=(p+1)*(q+1)) :
    (T-R-1)^2 - 4*R = (q-p)^2 := by
  rw [hr,ht];ring

/-- With two primes and one repeated exponent, the smaller prime is at most the cube root. -/
theorem repeated_pair_cube {p q e f : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hrepeated : 2 ≤ e ∨ 2 ≤ f) :
    p^3 ≤ p^e*q^f := by
  have pe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have qf : q ≤ q^f := Nat.le_self_pow (by omega) q
  rcases hrepeated with h|h
  · calc p^3 = p^2*p := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul (by gcongr) (hpq.trans qf)
  · calc p^3 = p*p^2 := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul pe (by calc p^2 ≤ q^2 := by gcongr
                                                    _ ≤ q^f := by gcongr; omega)

/-- Any three ordered nontrivial factors force the same cube-root bound. -/
theorem triple_cube {p x y z r : ℕ} (hx : p ≤ x) (hy : p ≤ y) (hz : p ≤ z) (hr : 1 ≤ r) :
    p^3 ≤ x*y*z*r := by
  calc p^3 = p*p*p*1 := by ring
       _ ≤ x*y*z*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) hr

end W9061584.Cofactor
end

section
namespace W9061584.Search

def geomTail (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => geomTail p e + p^e

theorem peel_sound {p c : ℕ} (hp : 0 < p) (hc : c % p ≠ 0) :
    ∀ (f e s r t : ℕ), peel p f (p^e*c) s = some (r,t) →
      r=c ∧ t=s*p^e + geomTail p e := by
  intro f
  induction f with
  | zero => simp [peel]
  | succ f ih =>
    intro e s r t h
    cases e with
    | zero =>
      simp [peel,hc] at h
      simp [geomTail, ← h.1, ← h.2]
    | succ e =>
      have he : p^(e+1)*c = p*(p^e*c) := by rw [pow_succ']; ac_rfl
      have hdiv : p*(p^e*c)/p = p^e*c := Nat.mul_div_cancel_left _ hp
      simp only [peel, he, Nat.mul_mod_right, if_true, hdiv] at h
      obtain ⟨hr,ht⟩ := ih e (s*p+1) r t h
      refine ⟨hr, ?_⟩
      rw [ht, geomTail, pow_succ]
      ring

theorem squarefreePair_possible {lo p q : ℕ} (hl : lo ≤ p) (hpq : p ≤ q) :
    squarefreePairPossible (p*q) ((p+1)*(q+1)) lo = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hz : (p+1)*(p+k+1) = p*(p+k) + (p+(p+k)) + 1 := by ring
  have hb : (p+1)*(p+k+1) - p*(p+k) - 1 = p+(p+k) := by rw [hz]; omega
  have hdisc : (p+(p+k))*(p+(p+k)) = 4*(p*(p+k)) + k^2 := by ring
  unfold squarefreePairPossible
  simp only [hb,hdisc]
  have hnot : ¬(4*(p*(p+k)) + k^2 < 4*(p*(p+k))) := by omega
  have hs : Nat.sqrt (k^2) = k := Nat.sqrt_eq' k
  simp only [hnot, if_false, Nat.add_sub_cancel_left, hs]
  have hk : k*k = k^2 := by ring
  simp [hk,show p + (p+k) - k = 2*p by omega,hl]
end W9061584.Search
end

section
/-!
The sorted-prime representation and its prefix lemmas below are adapted from
the merged parent reduction by zianyan233 and its credited contributors,
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R1.H3.R1`,
blob f4cf37f724d078b215294ab1ff27356ea9f2f6ab. The initialization for the
thirteen-excess case and prefix gcd condition are developed here.
-/

namespace W9061584.Sorted

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy


def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega


structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant


lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']



abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he



lemma sorted_three {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n) :
    ∃ ps, n.primeFactors.sort = 3 :: ps := by
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hmem' : 3 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr hmem
  cases hs : n.primeFactors.sort with
  | nil => simp [hs] at hmem'
  | cons p ps =>
    refine ⟨ps, ?_⟩
    have hP : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
    have hp := Nat.prime_of_mem_primeFactors hP
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
    have hlt : (p :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hle : p ≤ 3 := by
      rw [hs] at hmem'
      rcases List.mem_cons.mp hmem' with he | hm
      · omega
      · exact ((List.pairwise_cons.mp hlt).1 3 hm).le
    obtain ⟨a, ha⟩ := hpo
    have he : p = 3 := by have := hp.two_le; omega
    simp [he]


theorem initial_state {n : ℕ} (P : Problem n) (ho : Odd n)
    (hc : n.primeFactors.card = 10) (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) :
    ∃ ps : List ℕ, Rest n (3 ^ n.factorization 3) ps ∧ ps.length = 9 ∧ ∀ p ∈ ps, 7 ≤ p := by
  have h3 : 3 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨ps,hs⟩ := sorted_three ho P.abundant.pos.ne' h3
  have rest := initialRest P ho hs
  refine ⟨ps,rest,?_,?_⟩
  · have hh := congrArg List.length hs
    simp [hc] at hh
    omega
  · intro p hp
    have hpair : (3 :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hh := (List.pairwise_cons.mp hpair).1 p hp
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (hs ▸ List.mem_cons_of_mem 3 hp)
    have hn5 : p ≠ 5 := by intro h; apply h5; simpa [h] using Nat.dvd_of_mem_primeFactors hmem
    obtain ⟨k,hk⟩ := rest.odd p hp
    omega

theorem Rest.gcd_dvd {n m E : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hE : sigma 1 n = 2*n+E) : Nat.gcd (sigma 1 m) (2*m) ∣ E := by
  have hS : Nat.gcd (sigma 1 m) (2*m) ∣ sigma 1 n := by
    rw [h.sigma_eq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hA : Nat.gcd (sigma 1 m) (2*m) ∣ 2*n := by
    rw [h.eq_mul, ← Nat.mul_assoc];exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hE] at hS
  exact (Nat.dvd_add_right hA).mp hS

end W9061584.Sorted
end

section
namespace W9061584.Search

def geomSum (p e : ℕ) := p^e + geomTail p e

theorem geomSum_succ (p e : ℕ) : geomSum p (e+1) = geomSum p e * p + 1 := by
  have h : ∀ k, geomTail p k * p + 1 = geomTail p k + p^k := by
    intro k
    induction k with
    | zero => simp [geomTail]
    | succ k ih => simp only [geomTail, pow_succ]; nlinarith
  unfold geomSum
  simp only [geomTail,pow_succ]
  nlinarith [h e]

theorem geomSum_powSum (p e : ℕ) : geomSum p e = W9061584.Sorted.powSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail,W9061584.Sorted.powSum]
  | succ e ih => rw [geomSum_succ, W9061584.Sorted.powSum, ih]

/-- The remaining ordered prime powers, with their product and divisor sum. -/
inductive TailFactors : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (lo : ℕ) : TailFactors lo 0 1 1
  | cons {lo p e m r z : ℕ} (hp : p.Prime) (hodd : Odd p) (hl : lo ≤ p)
      (he : 1 ≤ e) (hrs : TailFactors (p+1) m r z) :
      TailFactors lo (m+1) (p^e * r) (geomSum p e * z)

theorem TailFactors.bounds {lo m r z : ℕ} (h : TailFactors lo m r z) :
    lo^m ≤ r ∧ 0 < r ∧ Odd r ∧ r ≤ z ∧ (0 < m → r < z) := by
  induction h with
  | nil lo => simp
  | @cons lo p e m r z hp hodd hl he hrs ih =>
    obtain ⟨hb,hr,ho,hz,_⟩ := ih
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
    have hpow : lo^m ≤ (p+1)^m := Nat.pow_le_pow_left (by omega) _
    have hlow : lo^(m+1) ≤ p^e*r := by
      rw [pow_succ']
      exact Nat.mul_le_mul (hl.trans hpe) (hpow.trans hb)
    have hG : p^e < geomSum p e := by
      unfold geomSum
      have : 0 < geomTail p e := by
        cases e with
        | zero => omega
        | succ e => simp [geomTail, Nat.zero_lt_of_lt (pow_pos hp.pos e)]
      omega
    have hlt := Nat.mul_lt_mul_of_pos_right hG hr
    exact ⟨hlow,Nat.mul_pos (pow_pos hp.pos _) hr,hodd.pow.mul ho,
      (hlt.trans_le (Nat.mul_le_mul_left _ hz)).le,fun _ => hlt.trans_le (Nat.mul_le_mul_left _ hz)⟩

theorem TailFactors.small_prime_free {lo m r z u : ℕ} (h : TailFactors lo m r z)
    (hu : u.Prime) (hul : u < lo) : ¬u ∣ r := by
  induction h with
  | nil => exact hu.not_dvd_one
  | @cons lo p e m r z hp ho hl he hr ih =>
    intro hd
    rcases hu.dvd_mul.mp hd with h1|h2
    · have hup : u ∣ p := hu.dvd_of_dvd_pow h1
      have : u = p := (Nat.prime_dvd_prime_iff_eq hu hp).mp hup
      omega
    · exact ih (by omega) h2

end W9061584.Search
end

section



namespace W9061584.Search

open W9061584.Sorted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tailFactors_of_list {n : ℕ} (ps : List ℕ) {lo : ℕ}
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, Nat.Prime p)
    (ho : ∀ p ∈ ps, Odd p) (hl : ∀ p ∈ ps, lo ≤ p)
    (he : ∀ p ∈ ps, 1 ≤ n.factorization p) :
    TailFactors lo ps.length (numProd n ps) (sigProd n ps) := by
  induction ps generalizing lo with
  | nil => exact TailFactors.nil lo
  | cons p ps ih =>
    have hs' := List.pairwise_cons.mp hs
    have hpp := hp p (by simp)
    have ht := ih (lo:=p+1) hs'.2
      (fun q hq => hp q (by simp [hq])) (fun q hq => ho q (by simp [hq]))
      (fun q hq => hs'.1 q hq) (fun q hq => he q (by simp [hq]))
    have hh := TailFactors.cons hpp (ho p (by simp)) (hl p (by simp)) (he p (by simp)) ht
    simpa only [numProd,sigProd,List.map_cons,List.prod_cons,List.length_cons,
      geomSum_powSum, powSum_eq_sigma hpp] using hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem Sorted.Rest.tailFactors {n a lo : ℕ} {ps : List ℕ} (h : Rest n a ps)
    (hl : ∀ p ∈ ps, lo ≤ p) : TailFactors lo ps.length (numProd n ps) (sigProd n ps) :=
  tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem geomTail_identity (p e : ℕ) : geomTail p e * p + 1 = geomSum p e := by
  induction e with
  | zero => simp [geomSum,geomTail]
  | succ e ih =>
    rw [geomSum_succ,geomTail]
    unfold geomSum at ih ⊢
    nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem singleton_formula (r z lo : ℕ) :
    tailReject 1 r z lo =
      if r < lo^1 ∨ z ≤ r ∨ r%2=0 then true else
      let p := (z-1)/(z-r)
      if (z-1)%(z-r) ≠ 0 ∨ p<lo ∨ r<p ∨ p<2 then true else
      match peel p 74 r 1 with
      | some (rest,_) => rest != 1
      | none => false := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tailReject_singleton {p lo e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hl : lo ≤ p) (he : 1 ≤ e) :
    tailReject 1 (p^e) (geomSum p e) lo = false := by
  have ht : TailFactors lo 1 (p^e) (geomSum p e) := by
    simpa using TailFactors.cons hp ho hl he (TailFactors.nil (p+1))
  obtain ⟨hlo,hr,hodd,_,hlt⟩ := ht.bounds
  have hlt' := hlt (by decide)
  have hne : p^e % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hodd; omega
  have hbad : ¬(p^e < lo^1 ∨ geomSum p e ≤ p^e ∨ p^e%2=0) := by omega
  have hd : geomSum p e - p^e = geomTail p e := by simp [geomSum]
  have hd0 : 0 < geomTail p e := by omega
  have hn : geomSum p e - 1 = p*geomTail p e := by
    have hh := geomTail_identity p e
    rw [Nat.mul_comm] at hh
    omega
  have hm : (geomSum p e - 1) % (geomSum p e - p^e) = 0 := by simp [hn,hd]
  have hq : (geomSum p e - 1) / (geomSum p e - p^e) = p := by
    rw [hn,hd,Nat.mul_div_cancel _ hd0]
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hbad2 : ¬((geomSum p e - 1) % (geomSum p e-p^e) ≠ 0 ∨ p<lo ∨ p^e<p ∨ p<2) := by
    have := hp.two_le
    omega
  rw [singleton_formula, if_neg hbad]
  dsimp only
  rw [hq, if_neg hbad2]
  cases h : peel p 74 (p^e) 1 with
  | none => rfl
  | some x =>
    obtain ⟨r,t⟩ := x
    have hh := peel_sound (c:=1) hp.pos (by simp [Nat.mod_eq_of_lt hp.one_lt]) 74 e 1 r t
    have hr' := (hh (by simpa using h)).1
    simp [hr']

end W9061584.Search
end

section
namespace W9061584.Search



set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Below the true least prime, the table contains only certified primes or its end marker. -/
def PrimeBarrier (p : ℕ) : Prop :=
  ∀ i, (∀ j < i, primeAt j ≠ p) → 2 ≤ primeAt i →
    (primeAt i).Prime ∧ primeAt i ≤ p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem smallFactor_correct {r m p : ℕ} (barrier : PrimeBarrier p)
    (hd : p ∣ r) (hmin : ∀ u, u.Prime → u < p → ¬u ∣ r)
    (hcap : p^(max 3 m) ≤ r) (f i : ℕ) (before : ∀ j < i, primeAt j ≠ p) :
    ∀ v, smallFactor r m f i = some v → v = p := by
  induction f generalizing i with
  | zero => simp [smallFactor]
  | succ f ih =>
    intro v hv
    rw [smallFactor] at hv
    split at hv
    · cases hv
    rename_i hn
    have h := barrier i before (by omega)
    have hl := Nat.pow_le_pow_left h.2 (max 3 m)
    have hbound : ¬(r < (primeAt i)^(max 3 m)) := by omega
    rw [if_neg hbound] at hv
    split at hv
    · rename_i hm
      have hdiv := Nat.dvd_of_mod_eq_zero hm
      have heq : primeAt i = p := by
        by_contra ne
        exact hmin _ h.1 (by omega) hdiv
      simpa [heq] using hv.symm
    · rename_i hm
      apply ih (i+1) _ v hv
      intro j hj
      by_cases he : j=i
      · subst j
        intro h
        exact hm (Nat.mod_eq_zero_of_dvd (h ▸ hd))
      · exact before j (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem tail_cube_or_pair {p e m r z : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) (h : TailFactors (p+1) (m+1) r z) :
    p^(max 3 (m+2)) ≤ p^e*r ∨
      (m=0 ∧ ∀ lo ≤ p, squarefreePairPossible (p^e*r) (geomSum p e*z) lo = true) := by
  by_cases hm : 1 ≤ m
  · left
    have ht : TailFactors p (m+2) (p^e*r) (geomSum p e*z) :=
      TailFactors.cons hp ho (by omega) he h
    rw [max_eq_right (by omega : 3 ≤ m+2)]
    exact ht.bounds.1
  · have hm0 : m=0 := by omega
    subst m
    cases h with
    | @cons _ q f _ y w hq hoq hpq hf hy =>
      cases hy
      simp only [Nat.mul_one]
      by_cases hed : 2 ≤ e ∨ 2 ≤ f
      · left
        exact W9061584.Cofactor.repeated_pair_cube hp.pos (by omega) he hf hed
      · have h1 : e=1 := by omega
        have h2 : f=1 := by omega
        subst e; subst f
        right
        refine ⟨trivial,?_⟩
        intro lo hlo
        simpa [geomSum,geomTail] using squarefreePair_possible (q:=q) hlo (by omega)

end W9061584.Search
end

section
namespace W9061584.Sorted

open Finset ArithmeticFunction

private theorem ratio_floor {b p : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hle : b ≤ p) (e : ℕ) :
    sigma 1 (p^e)*(b-1) ≤ p^e*b := by
  have hcross : p*(b-1) ≤ b*(p-1) := by
    zify [hb,show 1 ≤ p by omega]
    nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by have := hp.two_le; omega)
  calc
    sigma 1 (p^e)*(b-1)*(p-1) = (sigma 1 (p^e)*(p-1))*(b-1) := by ring
    _ ≤ (p^e*p)*(b-1) := Nat.mul_le_mul_right _ (sigma_prime_pow_mul_pred_lt hp e).le
    _ ≤ p^e*b*(p-1) := by simpa only [mul_assoc] using Nat.mul_le_mul_left (p^e) hcross

/-- Any certified increasing prime floor table can be used for either pruning bound. -/
theorem Rest.floor_bounds {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps) :
    floor.prod ≤ numProd n ps ∧
    sigProd n ps * (floor.map (fun b => b-1)).prod ≤ numProd n ps * floor.prod := by
  induction ps generalizing A floor with
  | nil =>
    cases hm
    simp [sigProd,numProd]
  | cons p ps ih =>
    cases floor with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons hb ht =>
        obtain ⟨hN,hS⟩ := ih h.push ht
        have hp := h.prime p (by simp)
        have he := h.exp p (by simp)
        have hv := hb.2.trans (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p)
        have hx := ratio_floor hp hb.1 hb.2 (n.factorization p)
        simp only [List.prod_cons, List.map_cons, numProd, sigProd] at *
        refine ⟨Nat.mul_le_mul hv hN,?_⟩
        calc
          _ = (sigma 1 (p^(n.factorization p))*(b-1)) *
              ((ps.map fun q => sigma 1 (q^(n.factorization q))).prod * (bs.map (fun j => j-1)).prod) := by ring
          _ ≤ (p^(n.factorization p)*b) * ((ps.map fun q => q^(n.factorization q)).prod*bs.prod) :=
              Nat.mul_le_mul hx hS
          _ = _ := by ring

theorem Rest.excludes_floor {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (P : Problem n)
    (hpos : 0 < (floor.map (fun b => b-1)).prod)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps)
    (cut : LIMIT ≤ A*floor.prod ∨ sigma 1 A * floor.prod ≤ 2*A*(floor.map (fun b => b-1)).prod) :
    False := by
  obtain ⟨hN,hS⟩ := h.floor_bounds hm
  rcases cut with hc|hc
  · exact (not_le_of_gt P.size) (h.eq_mul ▸ hc.trans (Nat.mul_le_mul_left A hN))
  · have hx := Nat.mul_lt_mul_of_pos_right P.abund hpos
    rw [h.sigma_eq] at hx
    nth_rw 1 [h.eq_mul] at hx
    have hy := Nat.mul_le_mul_left (sigma 1 A) hS
    have hz := Nat.mul_le_mul_right (numProd n ps) hc
    linarith only [hx,hy,hz]

end W9061584.Sorted
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

def floorPrimes (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => floorPrimes i m ++ [primeAt (i+m)]

theorem floorPair_eq (i m : ℕ) :
    floorPair i m = ((floorPrimes i m).prod,
      ((floorPrimes i m).map (fun b => b-1)).prod) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [floorPair,floorPrimes,ih]

theorem floorPrimes_cons (i m : ℕ) :
    floorPrimes i (m+1) = primeAt i :: floorPrimes (i+1) m := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    change floorPrimes i (m+1) ++ [primeAt (i+(m+1))] =
      primeAt i :: (floorPrimes (i+1) m ++ [primeAt (i+1+m)])
    rw [ih,show i+(m+1)=i+1+m by omega]
    rfl

def window (i m : ℕ) : Prop := ∀ k < m, 2 ≤ primeAt (i+k)

theorem floorPrimes_positive {i m : ℕ} (hw : window i m) :
    0 < ((floorPrimes i m).map (fun b => b-1)).prod := by
  induction m with
  | zero => simp [floorPrimes]
  | succ m ih =>
    have hh := hw m (by omega)
    have hs := ih (fun k hk => hw k (by omega))
    simpa [floorPrimes] using Nat.mul_pos hs (show 0 < primeAt (i+m)-1 by omega)

theorem floorPrimes_mono (table : ∀ p, p.Prime → PrimeBarrier p) {ps : List ℕ}
    (sorted : ps.Pairwise (· < ·)) (prime : ∀ p ∈ ps, Nat.Prime p) {i : ℕ}
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) (floorPrimes i ps.length) ps := by
  induction ps generalizing i with
  | nil => exact .nil
  | cons p ps ih =>
    have hsp := List.pairwise_cons.mp sorted
    have hbase : 2 ≤ primeAt i := by simpa using hw 0 (by simp)
    have hout := table p (prime p (by simp)) i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hbase
    rw [List.length_cons,floorPrimes_cons]
    refine .cons ⟨by omega,hout.2⟩ (ih hsp.2 (fun q hq => prime q (by simp [hq])) ?_ ?_)
    · intro k hk q hq
      by_cases e : k=i
      · subst k; exact lt_of_le_of_lt hout.2 (hsp.1 q hq)
      · exact before k (by omega) q (by simp [hq])
    · intro k hk
      have := hw (k+1) (by simpa using hk)
      rwa [show i+(k+1)=i+1+k by omega] at this

theorem viable_of_rest (table : ∀ p, p.Prime → PrimeBarrier p) {n a i : ℕ}
    {ps : List ℕ} (h : Rest n a ps) (P : Problem n)
    (before : ∀ k < i, ∀ p ∈ ps, primeAt k < p) (hw : window i ps.length) :
    viable a (sigma 1 a) i ps.length = true := by
  have hf := floorPrimes_mono table h.sorted h.prime before hw
  have hx := h.excludes_floor P (floorPrimes_positive hw) hf
  unfold viable
  rw [floorPair_eq]
  apply decide_eq_true
  change a*(floorPrimes i ps.length).prod < LIMIT ∧
    2*a*((floorPrimes i ps.length).map (fun b => b-1)).prod <
      sigma 1 a*(floorPrimes i ps.length).prod
  constructor
  · by_contra! hc; exact hx (Or.inl hc)
  · by_contra! hc; exact hx (Or.inr hc)

end W9061584.Search
end

section
namespace W9061584.Search




set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem multi_formula (m r z lo : ℕ) :
    tailReject (m+2) r z lo =
      if r < lo^(m+2) ∨ z ≤ r ∨ r%2=0 then true
      else if (m+1=1 && squarefreePairPossible r z lo) then false else
        match smallFactor r (m+2) (primes.size+1) 0 with
        | none => false
        | some 0 => true
        | some p =>
          if p<lo then true else
          match peel p 74 r 1 with
          | none => false
          | some (rest,gs) =>
            if z%gs ≠ 0 then true else tailReject (m+1) rest (z/gs) (p+1) := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tailReject_sound (table : ∀ p, p.Prime → PrimeBarrier p)
    {lo m r z : ℕ} (h : TailFactors lo m r z) : tailReject m r z lo = false := by
  induction h with
  | nil lo => rfl
  | @cons lo p e m r z hp ho hl he h ih =>
    cases m with
    | zero =>
      cases h
      simpa only [Nat.mul_one] using tailReject_singleton hp ho hl he
    | succ m =>
      have full := TailFactors.cons hp ho hl he h
      obtain ⟨hb,hr,hood,_,hz⟩ := full.bounds
      change lo^(m+2) ≤ p^e*r at hb
      have hh := hz (by omega)
      have hodd : (p^e*r)%2 ≠ 0 := by obtain ⟨k,hk⟩ := hood; omega
      have houter : ¬(p^e*r < lo^(m+2) ∨ geomSum p e*z ≤ p^e*r ∨ (p^e*r)%2=0) := by omega
      rw [multi_formula,if_neg houter]
      split
      · rfl
      rename_i hskip
      have hcap : p^(max 3 (m+2)) ≤ p^e*r := by
        rcases tail_cube_or_pair hp ho he h with hc|⟨hm,hq⟩
        · exact hc
        · subst m
          simp [hq lo hl] at hskip
      have hd : p ∣ p^e*r := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      have own := TailFactors.cons hp ho (le_refl p) he h
      have hsr := smallFactor_correct (table p hp) hd
        (fun u hu hu' => own.small_prime_free hu hu') hcap (primes.size+1) 0 (by omega)
      cases hs : smallFactor (p^e*r) (m+2) (primes.size+1) 0 with
      | none => rfl
      | some v =>
        have hv := hsr v hs
        subst v
        have pn := hp.ne_zero
        cases p with
        | zero => contradiction
        | succ p =>
          simp only [show ¬p+1<lo by omega,if_false]
          cases hpq : peel (p+1) 74 ((p+1)^e*r) 1 with
          | none => rfl
          | some pair =>
            obtain ⟨r',g⟩ := pair
            have hn : r%(p+1) ≠ 0 := by
              intro hz
              exact h.small_prime_free hp (by omega) (Nat.dvd_of_mod_eq_zero hz)
            obtain ⟨hr',hg⟩ := peel_sound hp.pos hn 74 e 1 r' g hpq
            have hg' : g=geomSum (p+1) e := by simpa [geomSum] using hg
            clear hg
            subst r'; subst g
            have hgpos : 0 < geomSum (p+1) e := by
              unfold geomSum
              exact Nat.add_pos_left (pow_pos hp.pos _) _
            simpa [Nat.mul_div_cancel_left _ hgpos] using ih

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem power_extension_bounds {n a p k b : ℕ} {ps : List ℕ}
    (h : Rest n a (p::ps)) (P : Problem n) (hn : ps ≠ [])
    (hk : k ≤ n.factorization p) (hb : ∀ q ∈ ps, b ≤ q) :
    a*p^k < limit ∧ sigma 1 a * powSum p k < 2*(a*p^k) ∧
      a*p^k*b^ps.length < limit := by
  have hp := h.prime p (by simp)
  have hs := h.push
  have hlt := hs.m_lt P hn
  have hd : a*p^k ∣ a*p^(n.factorization p) :=
    Nat.mul_dvd_mul_left _ (pow_dvd_pow p hk)
  have hdiv := dvd_trans hd hs.m_dvd
  have hle : a*p^k ≤ a*p^(n.factorization p) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hk)
  have hpref := hle.trans_lt hlt
  have hdef := sigma_deficient P.primitive hdiv hpref
  rw [h.sigma_mul_head k] at hdef
  have htail := tailFactors_of_list ps hs.sorted hs.prime hs.odd hb hs.exp
  have hfloor := htail.bounds.1
  have ht : a*p^k*b^ps.length ≤ n := by
    rw [hs.eq_mul]
    exact Nat.mul_le_mul hle hfloor
  exact ⟨hpref.trans P.size,hdef,lt_of_le_of_lt ht P.size⟩

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

/-- The complementary proper divisors sum to n after deleting a subset of excess weight. -/
theorem pseudo_of_subset {n : ℕ} {D : Finset ℕ} (P : Problem n) (hd : D ⊆ n.properDivisors)
    (hs : ∑ d ∈ D, d = sigma 1 n - 2*n) : n.Pseudoperfect := by
  refine ⟨P.abundant.pos, n.properDivisors \ D, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f:=fun d : ℕ => d) hd
  have htotal := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  have ha := Nat.abundant_iff_sum_divisors.mp P.abundant
  rw [sigma_one_apply] at hs
  omega

theorem cofactor_quantities {n a δ : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n a ps)
    (hδ : sigma 1 n = 2*n + δ) :
    0 < sigma 1 a ∧ 0 < numProd n ps ∧ numProd n ps ≤ (limit-1)/a ∧
    sigma 1 a * sigProd n ps = (2*a)*numProd n ps + δ ∧
      (2*a*numProd n ps+δ)/(sigma 1 a) = sigProd n ps := by
  have ha := h.m_pos P
  have hr := numProd_pos (n:=n) h.prime
  have hs : 0 < sigma 1 a := by
    have hab := P.abund
    rw [h.sigma_eq] at hab
    by_contra! hz
    have hz0 : sigma 1 a = 0 := by omega
    rw [hz0,Nat.zero_mul] at hab
    omega
  have htime := P.size
  change n < limit at htime
  have htop : numProd n ps ≤ (limit-1)/a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm,←h.eq_mul]
    omega
  have heq : sigma 1 a*sigProd n ps = (2*a)*numProd n ps+δ := by
    rw [←h.sigma_eq, mul_assoc,←h.eq_mul,hδ]
  refine ⟨hs,hr,htop,heq,?_⟩
  rw [←heq,Nat.mul_div_cancel_left _ hs]

theorem root_exponent_bound {n : ℕ} (P : Problem n) :
    n.factorization 3 ≤ 44 := by
  have hd := Nat.ordProj_dvd n 3
  change 3^(n.factorization 3) ∣ n at hd
  have hle := Nat.le_of_dvd P.abundant.pos hd
  by_contra! hs
  have hpow : 3^45 ≤ 3^(n.factorization 3) :=
    Nat.pow_le_pow_right (by decide) hs
  have hfixed : LIMIT ≤ 3^45 := by decide +kernel
  exact (not_le_of_gt P.size) (hfixed.trans (hpow.trans hle))

end W9061584.Search
end

section
namespace W9061584.Search

/-- Explicit proper-divisor sets used by the small arithmetic filter. -/
def witnessRows : ℕ → List (ℕ × Finset ℕ)
  | 14 => [(11, {3, 11}), (13, {1, 13})]
  | 18 => [(17, {1, 17})]
  | 22 => [(7, {1, 21}), (13, {9, 13}), (19, {3, 19})]
  | 26 => [(13, {1, 3, 9, 13}), (17, {9, 17}), (23, {3, 23})]
  | 34 => [(7, {1, 3, 9, 21}), (11, {1, 33}), (31, {3, 31})]
  | 38 => [(7, {1, 7, 9, 21}), (11, {11, 27}), (29, {9, 29}), (37, {1, 37})]
  | 42 => [(11, {9, 33}), (13, {3, 39}), (29, {1, 3, 9, 29}), (41, {1, 41})]
  | 46 => [(7, {3, 7, 9, 27}), (11, {1, 3, 9, 33}), (19, {19, 27}), (37, {9, 37}), (43, {3, 43})]
  | 54 => [(11, {1, 9, 11, 33}), (17, {3, 51}), (23, {1, 3, 23, 27}), (41, {1, 3, 9, 41}), (53, {1, 53})]
  | 58 => [(7, {1, 9, 21, 27}), (19, {1, 57}), (31, {27, 31})]
  | 62 => [(13, {1, 9, 13, 39}), (23, {3, 9, 23, 27}), (31, {1, 3, 27, 31}), (49, {1, 3, 9, 49}), (53, {9, 53}), (59, {3, 59}), (61, {1, 61})]
  | _ => []

def rowOK (δ : ℕ) (r : ℕ × Finset ℕ) : Bool :=
  decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62)

theorem cores_from_rows {δ : ℕ} (hδ : δ ∈ goals) :
    cores δ = (witnessRows δ).map Prod.fst := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem witness_rows_valid {δ : ℕ} (hδ : δ ∈ goals) :
    (witnessRows δ).all (rowOK δ) = true := by
  simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

theorem covered_subset {n A δ : ℕ} (hδ : δ ∈ goals) (hn : 62 < n) (h27 : 27 ∣ n)
    (hA : A ∣ n) (h : covered A δ = true) :
    ∃ D ⊆ n.properDivisors, (∑ d ∈ D, d) = δ := by
  unfold covered at h
  obtain ⟨k,hk,hm⟩ := List.any_eq_true.mp h
  have hkn : k ∣ n := (Nat.dvd_of_mod_eq_zero (eq_of_beq hm)).trans hA
  rw [cores_from_rows hδ] at hk
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hk
  have hdiv : Nat.lcm 27 r.1 ∣ n := Nat.lcm_dvd h27 (by simpa only [he] using hkn)
  have hv := List.all_eq_true.mp (witness_rows_valid hδ) r hr
  change decide ((∑ d ∈ r.2, d) = δ ∧ ∀ d ∈ r.2, d ∣ Nat.lcm 27 r.1 ∧ d ≤ 62) = true at hv
  obtain ⟨hs,hd⟩ := of_decide_eq_true hv
  refine ⟨r.2, ?_, hs⟩
  intro d h
  obtain ⟨h₁,h₂⟩ := hd d h
  exact Nat.mem_properDivisors.mpr ⟨h₁.trans hdiv, h₂.trans_lt hn⟩

end W9061584.Search
end

section
namespace W9061584.Search

/-- Every candidate in the exact cofactor progression is reached, for arbitrary fuel.
At zero fuel the checker returns true only after exceeding top. -/
theorem residueScan_hit {a s δ m lo top step R : ℕ} (hTop : R ≤ top)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false)
    (fuel r k : ℕ) (he : R = r+step*k) :
    residueScan a s δ m lo top step fuel r = false := by
  induction fuel generalizing r k with
  | zero =>
    have hr : r ≤ R := by rw [he]; omega
    simp [residueScan, show ¬top<r by omega]
  | succ f ih =>
    have hr : r ≤ R := by rw [he]; omega
    have hb : ¬ top<r := by omega
    cases k with
    | zero =>
      have hEq : R = r := by simpa using he
      subst r
      simp [residueScan, hb, hT]
    | succ k =>
      have hEq : R = (r+step)+step*k := by rw [he, Nat.mul_succ]; omega
      simp [residueScan, hb, ih (r+step) k hEq]

theorem congruence_start (R M : ℕ) (hr : 0<R) :
    ∃ k, R = (if R%M=0 then M else R%M) + M*k := by
  have h := (Nat.mod_add_div R M).symm
  by_cases hz : R%M=0
  · cases he : R/M with
    | zero => simp [hz,he] at h; omega
    | succ j =>
      refine ⟨j, ?_⟩
      simpa [hz, he, Nat.mul_succ, Nat.add_comm] using h
  · exact ⟨R/M, by simpa [hz] using h⟩

/-- The reduced cofactor residue computed by crtCheck, in its exact executable form. -/
theorem cofactor_mod {x S T R δ g : ℕ} (hS : 0<S) (hg : g=Nat.gcd S x)
    (hδ : g ∣ δ) (he : S*T = x*R+δ) :
    R % (S/g) =
      ((-((δ/g : ℕ) : ℤ) * Nat.gcdA (x/g) (S/g)) % ((S/g : ℕ) : ℤ)).toNat := by
  let a := x/g
  let m := S/g
  let e := δ/g
  have gdS : g ∣ S := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have gdX : g ∣ x := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have gpos : 0<g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hS
  have hm : g*m=S := by simpa [m, Nat.mul_comm] using Nat.div_mul_cancel gdS
  have ha : g*a=x := by simpa [a, Nat.mul_comm] using Nat.div_mul_cancel gdX
  have hge : g*e=δ := by simpa [e, Nat.mul_comm] using Nat.div_mul_cancel hδ
  have hc : Nat.gcd a m=1 := by
    change Nat.gcd (x/g) (S/g)=1
    rw [Nat.gcd_div gdX gdS, Nat.gcd_comm x S, ← hg, Nat.div_self gpos]
  have core : m*T = a*R+e := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    calc g*(m*T) = (g*m)*T := by ring
         _ = S*T := by rw [hm]
         _ = x*R+δ := he
         _ = g*(a*R+e) := by rw [←ha,←hge]; ring
  have coreZ : (m:ℤ)*(T:ℤ)=(a:ℤ)*(R:ℤ)+(e:ℤ) := by exact_mod_cast core
  let u := Nat.gcdA a m
  let v := Nat.gcdB a m
  have bez : (a:ℤ)*u+(m:ℤ)*v=1 := by
    have b := Nat.gcd_eq_gcd_ab (x:=a) (y:=m)
    rw [hc] at b
    exact b.symm
  have eq : (R:ℤ) = -(e:ℤ)*u+(m:ℤ)*(u*(T:ℤ)+v*(R:ℤ)) := by
    calc (R:ℤ) = ((a:ℤ)*u+(m:ℤ)*v)*(R:ℤ) := by rw [bez]; ring
         _ = -(e:ℤ)*u+u*((a:ℤ)*(R:ℤ)+(e:ℤ))+(m:ℤ)*v*(R:ℤ) := by ring
         _ = _ := by rw [←coreZ]; ring
  have xr : ((R%m : ℕ) : ℤ) = (R:ℤ)%(m:ℤ) := by norm_cast
  change R%m = ((-(e:ℤ)*u)%(m:ℤ)).toNat
  have hr : (R:ℤ)%(m:ℤ) = (-(e:ℤ)*u)%(m:ℤ) := by
    conv_lhs => rw [eq]
    simp [Int.add_emod]
  calc R%m = (((R%m:ℕ):ℤ)).toNat := rfl
       _ = ((R:ℤ)%(m:ℤ)).toNat := congrArg Int.toNat xr
       _ = _ := congrArg Int.toNat hr

theorem crtCheck_hit {a s δ g m lo top R : ℕ} (ds : List ℕ) (hδ : δ∈ds)
    (hs : 0<s) (hg : g=Nat.gcd s (2*a)) (hdiv : g∣δ)
    (hr : 0<R) (htop : R≤top) {T : ℕ} (hsigma : s*T=(2*a)*R+δ)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :
    crtCheck a s g m lo top (s/g) ds = false := by
  cases hcheck : crtCheck a s g m lo top (s/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hcheck
    have hmem := List.all_eq_true.mp hcheck δ hδ
    rw [← cofactor_mod hs hg hdiv hsigma] at hmem
    obtain ⟨k,hk⟩ := congruence_start R (s/g) hr
    have hfalse := residueScan_hit htop hT 18 _ k hk
    exact False.elim (by simp [hfalse] at hmem)

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction



set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def EveryBranch : Prop :=
  ∀ {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool),
    Problem n → Rest n a (p::ps) → ps ≠ [] →
    (∀ k < i, ∀ q ∈ p::ps, primeAt k < q) →
    primeScan cont a (sigma 1 a) ps.length primes.size i = true →
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem verify_sound (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    {n δ a i : ℕ} {ps ds : List ℕ} (P : Problem n)
    (hδ : sigma 1 n = 2*n+δ) (global : δ ∈ goals) (large : 62 < n) (hd27 : 27 ∣ n)
    (h : Rest n a ps) (before : ∀ k < i, ∀ q ∈ ps, primeAt k < q) (mem : δ ∈ ds)
    (accept : verify ps.length a (sigma 1 a) i ds = true) : n.Pseudoperfect := by
  induction ps generalizing a i ds with
  | nil => simp [verify] at accept
  | cons p ps ih =>
    have hdef := h.deficient P (by simp)
    have hlt := (h.m_lt P (by simp)).trans P.size
    have hguard : ¬(limit ≤ a ∨ 2*a ≤ sigma 1 a) := by
      change a < limit at hlt
      omega
    rw [List.length_cons,verify,if_neg hguard] at accept
    let g := Nat.gcd (sigma 1 a) (2*a)
    let ds' := ds.filter (fun e => e%g==0 && !covered a e)
    have hdg : g ∣ δ := h.gcd_dvd hδ
    by_cases hcov : covered a δ = true
    · obtain ⟨D,hD,hw⟩ := covered_subset global large hd27 h.m_dvd hcov
      apply pseudo_of_subset P hD
      omega
    have hmem : δ ∈ ds' := by simp [ds',mem,Nat.mod_eq_zero_of_dvd hdg,hcov]
    have hnempty : ds'.isEmpty = false := by
      cases hds : ds' with
      | nil => simp [hds] at hmem
      | cons => rfl
    change (if ds'.isEmpty then true else _) = true at accept
    rw [hnempty] at accept
    simp only [Bool.false_eq_true,if_false] at accept
    split at accept
    · have hlow (q : ℕ) (hq : q ∈ p::ps) : primeAt i ≤ q := by
        have hp := h.prime q hq
        by_cases hi : 2 ≤ primeAt i
        · exact (table q hp i (fun j hj => ne_of_lt (before j hj q hq)) hi).2
        · have := hp.two_le; omega
      have tail := tailFactors_of_list (p::ps) h.sorted h.prime h.odd hlow h.exp
      obtain ⟨hs,hr,ht,hsig,hdiv⟩ := cofactor_quantities P h hδ
      have htail := tailReject_sound table tail
      rw [←hdiv] at htail
      have hc := crtCheck_hit ds' hmem hs (rfl : g = Nat.gcd (sigma 1 a) (2*a))
        hdg hr ht hsig htail
      simp only [List.length_cons] at hc
      rw [hc] at accept
      contradiction
    · split at accept
      · contradiction
      rename_i hn
      have hn' : ps ≠ [] := by intro e; subst ps; simp at hn
      obtain ⟨j,hj,hnext⟩ := branch _ P h hn' before accept
      exact ih h.push hj hmem hnext

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted
open ArithmeticFunction

theorem sigma_three (e : ℕ) : sigma 1 (3^e) = (3*3^e-1)/2 := by
  have h := sigma_prime_pow_mul_pred_add_one Nat.prime_three e
  rw [pow_succ] at h
  norm_num at h
  omega

theorem initial_before {ps : List ℕ} (hl : ∀ q ∈ ps, 7 ≤ q) :
    ∀ k < 3, ∀ q ∈ ps, primeAt k < q := by
  intro k hk q hq
  have hq' := hl q hq
  interval_cases k <;> exact lt_of_lt_of_le (by decide +kernel) hq'

theorem canonical_case (table : ∀ p, p.Prime → PrimeBarrier p) (branch : EveryBranch)
    (checked : ∀ e, 3 ≤ e → e ≤ 44 → checkExponent e = true)
    {n : ℕ} (P : Problem n) (odd : Odd n) (hc : n.primeFactors.card=10)
    (he : 3 ≤ n.factorization 3) (h5 : ¬5 ∣ n) (hm : sigma 1 n - 2*n ∈ goals) :
    n.Pseudoperfect := by
  obtain ⟨ps,h,hlen,hl⟩ := initial_state P odd hc he h5
  have ht := tailFactors_of_list ps h.sorted h.prime h.odd hl h.exp
  have hr := ht.bounds.1
  rw [hlen] at hr
  have hag : 62 < numProd n ps := lt_of_lt_of_le (by decide : 62 < 7^9) hr
  have hone : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have hlarge : 62 < n := by
    rw [h.eq_mul]
    exact hag.trans_le (by simpa using Nat.mul_le_mul_right (numProd n ps) hone)
  have h27 : 27 ∣ n := (pow_dvd_pow 3 he).trans (Nat.ordProj_dvd n 3)
  have hs : sigma 1 n = 2*n+(sigma 1 n-2*n) := by have := P.abund; omega
  have ok := checked (n.factorization 3) he (root_exponent_bound P)
  apply verify_sound table branch P hs hm hlarge h27 h (initial_before hl) hm
  rw [hlen,sigma_three]
  exact ok

end W9061584.Search
end

section
namespace W9061584.Search

/-- When every earlier prime floor can still contain a model, an accepted scan
has checked the entire power loop for the actual prime index. -/
theorem primeScan_visit (cont : ℕ → ℕ → ℕ → Bool) (a s left target : ℕ)
    (fuel i : ℕ) (hit : i ≤ target)
    (floors : ∀ j, i ≤ j → j ≤ target → viable a s j (left+1) = true)
    (accept : primeScan cont a s left fuel i = true) :
    powerScan (fun aa ss => cont aa ss (target+1)) (primeAt target) (primeAt (target+1))
      a s (target+1) left 74 (primeAt target) (primeAt target+1) = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases bad : primes.size < i+left+1
    · simp [primeScan, bad] at accept
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a s (i+1) left 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a s left f (i+1) = true := by
      simpa [primeScan, bad, floors i (le_refl _) hit] using accept
    by_cases he : i=target
    · subst target
      exact both.1
    exact ih (i+1) (by omega) (fun j hj hx => floors j (by omega) hx) both.2

/-- A concrete exponent furnished by an actual factorization is checked if
its earlier partial prime powers cannot cross a valid terminating bound. -/
theorem powerScan_visit (cont : ℕ → ℕ → Bool) (p next a s idx left last : ℕ)
    (P G : ℕ → ℕ) (growP : ∀ j, P (j+1)=P j*p) (growG : ∀ j, G (j+1)=G j*p+1)
    (final : viable (a*P last) (s*G last) idx left = true)
    (fuel start : ℕ) (hstart : start ≤ last)
    (fits : ∀ j, start ≤ j → j ≤ last →
      a*P j < limit ∧ s*G j < 2*(a*P j) ∧ a*P j*next^left < limit)
    (accept : powerScan cont p next a s idx left fuel (P start) (G start) = true) :
    cont (a*P last) (s*G last) = true := by
  induction fuel generalizing start with
  | zero => simp [powerScan] at accept
  | succ f ih =>
    obtain ⟨hl,hs,ht⟩ := fits start (le_refl _) hstart
    have noStop : ¬(limit ≤ a*P start ∨ 2*(a*P start) ≤ s*G start ∨
      limit ≤ a*P start*next^left) := by omega
    have both :
        (!viable (a*P start) (s*G start) idx left || cont (a*P start) (s*G start)) = true ∧
        powerScan cont p next a s idx left f (P start*p) (G start*p+1) = true := by
      simpa [powerScan, noStop] using accept
    by_cases he : start=last
    · subst start
      simpa [final] using both.1
    have nextAccept : powerScan cont p next a s idx left f (P (start+1)) (G (start+1)) = true := by
      simpa only [growP, growG] using both.2
    exact ih (start+1) (by omega) (fun j hj hx => fits j (by omega) hx) nextAccept

end W9061584.Search
end

section
namespace W9061584.Search

/-- Each 11-bit certificate for q≤7001 contains either 1024 plus its prime-table
index, or a checked nontrivial divisor. Values for 0 and 1 are unused. -/
private def primePage (j : ℕ) : ℕ :=
  if j < 55 then
    if j < 27 then
      if j < 13 then
        if j < 6 then
          if j < 3 then
            if j < 1 then
              0x600a088028200080180200a00a078020060080380281c0080180281a00a0600200600a0580200a0080180281400a04802006008028028100080180280e00a0300200600a028028080080180280600a0100280300000000
            else
              if j < 2 then
                0x83c008028020060080580200e0080180200a00a0e80200600a0e0028360080180283400a0c80200600a0c00200a0080180200e00a0b8020060080280282c0080180282a0080380200600a0a0028260080180282400802802
              else
                0x854008018020160080280200600a148028500080180200a00a138020060080680284c0080180284a0080380200600a1200200a0080180284600a11002006008028020160080180284200a100020060080380283e00801802
          else
            if j < 4 then
              0x60080580286a0080180201a0080280200600a1a0028660080180200a00a1900200600a188028600080180285e008068020060080380200a0080180285c008058020060080280200e0080180285a00a1600200600a15802
            else
              if j < 5 then
                0x1600a2080200600a2000287e0080180287c008028020060080380201a0080180200a00a1e8020060080880200e0080180287800a1d80200600a1d00200a0080180287200a1c0020060080280286e0080180200e00a1b002
              else
                0x896008018028940080680200600a2480200e00801802890008028020060080980288e0080180200a00a2300200600a228028880080180200e0080580200600a2180200a00801802884008038020060080280202200801802
        else
          if j < 9 then
            if j < 7 then
              0x6008028028aa008018028a80080980200600a298028a40080180200e0080280200600a288028a00080180200a0080380200600a278020160080180201a00a2700200600a2680200a0080180202200a2600200600802802
            else
              if j < 8 then
                0xe00a30002006008028028be008018028bc00803802006008088028ba008018028b800802802006008068028b60080180200a00805802006008038028b4008018028b200a2c00200600a2b80200a0080180201600a2b002
              else
                0xa008018028d000a33802006008028028cc0080180201a00a3280200600803802026008018028c80080280200600a3180200e0080180200a008068020060080b802022008018028c400a308020060080580200a00801802
          else
            if j < 11 then
              if j < 10 then
                0x60080380200a008018028e4008088020060080280200e008018028e200a3800200600a3780201a008018028dc0080280200600a368028d80080180200a00a35802006008098028d4008018020160080380200600a34802
              else
                0x2600a3e8020060080880200a008018028f800806802006008028028f60080180200e00a3d00200600a3c8020160080180202e0080280200600a3c0028ee0080180200a00a3b002006008058028ea008018028e800a39802
            else
              if j < 12 then
                0x1a0080180200e00a4300200600a4280200a008018029080080380200600802802906008018029040080580200600a408020220080180290000802802006008038028fe0080180200a0080b80200600a3f00200e00801802
              else
                0x600a4800291e0080180291c00a468020060080980200a0080180291800a45802006008028020160080180202200a450020060080680200e0080180291200802802006008058020260080180200a00a4400200600a43802
      else
        if j < 20 then
          if j < 16 then
            if j < 14 then
              0xa00809802006008038029320080180293000a4b80200600a4b00200a0080180201a008058020060080280292a0080180292800a4980200600a4900202e0080180200e008028020060080e8029220080180200a00803802
            else
              if j < 15 then
                0xe0080180200a00a50802006008068029400080180202e00a4f80200600a4f00200a0080180200e00a4e8020060080280201a00801802938008038020060080580293600801802934008028020060080880203a00801802
              else
                0x600a558029540080180200a00a5480200600a54002026008018020220080380200600a5380200a0080180294c0080b8020060080280294a0080180201600a520020060080380294600801802944008028020060080f802
          else
            if j < 18 then
              if j < 17 then
                0x968008028020060080b80201a0080180200a0080e80200600a598020160080180296400a588020060080380200a0080180296000a578020060080280200e0080180295c0080880200600a568029580080180201a00802802
              else
                0x97a0080180203e00802802006008038020220080180200a0080580200600a5e00200e008018029760080980200600a5d00200a0080180201600a5c802006008028029700080180200e00a5b80200600a5b00296a00801802
            else
              if j < 19 then
                0x600a6280200e008018020220080280200600a620020160080180200a00a618020060080e8029840080180200e00a608020060080580200a00801802980008038020060080280297e008018020260080680200600a5f002
              else
                0x99c00a668020060080980203e0080180200e00802802006008068029980080180200a0080380200600a6580203a008018020160080880200600a6500200a0080180299200a640020060080280298e0080180202e00a63002
        else
          if j < 23 then
            if j < 21 then
              0x220080180201a008038020060080f802016008018029b00080280200600a6b8029ac0080180200a00806802006008038029aa008018029a800a6980200600a6900200a008018029a200a680020060080280299e00801802
            else
              if j < 22 then
                0x60080280202e008018029ba008058020060080380201a008018020260080280200600a6e00200e0080180200a00a6d802006008128029b40080180203a00a6c8020060080b80200a0080180200e0080980200600802802
              else
                0x9d0008068020060080280200e008018029ce0080f80200600a730029ca008018029c800802802006008058029c60080180200a00a7100200600a708029c0008018029be008038020060080680200a0080180202200a6f002
          else
            if j < 25 then
              if j < 24 then
                0xa008018029e200805802006008028029e00080180200e00812802006008088029de0080180201600802802006008098029dc0080180200a00a7680200600a760029d6008018029d400a748020060080380200a00801802
              else
                0x600a7d00200a0080180204a00803802006008028029f2008018029f000809802006008058029ee008018029ec00802802006008038029ea0080180200a00a7a00200600a7980200e008018029e40080b8020060080e802
            else
              if j < 26 then
                0xa080080580200600a8180200a0080180201a008088020060080280203e0080180201600a810020060080b80200e00801802a020080280200600a800029fe0080180200a00a7f00200600a7e8029f80080180200e00a7d802
              else
                0x1600801802a1800a858020060080880200a0080180203a00a850020060080280201a00801802a1200a8400200600a838020260080180200e008028020060081480202e0080180200a0080380200600a83002a0a00801802
    else
      if j < 41 then
        if j < 34 then
          if j < 30 then
            if j < 28 then
              0x600a8a802a2800801802a260080680200600a8900200a0080180200e0080e8020060080280205200801802a220080380200600a8800202200801802a1e0080280200600a8700204a0080180200a00a8680200600803802
            else
              if j < 29 then
                0xa0080880200600815802a3400801802026008038020060080580200a00801802a320080f80200600802802a30008018020220080b80200600803802a2e0080180201a0080280200600a8b00200e0080180200a00805802
              else
                0x260080180200a00a920020060080b802a460080180201600a910020060080380200a0080180203e00a908020060080280200e00801802a4000a8f80200600a8f002a3a00801802a380080280200600a8d80201600801802
          else
            if j < 32 then
              if j < 31 then
                0x600803802a540080180200a00a948020060080580200e0080180201a008128020060080980200a00801802a5000a938020060080280203a0080180200e0080680200600a93002a4a008018020520080280200600808802
              else
                0x2e0080280200600806802a680080180200a0080980200600a99802a640080180200e0081580200600a9880200a00801802a600080380200600802802a5e00801802a5c00a9680200600a9600201600801802a5600802802
            else
              if j < 33 then
                0xa7a0080180200e0080280200600805802a780080180200a0080380200600a9d802a7400801802a7200a9c0020060080f80200a0080180202600a9b80200600802802a6c0080180203a0080580200600a9a80200e00801802
              else
                0x60081480201a008018020160080280200600aa28020220080180200a00aa20020060080380202600801802a8600aa100200600aa080200a00801802a8000a9f802006008028020160080180201a0080e80200600a9f002
        else
          if j < 37 then
            if j < 35 then
              0xa9800aa58020060080380202e008018020220080280200600aa500200e0080180200a00aa480200600817802a9000801802a8e0080f8020060080680200a0080180200e008058020060080280204a00801802a8c00803802
            else
              if j < 36 then
                0xe0080180201600aaa80200600aaa00203a00801802aa60080280200600aa90020560080180200a00aa880200600aa8002a9e0080180203e008038020060081280200a00801802a9c0080680200600802802a9a00801802
              else
                0x6008028020220080180200e00aae80200600806802ab800801802ab60080280200600aad002ab20080180200a00aac0020060080880201a0080180202e008058020060080380200a00801802aae00aab00200600802802
          else
            if j < 39 then
              if j < 38 then
                0x160080380200600802802ace0080180205200ab300200600809802aca0080180203a0080280200600803802ac80080180200a00ab180200600ab100200e00801802ac200ab000200600aaf80200a00801802abc0080b802
              else
                0xa0080180205e008098020060080280201a0080180204a00ab700200600ab680200e00801802ad8008028020060080b802ad60080180200a008058020060080f802ad40080180200e00ab480200600ab400200a00801802
            else
              if j < 40 then
                0x600abb00200a00801802aea00aba00200600802802ae600801802ae40081580200600808802ae20080180200e0080280200600ab80020160080180200a008038020060080680202e00801802ade0081480200600805802
              else
                0x5600abe00200600abd80200a0080180200e00abd002006008028020260080180202e0080380200600abc802af00080180201a008028020060080e802aee0080180200a0080f802006008038020220080180201600806802
      else
        if j < 48 then
          if j < 44 then
            if j < 42 then
              0xb0a00801802b080080380200600ac180200a00801802b040080880200600802802b0200801802b0000abf8020060080380201600801802afc008028020060080980200e0080180200a00abe8020060080580204a00801802
            else
              if j < 43 then
                0x600ac80020520080180201a00ac78020060080380200a00801802b1c00ac68020060080280200e00801802b180080580200600ac5802b1400801802b120080280200600812802b100080180200a00ac380200600ac3002
              else
                0xa0080e8020060081a80200e00801802b3000acb80200600acb00200a00801802b2a00aca002006008028020160080180200e00ac98020060081780202200801802b24008028020060080580203e0080180200a00ac8802
          else
            if j < 46 then
              if j < 45 then
                0xb400080180200a008068020060080980205e0080180200e00acf80200600acf00200a00801802b3a0080380200600802802b380080180202200acd80200600acd002026008018020160080280200600803802b3200801802
              else
                0x600808802b4e0080180200a008038020060080e802b4c0080180204a0080b80200600ad280200a0080180205200ad200200600802802b460080180201a00ad10020060080580200e00801802b420080280200600815802
            else
              if j < 47 then
                0x3e0080280200600ad7002b5a0080180200a008148020060080380203a00801802026008058020060080680200a00801802b5800ad580200600802802b540080180201600ad480200600ad400201a0080180200e00802802
              else
                0x4a00801802b6c0080280200600ada80200e0080180200a0081580200600ada0020160080180202200ad980200600ad900200a0080180200e0080680200600802802b6200801802b60008038020060080b802b5e00801802
        else
          if j < 51 then
            if j < 49 then
              0x60080680203e0080180206a0080280200600ade002b760080180200a0080580200600add00201a0080180203a008038020060080980200a0080180201600adc80200600802802b7000801802b6e0080880200600803802
            else
              if j < 50 then
                0xe0080b8020060080f802b8600801802b840080280200600ae08020160080180200a0080980200600ae0002b7e00801802b7c0080e8020060080380200a0080180202e008178020060080280200e0080180205600ade802
              else
                0x1a00801802b9800ae580200600ae5002b920080180202200802802006008038020520080180200a0081a80200600ae400200e0080180201600ae380200600ae300200a0080180201a00ae280200600802802b8800801802
          else
            if j < 53 then
              if j < 52 then
                0x600802802ba600801802ba40080f80200600ae880200e00801802ba00080280200600ae7802b9c0080180200a00812802006008058020260080180200e008088020060080e80200a00801802b9a0080380200600802802
              else
                0xbba00aee002006008028020220080180203e0080580200600aed802bb40080180200e0080280200600aec802bb00080180200a0080380200600808802bae00801802bac008068020060081780200a00801802baa00aea002
            else
              if j < 54 then
                0xa0080180200e00af080200600802802016008018020260080380200600af000205e0080180202e008028020060080580201a0080180200a00aef80200600803802bbc00801802052008098020060081580200a00801802
              else
                0x600af500200a00801802bd2008058020060080280203e00801802bd00080680200600803802bce00801802016008028020060081d80200e0080180200a0080b80200600af3002bca00801802bc800af180200600af1002
  else
    if j < 82 then
      if j < 68 then
        if j < 61 then
          if j < 58 then
            if j < 56 then
              0xbea00afa0020060080380200a00801802be6008158020060080280200e00801802be400af88020060080580206a00801802be00080280200600af7802bdc0080180200a00af680200600af6002bd60080180201a00803802
            else
              if j < 57 then
                0xe00801802bfa0080580200600afe00200a00801802bf60080980200600802802bf40080180200e00afc80200600afc00202e00801802bee00802802006008068020760080180200a00afb0020060081280202200801802
              else
                0x600b028020160080180200e00b0200200600b0180200a00801802c04008038020060080280203a0080180201a00b0080200600b00002bfe008018020260080280200600803802bfc0080180200a0080680200600814802
          else
            if j < 59 then
              0xa0080380200600b06002c160080180206a00b050020060080680200a008018020160080b8020060080280202600801802c120081280200600b0400200e00801802c0e008028020060081e802c0c0080180200a00817802
            else
              if j < 60 then
                0x160080180200a00b098020060080380205600801802c2400b088020060080580200a0080180204a0080680200600802802c200080180203a00b0780200600b070020220080180200e0080280200600809802c1a00801802
              else
                0x60081780200e0080180200a0080880200600b0d00201a0080180201600b0c80200600b0c00200a0080180200e0081a80200600802802c2e008018020220080380200600b0b002c2a00801802c28008028020060080b802
        else
          if j < 64 then
            if j < 62 then
              0xc48008028020060080880204a0080180200a0081d80200600805802c4600801802c44008038020060080f80200a00801802c4200b1000200600802802c3e00801802c3c00b0e80200600803802c3800801802c3600802802
            else
              if j < 63 then
                0x3a00801802c580080280200600b15802c540080180200a00b1480200600809802c5000801802c4e00b130020060080380200a0080180201a00b128020060080280200e0080180202e008148020060080e80201600801802
              else
                0x600b19802c640080180207a0080280200600803802c620080180200a00b180020060080680200e008018020220080f80200600b1780200a00801802c5c00b168020060080280201a0080180200e0080580200600812802
          else
            if j < 66 then
              if j < 65 then
                0xc7800b1d80200600b1d00200e008018020160080280200600814802c720080180200a00b1c00200600b1b802c6c0080180200e008068020060080b80200a00801802c6a008038020060080280201600801802c6800808802
              else
                0x5200801802c8200b2000200600805802c7e0080180200e0080280200600b1f00201a0080180200a008038020060081d80206a0080180205e0081280200600b1e80200a00801802056008058020060080280202e00801802
            else
              if j < 67 then
                0x600802802c96008018020160080380200600b25002c92008018020220080280200600b24002c8e0080180200a00b230020060080380203e00801802c8a00b220020060080980200a00801802c8600b2100200600802802
              else
                0x2600b288020060080280205600801802ca000b278020060080380207a00801802c9c008028020060080e80200e0080180200a008098020060080f8020760080180201a0080580200600b2680200a0080180200e00b26002
      else
        if j < 75 then
          if j < 71 then
            if j < 69 then
              0xa0080180201600b2b8020060080280200e0080180206a00b2b0020060080b802caa00801802052008028020060080680203a0080180200a00b2a0020060080880201600801802ca60080380200600b2900200a00801802
            else
              if j < 70 then
                0x60080580200a008018020220081480200600802802cbc0080180200e00b2e8020060081e802cb800801802cb60080280200600b2d00202e0080180200a008058020060081580202600801802cb200b2c00200600803802
              else
                0xe008098020060080680200a0080180202e0080380200600802802ccc00801802cca00b3200200600b3180201a00801802cc400802802006008038020160080180200a00b308020060082180200e00801802cc000b2f802
          else
            if j < 73 then
              if j < 72 then
                0x2200801802cdc0081580200600b3680200a00801802cd80080680200600802802cd6008018020260080b8020060080880200e00801802cd40080280200600b3480205e0080180200a0080e80200600b34002cce00801802
              else
                0x60080380201a00801802cec0081d80200600b3a80200a00801802ce800b3980200600802802ce400801802ce200b38002006008148020160080180200e0080280200600b3780203e0080180200a0080380200600805802
            else
              if j < 74 then
                0xa00b3f00200600b3e80203a00801802cf800b3d8020060081a80200a0080180200e0080880200600802802cf40080180204a0080380200600806802cf200801802056008028020060080f802cf00080180200a00b3b802
              else
                0xd0a0080180200a00b4200200600b41802d0400801802d02008038020060080880200a0080180201a008098020060080280201600801802d000082180200600803802cfe0080180205e008028020060080580200e00801802
        else
          if j < 78 then
            if j < 76 then
              0x600b450020560080180200a0080b8020060080680204a0080180203a008178020060080380200a00801802d12008058020060080280200e0080180207a00b4400200600b43802022008018020160080280200600b43002
            else
              if j < 77 then
                0x1a0080280200600803802d200080180200a0080880200600b4780200e00801802d1c008068020060081d80200a0080180208600b46802006008028020260080180200e00b4600200600805802d160080180203e00802802
              else
                0xe00801802d34008028020060080880201a0080180200a00b4c80200600b4c002d2e0080180200e0080580200600b4b00200a00801802d2a0080380200600802802d280080180201600b4980200600b49002d2200801802
          else
            if j < 80 then
              if j < 79 then
                0x60080f802d460080180200e0080280200600823802d440080180200a008038020060081780201600801802d4200b500020060080e80200a00801802d3e00b4f00200600802802d3a00801802d380080980200600b4d802
              else
                0xd580080380200600b5580202600801802d540080280200600b54802d500080180200a0080580200600803802d4e0080180201a00b5300200600b5280200a00801802016008128020060080280207a00801802d4800806802
            else
              if j < 81 then
                0x8e00801802d620080f80200600803802d6000801802d5e008028020060080680200e0080180200a00b5700200600809802d5a0080180204a0081a8020060080580200a0080180200e0080b8020060080280205e00801802
              else
                0x60080280200e0080180201a00b5c00200600b5b802d6c00801802d6a008028020060080b8020220080180200a0080680200600b5a002052008018020160080380200600b5980200a0080180203a00b5900200600802802
    else
      if j < 96 then
        if j < 89 then
          if j < 85 then
            if j < 83 then
              0x5e00b5f80200600802802d7c0080180200e00b5e80200600821802016008018020220080280200600b5e002d760080180200a00b5d0020060080580202e0080180202600b5c8020060080380200a008018020760080e802
            else
              if j < 84 then
                0xa00801802052008038020060080280203e0080180202e008058020060081a802d8600801802d8400802802006008038020260080180200a00b608020060082480200e00801802d80008088020060080680200a00801802
              else
                0x600b6680200a00801802d980081e8020060080280201600801802d9600b6500200600b6480200e00801802d900080280200600805802d8e0080180200a00b6300200600808802d8a0080180200e00b6200200600809802
          else
            if j < 87 then
              if j < 86 then
                0xdac00b6a8020060080b80200a008018020220080580200600802802da800801802da600b6900200600806802da20080180200e008028020060081580206a0080180200a0080380200600b6800201a00801802d9e00b67002
              else
                0x2600801802dba0082180200600b6e00200a0080180200e0080f8020060080280202e0080180203a0080380200600805802db600801802db40080280200600b6c802db00080180200a0081280200600803802dae00801802
            else
              if j < 88 then
                0x60080680202200801802dc4008038020060081480200a0080180203e008238020060080280201a008018020160080e80200600803802dc20080180204a0080280200600b7000200e0080180200a00b6f80200600b6f002
              else
                0xa00b7680200600b7600201600801802dd6008068020060080380200a0080180206a00b750020060080280200e00801802dd200b7400200600b73802dcc00801802dca0080280200600b72002dc60080180200a00815802
        else
          if j < 92 then
            if j < 90 then
              0x1a0080180200a0080580200600b7a00200e00801802de600b7900200600b7880200a0080180201600808802006008028020760080180200e00b780020060080e802dde0080180201a0080280200600b7700205200801802
            else
              if j < 91 then
                0x600b7d8020160080180200a00b7d00200600812802df20080180200e00b7c0020060080580200a00801802dee0080380200600802802dec00801802dea0081a8020060080b80203a008018020920080280200600803802
              else
                0xe0080280200600b83002e0a0080180200a0080380200600b82002e060080180201600b8100200600b8080200a00801802e0000b7f80200600802802dfc00801802dfa008068020060080980200e00801802df800802802
          else
            if j < 94 then
              if j < 93 then
                0x16008018020260080280200600806802e160080180200a0080880200600803802e1400801802e120080f8020060081e80200a0080180202e0080980200600802802e100080180202200b838020060082380205600801802
              else
                0x600803802e2000801802e1e008028020060080880200e0080180200a008068020060081a802e1c0080180203e00b868020060081580200a0080180200e0081780200600802802086008018020760080380200600b86002
            else
              if j < 95 then
                0xe300081d80200600b8b80201a00801802e2c00802802006008058020920080180200a00b8a8020060080b802e2800801802e260080380200600b8900200a0080180204a00b88802006008028020260080180201a00805802
              else
                0xe400080180200e0080880200600b8f802e3c008018020160080280200600b8e80203a0080180200a00b8e0020060081480203e0080180202200b8d8020060080380200a00801802e3400b8c8020060080280200e00801802
      else
        if j < 103 then
          if j < 99 then
            if j < 97 then
              0x600802802e4c00801802e4a00b92002006008058020520080180202e008028020060080380204a0080180200a00b918020060080f80200e00801802e440081e8020060081780200a00801802e420080580200600802802
            else
              if j < 98 then
                0xe5e00b9700200600802802e5a0080180201600b960020060080680200e00801802e5600802802006008278020220080180200a0080b80200600b9500201a0080180200e00b9480200600b9400200a00801802e4e00803802
              else
                0xa0080180201a00b9b80200600802802e6c0080180208e00b9a8020060081d802e680080180200e0080280200600b99802e640080180200a0080380200600809802e620080180207a0080580200600b9800200a00801802
          else
            if j < 101 then
              if j < 100 then
                0x600ba080200a0080180200e00ba00020060080280201a00801802e7e0080380200600b9f00202e00801802e7a0080280200600b9e002e760080180200a00b9d0020060080380201600801802e720080880200600b9c002
              else
                0x2e008038020060080580200a00801802e8a00ba2002006008028020220080180205e008148020060080380207600801802e860080280200600ba100200e0080180200a00805802006008068020560080180202600812802
            else
              if j < 102 then
                0x7a0080180201600ba50020060080380200a008018020220080b8020060080280200e008018020860082480200600815802e920080180201a0080280200600ba40020160080180200a00ba380200600ba300203a00801802
              else
                0x60080580200e0080180203a00ba980200600ba900200a00801802ea200ba800200600802802e9e0080180200e0082780200600ba7002e9a00801802e98008028020060080f80201a0080180200a0081780200600ba5802
        else
          if j < 106 then
            if j < 104 then
              0xa00bac0020060081e8020220080180200e0080e80200600bab80200a00801802026008038020060080280204a00801802eac008068020060080880201600801802eaa0080280200600803802ea80080180200a00809802
            else
              if j < 105 then
                0xec40080180200a0080380200600bb080202600801802ec000baf8020060081280200a00801802ebc00bae8020060080280205200801802eb80080580200600bad80200e008018020760080280200600bad002eb200801802
              else
                0x600bb4002ece0080180200a008068020060080380208600801802ecc00bb28020060080e80200a0080180205600808802006008028020160080180202e00bb200200600bb180206a0080180200e0080280200600805802
          else
            if j < 108 then
              if j < 107 then
                0x520080280200600bb800200e0080180200a00bb780200600bb7002eda00801802ed8008098020060080880200a0080180200e0080580200600802802ed60080180201a0080380200600bb5002ed20080180201600802802
              else
                0xef000801802eee0080280200600821802eec0080180200a0081e8020060082980208e00801802eea008038020060080680200a00801802ee800bb980200600802802ee40080180202600bb88020060080380201a00801802
            else
              if j < 109 then
                0x600809802efe00801802efc0080280200600bbe802ef80080180200a0080880200600bbd802ef40080180206a008058020060080380200a0080180203a008068020060080280200e0080180201600bbc8020060080f802
              else
                0x3c200200600bc180200a00801802f040080e80200600802802f020080180200e00bc0002

def primeCode (q : ℕ) : ℕ := (primePage (q / 64) >>> (11 * (q % 64))) % 2048

def locate (q : ℕ) : ℕ := primeCode q - 1024

def lookupOK (q : ℕ) : Bool :=
  if q < 2 ∨ 7001 < q then true else
  if 1024 ≤ primeCode q then decide (locate q < primes.size ∧ primeAt (locate q) = q) else
  decide (1 < primeCode q ∧ primeCode q < q ∧ q % primeCode q = 0)

def entryOK (i : ℕ) : Bool :=
  if i < 901 then decide ((primeAt i).Prime ∧ (i+1 < 901 → primeAt i < primeAt (i+1))) else true

def tableRange (f : ℕ → Bool) (base width : ℕ) : Bool :=
  (List.range width).all fun j => f (base+j)

theorem tableRange_hit {f : ℕ → Bool} {base width j : ℕ} (h : tableRange f base width = true)
    (hj : j < width) : f (base+j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

end W9061584.Search
end

section
namespace W9061584.Search


set_option maxRecDepth 16384 in
private theorem prime0 : tableRange entryOK 0 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime1 : tableRange entryOK 16 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime2 : tableRange entryOK 32 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime3 : tableRange entryOK 48 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime4 : tableRange entryOK 64 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime5 : tableRange entryOK 80 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime6 : tableRange entryOK 96 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime7 : tableRange entryOK 112 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime8 : tableRange entryOK 128 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime9 : tableRange entryOK 144 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime10 : tableRange entryOK 160 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime11 : tableRange entryOK 176 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime12 : tableRange entryOK 192 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime13 : tableRange entryOK 208 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime14 : tableRange entryOK 224 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime15 : tableRange entryOK 240 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime16 : tableRange entryOK 256 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime17 : tableRange entryOK 272 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime18 : tableRange entryOK 288 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime19 : tableRange entryOK 304 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime20 : tableRange entryOK 320 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime21 : tableRange entryOK 336 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime22 : tableRange entryOK 352 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime23 : tableRange entryOK 368 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime24 : tableRange entryOK 384 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime25 : tableRange entryOK 400 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime26 : tableRange entryOK 416 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime27 : tableRange entryOK 432 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime28 : tableRange entryOK 448 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime29 : tableRange entryOK 464 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime30 : tableRange entryOK 480 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime31 : tableRange entryOK 496 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime32 : tableRange entryOK 512 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime33 : tableRange entryOK 528 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime34 : tableRange entryOK 544 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime35 : tableRange entryOK 560 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime36 : tableRange entryOK 576 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime37 : tableRange entryOK 592 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime38 : tableRange entryOK 608 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime39 : tableRange entryOK 624 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime40 : tableRange entryOK 640 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime41 : tableRange entryOK 656 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime42 : tableRange entryOK 672 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime43 : tableRange entryOK 688 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime44 : tableRange entryOK 704 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime45 : tableRange entryOK 720 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime46 : tableRange entryOK 736 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime47 : tableRange entryOK 752 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime48 : tableRange entryOK 768 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime49 : tableRange entryOK 784 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime50 : tableRange entryOK 800 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime51 : tableRange entryOK 816 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime52 : tableRange entryOK 832 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime53 : tableRange entryOK 848 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime54 : tableRange entryOK 864 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime55 : tableRange entryOK 880 16 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem prime56 : tableRange entryOK 896 16 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem prime_blocks : ∀ j, j < 57 → tableRange entryOK (j*16) 16 = true
  | 0, _ => prime0
  | 1, _ => prime1
  | 2, _ => prime2
  | 3, _ => prime3
  | 4, _ => prime4
  | 5, _ => prime5
  | 6, _ => prime6
  | 7, _ => prime7
  | 8, _ => prime8
  | 9, _ => prime9
  | 10, _ => prime10
  | 11, _ => prime11
  | 12, _ => prime12
  | 13, _ => prime13
  | 14, _ => prime14
  | 15, _ => prime15
  | 16, _ => prime16
  | 17, _ => prime17
  | 18, _ => prime18
  | 19, _ => prime19
  | 20, _ => prime20
  | 21, _ => prime21
  | 22, _ => prime22
  | 23, _ => prime23
  | 24, _ => prime24
  | 25, _ => prime25
  | 26, _ => prime26
  | 27, _ => prime27
  | 28, _ => prime28
  | 29, _ => prime29
  | 30, _ => prime30
  | 31, _ => prime31
  | 32, _ => prime32
  | 33, _ => prime33
  | 34, _ => prime34
  | 35, _ => prime35
  | 36, _ => prime36
  | 37, _ => prime37
  | 38, _ => prime38
  | 39, _ => prime39
  | 40, _ => prime40
  | 41, _ => prime41
  | 42, _ => prime42
  | 43, _ => prime43
  | 44, _ => prime44
  | 45, _ => prime45
  | 46, _ => prime46
  | 47, _ => prime47
  | 48, _ => prime48
  | 49, _ => prime49
  | 50, _ => prime50
  | 51, _ => prime51
  | 52, _ => prime52
  | 53, _ => prime53
  | 54, _ => prime54
  | 55, _ => prime55
  | 56, _ => prime56
  | j+57, h => by omega

set_option maxRecDepth 16384 in
theorem prime_valid {i : ℕ} (hi : i ≤ 900) : entryOK i = true := by
  have h := prime_blocks (i/16) (by omega)
  have hm := tableRange_hit (j := i%16) h (Nat.mod_lt _ (by decide))
  have he : i/16*16+i%16 = i := by omega
  simpa only [he] using hm

set_option maxRecDepth 16384 in
private theorem cover0 : tableRange lookupOK 0 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover1 : tableRange lookupOK 32 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover2 : tableRange lookupOK 64 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover3 : tableRange lookupOK 96 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover4 : tableRange lookupOK 128 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover5 : tableRange lookupOK 160 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover6 : tableRange lookupOK 192 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover7 : tableRange lookupOK 224 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover8 : tableRange lookupOK 256 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover9 : tableRange lookupOK 288 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover10 : tableRange lookupOK 320 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover11 : tableRange lookupOK 352 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover12 : tableRange lookupOK 384 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover13 : tableRange lookupOK 416 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover14 : tableRange lookupOK 448 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover15 : tableRange lookupOK 480 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover16 : tableRange lookupOK 512 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover17 : tableRange lookupOK 544 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover18 : tableRange lookupOK 576 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover19 : tableRange lookupOK 608 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover20 : tableRange lookupOK 640 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover21 : tableRange lookupOK 672 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover22 : tableRange lookupOK 704 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover23 : tableRange lookupOK 736 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover24 : tableRange lookupOK 768 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover25 : tableRange lookupOK 800 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover26 : tableRange lookupOK 832 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover27 : tableRange lookupOK 864 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover28 : tableRange lookupOK 896 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover29 : tableRange lookupOK 928 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover30 : tableRange lookupOK 960 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover31 : tableRange lookupOK 992 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover32 : tableRange lookupOK 1024 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover33 : tableRange lookupOK 1056 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover34 : tableRange lookupOK 1088 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover35 : tableRange lookupOK 1120 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover36 : tableRange lookupOK 1152 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover37 : tableRange lookupOK 1184 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover38 : tableRange lookupOK 1216 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover39 : tableRange lookupOK 1248 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover40 : tableRange lookupOK 1280 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover41 : tableRange lookupOK 1312 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover42 : tableRange lookupOK 1344 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover43 : tableRange lookupOK 1376 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover44 : tableRange lookupOK 1408 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover45 : tableRange lookupOK 1440 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover46 : tableRange lookupOK 1472 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover47 : tableRange lookupOK 1504 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover48 : tableRange lookupOK 1536 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover49 : tableRange lookupOK 1568 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover50 : tableRange lookupOK 1600 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover51 : tableRange lookupOK 1632 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover52 : tableRange lookupOK 1664 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover53 : tableRange lookupOK 1696 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover54 : tableRange lookupOK 1728 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover55 : tableRange lookupOK 1760 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover56 : tableRange lookupOK 1792 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover57 : tableRange lookupOK 1824 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover58 : tableRange lookupOK 1856 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover59 : tableRange lookupOK 1888 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover60 : tableRange lookupOK 1920 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover61 : tableRange lookupOK 1952 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover62 : tableRange lookupOK 1984 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover63 : tableRange lookupOK 2016 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover64 : tableRange lookupOK 2048 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover65 : tableRange lookupOK 2080 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover66 : tableRange lookupOK 2112 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover67 : tableRange lookupOK 2144 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover68 : tableRange lookupOK 2176 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover69 : tableRange lookupOK 2208 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover70 : tableRange lookupOK 2240 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover71 : tableRange lookupOK 2272 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover72 : tableRange lookupOK 2304 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover73 : tableRange lookupOK 2336 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover74 : tableRange lookupOK 2368 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover75 : tableRange lookupOK 2400 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover76 : tableRange lookupOK 2432 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover77 : tableRange lookupOK 2464 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover78 : tableRange lookupOK 2496 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover79 : tableRange lookupOK 2528 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover80 : tableRange lookupOK 2560 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover81 : tableRange lookupOK 2592 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover82 : tableRange lookupOK 2624 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover83 : tableRange lookupOK 2656 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover84 : tableRange lookupOK 2688 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover85 : tableRange lookupOK 2720 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover86 : tableRange lookupOK 2752 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover87 : tableRange lookupOK 2784 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover88 : tableRange lookupOK 2816 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover89 : tableRange lookupOK 2848 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover90 : tableRange lookupOK 2880 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover91 : tableRange lookupOK 2912 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover92 : tableRange lookupOK 2944 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover93 : tableRange lookupOK 2976 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover94 : tableRange lookupOK 3008 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover95 : tableRange lookupOK 3040 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover96 : tableRange lookupOK 3072 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover97 : tableRange lookupOK 3104 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover98 : tableRange lookupOK 3136 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover99 : tableRange lookupOK 3168 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover100 : tableRange lookupOK 3200 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover101 : tableRange lookupOK 3232 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover102 : tableRange lookupOK 3264 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover103 : tableRange lookupOK 3296 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover104 : tableRange lookupOK 3328 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover105 : tableRange lookupOK 3360 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover106 : tableRange lookupOK 3392 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover107 : tableRange lookupOK 3424 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover108 : tableRange lookupOK 3456 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover109 : tableRange lookupOK 3488 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover110 : tableRange lookupOK 3520 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover111 : tableRange lookupOK 3552 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover112 : tableRange lookupOK 3584 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover113 : tableRange lookupOK 3616 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover114 : tableRange lookupOK 3648 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover115 : tableRange lookupOK 3680 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover116 : tableRange lookupOK 3712 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover117 : tableRange lookupOK 3744 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover118 : tableRange lookupOK 3776 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover119 : tableRange lookupOK 3808 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover120 : tableRange lookupOK 3840 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover121 : tableRange lookupOK 3872 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover122 : tableRange lookupOK 3904 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover123 : tableRange lookupOK 3936 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover124 : tableRange lookupOK 3968 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover125 : tableRange lookupOK 4000 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover126 : tableRange lookupOK 4032 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover127 : tableRange lookupOK 4064 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover128 : tableRange lookupOK 4096 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover129 : tableRange lookupOK 4128 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover130 : tableRange lookupOK 4160 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover131 : tableRange lookupOK 4192 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover132 : tableRange lookupOK 4224 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover133 : tableRange lookupOK 4256 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover134 : tableRange lookupOK 4288 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover135 : tableRange lookupOK 4320 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover136 : tableRange lookupOK 4352 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover137 : tableRange lookupOK 4384 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover138 : tableRange lookupOK 4416 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover139 : tableRange lookupOK 4448 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover140 : tableRange lookupOK 4480 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover141 : tableRange lookupOK 4512 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover142 : tableRange lookupOK 4544 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover143 : tableRange lookupOK 4576 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover144 : tableRange lookupOK 4608 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover145 : tableRange lookupOK 4640 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover146 : tableRange lookupOK 4672 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover147 : tableRange lookupOK 4704 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover148 : tableRange lookupOK 4736 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover149 : tableRange lookupOK 4768 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover150 : tableRange lookupOK 4800 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover151 : tableRange lookupOK 4832 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover152 : tableRange lookupOK 4864 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover153 : tableRange lookupOK 4896 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover154 : tableRange lookupOK 4928 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover155 : tableRange lookupOK 4960 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover156 : tableRange lookupOK 4992 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover157 : tableRange lookupOK 5024 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover158 : tableRange lookupOK 5056 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover159 : tableRange lookupOK 5088 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover160 : tableRange lookupOK 5120 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover161 : tableRange lookupOK 5152 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover162 : tableRange lookupOK 5184 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover163 : tableRange lookupOK 5216 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover164 : tableRange lookupOK 5248 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover165 : tableRange lookupOK 5280 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover166 : tableRange lookupOK 5312 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover167 : tableRange lookupOK 5344 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover168 : tableRange lookupOK 5376 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover169 : tableRange lookupOK 5408 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover170 : tableRange lookupOK 5440 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover171 : tableRange lookupOK 5472 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover172 : tableRange lookupOK 5504 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover173 : tableRange lookupOK 5536 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover174 : tableRange lookupOK 5568 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover175 : tableRange lookupOK 5600 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover176 : tableRange lookupOK 5632 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover177 : tableRange lookupOK 5664 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover178 : tableRange lookupOK 5696 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover179 : tableRange lookupOK 5728 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover180 : tableRange lookupOK 5760 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover181 : tableRange lookupOK 5792 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover182 : tableRange lookupOK 5824 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover183 : tableRange lookupOK 5856 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover184 : tableRange lookupOK 5888 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover185 : tableRange lookupOK 5920 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover186 : tableRange lookupOK 5952 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover187 : tableRange lookupOK 5984 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover188 : tableRange lookupOK 6016 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover189 : tableRange lookupOK 6048 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover190 : tableRange lookupOK 6080 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover191 : tableRange lookupOK 6112 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover192 : tableRange lookupOK 6144 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover193 : tableRange lookupOK 6176 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover194 : tableRange lookupOK 6208 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover195 : tableRange lookupOK 6240 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover196 : tableRange lookupOK 6272 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover197 : tableRange lookupOK 6304 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover198 : tableRange lookupOK 6336 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover199 : tableRange lookupOK 6368 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover200 : tableRange lookupOK 6400 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover201 : tableRange lookupOK 6432 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover202 : tableRange lookupOK 6464 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover203 : tableRange lookupOK 6496 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover204 : tableRange lookupOK 6528 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover205 : tableRange lookupOK 6560 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover206 : tableRange lookupOK 6592 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover207 : tableRange lookupOK 6624 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover208 : tableRange lookupOK 6656 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover209 : tableRange lookupOK 6688 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover210 : tableRange lookupOK 6720 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover211 : tableRange lookupOK 6752 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover212 : tableRange lookupOK 6784 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover213 : tableRange lookupOK 6816 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover214 : tableRange lookupOK 6848 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover215 : tableRange lookupOK 6880 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover216 : tableRange lookupOK 6912 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover217 : tableRange lookupOK 6944 32 = true := by decide +kernel
set_option maxRecDepth 16384 in
private theorem cover218 : tableRange lookupOK 6976 32 = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem cover_blocks : ∀ j, j < 219 → tableRange lookupOK (j*32) 32 = true
  | 0, _ => cover0
  | 1, _ => cover1
  | 2, _ => cover2
  | 3, _ => cover3
  | 4, _ => cover4
  | 5, _ => cover5
  | 6, _ => cover6
  | 7, _ => cover7
  | 8, _ => cover8
  | 9, _ => cover9
  | 10, _ => cover10
  | 11, _ => cover11
  | 12, _ => cover12
  | 13, _ => cover13
  | 14, _ => cover14
  | 15, _ => cover15
  | 16, _ => cover16
  | 17, _ => cover17
  | 18, _ => cover18
  | 19, _ => cover19
  | 20, _ => cover20
  | 21, _ => cover21
  | 22, _ => cover22
  | 23, _ => cover23
  | 24, _ => cover24
  | 25, _ => cover25
  | 26, _ => cover26
  | 27, _ => cover27
  | 28, _ => cover28
  | 29, _ => cover29
  | 30, _ => cover30
  | 31, _ => cover31
  | 32, _ => cover32
  | 33, _ => cover33
  | 34, _ => cover34
  | 35, _ => cover35
  | 36, _ => cover36
  | 37, _ => cover37
  | 38, _ => cover38
  | 39, _ => cover39
  | 40, _ => cover40
  | 41, _ => cover41
  | 42, _ => cover42
  | 43, _ => cover43
  | 44, _ => cover44
  | 45, _ => cover45
  | 46, _ => cover46
  | 47, _ => cover47
  | 48, _ => cover48
  | 49, _ => cover49
  | 50, _ => cover50
  | 51, _ => cover51
  | 52, _ => cover52
  | 53, _ => cover53
  | 54, _ => cover54
  | 55, _ => cover55
  | 56, _ => cover56
  | 57, _ => cover57
  | 58, _ => cover58
  | 59, _ => cover59
  | 60, _ => cover60
  | 61, _ => cover61
  | 62, _ => cover62
  | 63, _ => cover63
  | 64, _ => cover64
  | 65, _ => cover65
  | 66, _ => cover66
  | 67, _ => cover67
  | 68, _ => cover68
  | 69, _ => cover69
  | 70, _ => cover70
  | 71, _ => cover71
  | 72, _ => cover72
  | 73, _ => cover73
  | 74, _ => cover74
  | 75, _ => cover75
  | 76, _ => cover76
  | 77, _ => cover77
  | 78, _ => cover78
  | 79, _ => cover79
  | 80, _ => cover80
  | 81, _ => cover81
  | 82, _ => cover82
  | 83, _ => cover83
  | 84, _ => cover84
  | 85, _ => cover85
  | 86, _ => cover86
  | 87, _ => cover87
  | 88, _ => cover88
  | 89, _ => cover89
  | 90, _ => cover90
  | 91, _ => cover91
  | 92, _ => cover92
  | 93, _ => cover93
  | 94, _ => cover94
  | 95, _ => cover95
  | 96, _ => cover96
  | 97, _ => cover97
  | 98, _ => cover98
  | 99, _ => cover99
  | 100, _ => cover100
  | 101, _ => cover101
  | 102, _ => cover102
  | 103, _ => cover103
  | 104, _ => cover104
  | 105, _ => cover105
  | 106, _ => cover106
  | 107, _ => cover107
  | 108, _ => cover108
  | 109, _ => cover109
  | 110, _ => cover110
  | 111, _ => cover111
  | 112, _ => cover112
  | 113, _ => cover113
  | 114, _ => cover114
  | 115, _ => cover115
  | 116, _ => cover116
  | 117, _ => cover117
  | 118, _ => cover118
  | 119, _ => cover119
  | 120, _ => cover120
  | 121, _ => cover121
  | 122, _ => cover122
  | 123, _ => cover123
  | 124, _ => cover124
  | 125, _ => cover125
  | 126, _ => cover126
  | 127, _ => cover127
  | 128, _ => cover128
  | 129, _ => cover129
  | 130, _ => cover130
  | 131, _ => cover131
  | 132, _ => cover132
  | 133, _ => cover133
  | 134, _ => cover134
  | 135, _ => cover135
  | 136, _ => cover136
  | 137, _ => cover137
  | 138, _ => cover138
  | 139, _ => cover139
  | 140, _ => cover140
  | 141, _ => cover141
  | 142, _ => cover142
  | 143, _ => cover143
  | 144, _ => cover144
  | 145, _ => cover145
  | 146, _ => cover146
  | 147, _ => cover147
  | 148, _ => cover148
  | 149, _ => cover149
  | 150, _ => cover150
  | 151, _ => cover151
  | 152, _ => cover152
  | 153, _ => cover153
  | 154, _ => cover154
  | 155, _ => cover155
  | 156, _ => cover156
  | 157, _ => cover157
  | 158, _ => cover158
  | 159, _ => cover159
  | 160, _ => cover160
  | 161, _ => cover161
  | 162, _ => cover162
  | 163, _ => cover163
  | 164, _ => cover164
  | 165, _ => cover165
  | 166, _ => cover166
  | 167, _ => cover167
  | 168, _ => cover168
  | 169, _ => cover169
  | 170, _ => cover170
  | 171, _ => cover171
  | 172, _ => cover172
  | 173, _ => cover173
  | 174, _ => cover174
  | 175, _ => cover175
  | 176, _ => cover176
  | 177, _ => cover177
  | 178, _ => cover178
  | 179, _ => cover179
  | 180, _ => cover180
  | 181, _ => cover181
  | 182, _ => cover182
  | 183, _ => cover183
  | 184, _ => cover184
  | 185, _ => cover185
  | 186, _ => cover186
  | 187, _ => cover187
  | 188, _ => cover188
  | 189, _ => cover189
  | 190, _ => cover190
  | 191, _ => cover191
  | 192, _ => cover192
  | 193, _ => cover193
  | 194, _ => cover194
  | 195, _ => cover195
  | 196, _ => cover196
  | 197, _ => cover197
  | 198, _ => cover198
  | 199, _ => cover199
  | 200, _ => cover200
  | 201, _ => cover201
  | 202, _ => cover202
  | 203, _ => cover203
  | 204, _ => cover204
  | 205, _ => cover205
  | 206, _ => cover206
  | 207, _ => cover207
  | 208, _ => cover208
  | 209, _ => cover209
  | 210, _ => cover210
  | 211, _ => cover211
  | 212, _ => cover212
  | 213, _ => cover213
  | 214, _ => cover214
  | 215, _ => cover215
  | 216, _ => cover216
  | 217, _ => cover217
  | 218, _ => cover218
  | j+219, h => by omega

set_option maxRecDepth 16384 in
theorem cover_valid {i : ℕ} (hi : i ≤ 7001) : lookupOK i = true := by
  have h := cover_blocks (i/32) (by omega)
  have hm := tableRange_hit (j := i%32) h (Nat.mod_lt _ (by decide))
  have he : i/32*32+i%32 = i := by omega
  simpa only [he] using hm

end W9061584.Search
end

section
namespace W9061584.Search

theorem table_size : primes.size = 901 := by decide +kernel

theorem primeAt_prime {i : ℕ} (hi : i < primes.size) : (primeAt i).Prime := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos hi] at h
  exact (of_decide_eq_true h).1

theorem primeAt_adjacent {i : ℕ} (hi : i+1 < primes.size) : primeAt i < primeAt (i+1) := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos (by omega : i < 901)] at h
  exact (of_decide_eq_true h).2 hi

theorem primeAt_strict {i j : ℕ} (hij : i < j) (hj : j < primes.size) :
    primeAt i < primeAt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact primeAt_adjacent hj
    exact (ih (by omega) (by omega)).trans (primeAt_adjacent hj)

theorem primeAt_cap {i : ℕ} (hi : i < primes.size) : primeAt i ≤ 7001 := by
  have last : primeAt 900 = 7001 := by decide +kernel
  rw [←last]
  by_cases he : i=900
  · simp [he]
  rw [table_size] at hi
  exact (primeAt_strict (by omega) (by rw [table_size]; omega)).le

theorem prime_index {q : ℕ} (hq : q.Prime) (hcap : q ≤ 7001) :
    locate q < primes.size ∧ primeAt (locate q) = q := by
  have h := cover_valid hcap
  have good : ¬ (q < 2 ∨ 7001 < q) := by have := hq.two_le; omega
  unfold lookupOK at h
  rw [if_neg good] at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hd, hlt, hz⟩ := of_decide_eq_true h
    have hv := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hz)
    omega

/-- If p has not previously occurred, positive table entry i is a prime no greater than p.
The case of p above the complete table range uses the certified final entry. -/
theorem primeAt_barrier {p i : ℕ} (hp : p.Prime)
    (before : ∀ k, k < i → primeAt k ≠ p) (hlo : 2 ≤ primeAt i) :
    (primeAt i).Prime ∧ primeAt i ≤ p := by
  have hi : i < primes.size := by
    by_contra! h
    have hz : primeAt i=0 := by
      simp [primeAt, Array.getElem?_eq_none h]
    omega
  refine ⟨primeAt_prime hi, ?_⟩
  by_cases hc : p ≤ 7001
  · obtain ⟨hj, he⟩ := prime_index hp hc
    have hij : i ≤ locate p := by
      by_contra! bad
      exact before _ bad he
    by_cases hEq : i=locate p
    · exact le_of_eq (by simpa [hEq] using he)
    rw [←he]
    exact (primeAt_strict (by omega) hj).le
  · exact (primeAt_cap hi).trans (by omega)

/-- For a real cofactor with minimum prime factor p within the cube or m-th-power cap,
a successful numerical factor selection must return precisely p. Fuel or table exhaustion
retains the conservative return value none. -/
theorem smallFactor_finds {r m p : ℕ} (hp : p.Prime) (hpR : p ∣ r)
    (least : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) (hpow : p^(max 3 m) ≤ r)
    (fuel i : ℕ) (before : ∀ k, k < i → primeAt k ≠ p) {q : ℕ}
    (hfind : smallFactor r m fuel i = some q) : q=p := by
  exact smallFactor_correct (fun j hprev hlo => primeAt_barrier hp hprev hlo)
    hpR (fun u hu hup hd => (not_lt_of_ge (least u hu hd)) hup) hpow fuel i before q hfind

theorem primeScan_exhaustion (cont : ℕ → ℕ → ℕ → Bool) (a s left fuel i : ℕ)
    (hfloor : ∀ j, i ≤ j → j+left+1 ≤ primes.size → viable a s j (left+1)=true) :
    primeScan cont a s left fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases done : primes.size < i+left+1
    · simp [primeScan,done]
    have yes := hfloor i (le_refl _) (by omega)
    have hn := ih (i+1) (fun j hj hc => hfloor j (by omega) hc)
    simp [primeScan,done,yes,hn]

end W9061584.Search
end

section
namespace W9061584.Search

open W9061584.Sorted ArithmeticFunction

private theorem scan_barrier (p : ℕ) (hp : p.Prime) : PrimeBarrier p :=
  fun _ before hlo => primeAt_barrier hp before hlo

set_option maxRecDepth 8192 in
/-- A successful scan reaches the true least remaining prime and its exact exponent.
    All table entries before the returned index are smaller than every remaining prime. -/
theorem primeScan_rest {n a p : ℕ} {ps : List ℕ} (h : Rest n a (p::ps))
    (P : Problem n) (hn : ps ≠ []) (cont : ℕ → ℕ → ℕ → Bool) (fuel i : ℕ)
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length fuel i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases overflow : primes.size < i+ps.length+1
    · simp [primeScan,overflow] at accept
    have hw : window i (p::ps).length := by
      intro k hk
      simp only [List.length_cons] at hk
      exact (primeAt_prime (i := i+k) (by omega)).two_le
    have hv : viable a (sigma 1 a) i (ps.length+1) = true := by
      simpa only [List.length_cons] using
        (viable_of_rest (n := n) (a := a) (i := i) (ps := p::ps)
          scan_barrier h P before hw)
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a (sigma 1 a) ps.length f (i+1) = true := by
      simpa [primeScan,overflow,hv] using accept
    have hp := h.prime p (by simp)
    have hlo : 2 ≤ primeAt i := (primeAt_prime (i := i) (by omega)).two_le
    have hle := (scan_barrier p hp i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hlo).2
    have sorted := (List.pairwise_cons.mp h.sorted).1
    by_cases hit : primeAt i = p
    · have tailBefore : ∀ k < i+1, ∀ q ∈ ps, primeAt k < q := by
        intro k hk q hq
        by_cases he : k=i
        · subst k
          rw [hit]
          exact sorted q hq
        · exact before k (by omega) q (List.mem_cons_of_mem _ hq)
      have remaining : 0 < ps.length := by
        cases ps with
        | nil => exact False.elim (hn rfl)
        | cons q qs => exact Nat.zero_lt_succ _
      have tailWindow : window (i+1) ps.length := by
        intro k hk
        exact (primeAt_prime (i := i+1+k) (by omega)).two_le
      have least : ∀ q ∈ ps, primeAt (i+1) ≤ q := by
        intro q hq
        exact (scan_barrier q (h.prime q (List.mem_cons_of_mem _ hq)) (i+1)
          (fun k hk => ne_of_lt (tailBefore k hk q hq))
          (primeAt_prime (i := i+1) (by omega)).two_le).2
      have final : viable (a*p^(n.factorization p))
          (sigma 1 a*powSum p (n.factorization p)) (i+1) ps.length = true := by
        rw [← h.sigma_mul_head]
        exact viable_of_rest (n := n) (a := a*p^(n.factorization p)) (i := i+1)
          (ps := ps) scan_barrier h.push P tailBefore tailWindow
      have powers : powerScan (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (p^1) (powSum p 1) = true := by
        simpa only [hit,pow_one,powSum,Nat.one_mul] using both.1
      have checked := powerScan_visit (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
        a (sigma 1 a) (i+1) ps.length (n.factorization p)
        (fun j => p^j) (powSum p) (fun j => pow_succ p j) (fun _ => rfl)
        final 74 1 (h.exp p (by simp))
        (fun k _ hk => power_extension_bounds h P hn hk least) powers
      refine ⟨i+1,tailBefore,?_⟩
      rw [h.sigma_mul_head]
      exact checked
    · apply ih (i+1) _ both.2
      intro k hk q hq
      by_cases he : k=i
      · subst k
        have less : primeAt i < p := lt_of_le_of_ne hle hit
        rcases List.mem_cons.mp hq with eqp | htail
        · simpa only [eqp] using less
        · exact less.trans (sorted q htail)
      · exact before k (by omega) q hq

theorem branch_hit {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool)
    (P : Problem n) (h : Rest n a (p::ps)) (hn : ps ≠ [])
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length primes.size i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true :=
  primeScan_rest h P hn cont primes.size i before accept

end W9061584.Search
end

section
namespace W9061584.Search

abbrev Continuation := ℕ → ℕ → ℕ → List ℕ → Bool
abbrev Marked := ℕ → Continuation

/-- One ordinary verifier layer, with its recursive calls exposed. -/
def layer (m a s i : ℕ) (ds : List ℕ) (cont : Continuation) : Bool :=
    if limit≤a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl≤16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => cont aa ss j ds) a s m primes.size i

/-- Each marked descendant is proved separately. The initial call itself is always checked. -/
def sharded (marked : Marked) : ℕ → Continuation
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    layer m a s i ds fun aa ss j dd =>
      marked m aa ss j dd || sharded marked m aa ss j dd

theorem sharded_eq (marked : Marked)
    (hknown : ∀ m a s i ds, marked m a s i ds = true →
      sharded marked m a s i ds = true)
    (m : ℕ) : ∀ a s i ds, sharded marked m a s i ds = verify m a s i ds := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    have hf : (fun a s i ds => marked m a s i ds || sharded marked m a s i ds) = verify m := by
      funext a s i ds
      cases hm : marked m a s i ds with
      | false => simpa [hm] using ih a s i ds
      | true => simp [← ih a s i ds, hknown m a s i ds hm]
    intro a s i ds
    change layer m a s i ds _ = layer m a s i ds (verify m)
    rw [hf]

end W9061584.Search
end

section
namespace W9061584.Search.Cuts
open W9061584.Search
structure Job where
  remaining : ℕ
  a : ℕ
  s : ℕ
  i : ℕ
  ds : List ℕ
deriving DecidableEq

/-- Every jump is authenticated against the complete state after constant-time lookup. -/
def count : ℕ := 300
def jump (a : ℕ) : ℕ :=
  if 246409317 < a then 0 else
  (0x4980000000000000000000000000000000000000000004b000910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a90000000000000000000000000000000000000000000003f000000000000000000000000000000000000000006200000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6000000000000000000000000000000000000000029c0000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c000000000000000000000000000000000000006180000000000000000000000000000000000000000e20000000000000000000000000000000000000000000000000000000000000000000000000000000fc870000100000000000000000000002880000000000000000000000000020e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000560000000000000000000000000000000478209400000000000000000000000000000000002f00000000000000de0000000fa0043800000000000009f0000000000000000000000000000000000000000000000000000009480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000002120000000000000000000000000000000000dc0000001da000000000000000000000000000000000000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000000000000000000000000000b20000000000000000000000000000000000000000000000000000000000000000000000000000000006780000000000000000000000000000000e7000000000000000000003dc00000000000000000000000000000001880000000000000004280000900000000000000000000000000000044800001500000000000000000000000000000000000780000000000000000000000007880000000000000002c8000000000000000000000000000000000000000000000000000000000000000006a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8000000000008b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000c80000000000000000000000000000000000000000000000000000000000000000000000000000000008e0000000000000000000000065000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000498000000000000000000016600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000000000000000000000000000001ec00000000000000000000000000000000000000000000000000000000000000000000d80000000000000000000001240000000000000000000000000006f0000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000021e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9180000000000070000000000000000000000000000000014c00000000000002e800005e80184002e00000000000000000000000000000000000000000000000000000035400000000000000000000000000000000000000000040c00000000000000000000000000000004600000000000000000000000760000000000000000000000000002c00000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8000000000009e000000000000000000bc0000000000000000000000000000000000000025400000000000000000000000000000000036c00000018400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0000000000000000000000000000000000000000000000000000000011400000000000003980000000000000000d00000000000000000000000005c00000000000000000000000000000000000000000000000000000000146000000000000000000000000000004d000000074000000000000000000000000000000011a000000000000000000000001a00001540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111049c0000000000000000000000000000000000000000000000074800000000000000000000000000000000000000180000000000000000000000000000069800000000000000000000000000000000000000000000000000000000da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000002420000000010600000000000000000000000000000000000000000000000284000000000000000000000000002320000000000000000000000000000000000000000000000000000000000000000000000000000001dc0000000000000000000000000003f000000000000000000000000000000000000003f400000042800000000000000000000000000000000037c0000000000000000000000000000000000000000000000000000000000000000000000000000001dc0000000000000058000000000000000001d40000000000000248000000000000000000015e00000000000000000000000000000000000000000000013003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b800000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e400003cb980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000000000000000000009800000000000000000000000000000000e00000000014a000000000000500000f900000009700000000000000000000000000000000000000000000000001940000000000000000000000000000000000006c00000000000000000000000000000000000000000000000000010d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004140000708000000000000000000000000000000000000000000000000000000000000000000000000000000758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b086007b000d0000000001203e0010c8a000000000000000000002ac0078002dc00000000000c100000000000000000065800000000000000000000000000000000000000000000000000000000000000001b4000000000005dc8c000000370ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c000000001b000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000028000000000000004c00000000000000000000003940000000000000000000000000000000000000000004a800000000000000000000000b800000000000000000000000000000120000000000000000000000000000000000000000078000000000000000000000000000010b0000000002980000007d0000000000022200000000000000000000000000000000000000000000000000000000003ec000000000000000000000000000000033800000000000000000000000000000000000001fc000000000000000000000045000000000000000000000000000000000000000000000000ff000000000000000113000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000000000000000000000000000090004e800000000000000000000000000001d4000000000000000000000020400000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000324000000000000000000003200000000000001000000000000000000001d2000000006c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f00000000000000003f8000000000000000000000000000000000003cc0000000000000000022c000000000b100000000000000000000000000000000000000000000016800000000000000000000000000000000000001ea00000000000000000000000000000000000000000000000001a4000000001a8000000000000000000000000000000000000000000000005f80000000000000000004400000000000000400000000000000000000000000000000000000000520000000000000000000000000000000000f400000000000000000000000000000000680000000000000000000000000000000000000000000bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024800000000000000000000000000000000000000b500000000000000000000000000000000000000208000000000000000000000000000000000000000000134000000000000000000000000000000000000000028800c066000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000001ae720000150000000000000000000000000000000000000000000000000000000000000000000000000000000256000000000000000000000017c000000000000000000000000000004a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a0000000000000000000000000000000000000000000000094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0000000000000000264000000000000000000000000000000000000012200000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000030f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000000000000000000000000000000000000004200000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000001d0000000000000000000000000430c800000000000000000000000000000000000000000000000000019c00000000000280018800000000000000000000000000000000000000000000000000000000448000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000001d800000000000000000000000000000000000000000018c00000dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052009280000000000000000000000000000000000000000230000000000000000000000000000000000000000000000038c000000000000000000000000000000000000000000000000019800005a000000000000000000000000000000000000000000000000000000000000000000008e0000000000000000000000000000000000000000000000000000000000334000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c4b00000000000154000000000005c800000000000000000000d6000000000000000000000000000d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b000000000000000000002360000000000000000000000000000000270000000000000000000000000000000000000000000000000000000000080c540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8000000000000000000000002000000000001e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a800000000000f800000000000001360000000000000000000000000000000001300062800000000000e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000470007400000000000000000000000000000001744a00018000000000000000000000000100000000000000063000000000000003200000000000000000000000000000000000000000000000000000000000000400000000000000000000180000000000000000000000000000000000000000000000000000002b400000000000000000000006e80000000000000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000003bc00000000000008e80000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001180012c00000000000000000000000000000000000000005029000000000000000022000000f80000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000001170000000000000000000000000000000000000000000000000000000000000f0000000000000000000000002a00000000000000000000000000000000024e00000000000000000000000000000000000000000000000000000000 >>> (9 * (a % 5933))) % 512
def row (j : ℕ) : Job :=
  let z := 0x400004131cf2f0000eafe86500000000000400004151a0400000d2e17a7000000000004000041219e240000d252581000004000000400050b146b94000a87b73b004000000004004050b124f8000096dbe85004000000004004050e11a76bc0091644f9004000000004004040f11940000090b395b00000000000400004121107600008b56a89004000000004004050f1037d0000852579f004000000004004040e101d000008462f0700400000000400405150fa071c007ebfe05000000000004004050d0efc5e0007b513ab00400000000400405140f34530007b46e4b004000000004004050e0eddd400079d095b000004000004004050b0ea60000077a594f00400000000400405130e5c158007454ed7000004000004004040f0e100000072c3651004000000004000050e0deff6c0071f4ad1000004000004004050a0dbba00006fed7ad000004000004004040e0ce40000068ff055004000000004004050c0cd6da00068d13f500000000000400005130cc23100068038b3000000000004004050d0c9ea00006751e5100400000000400405110cab9a8006670fef000000000004000050f0c65e800064bc069000000000004000040e0c15c00006238e3f004000000004000050c0c096c600620e11f00000000000400405110c021000061e93f9000000000004000050d0bd4b600060a773300000000000400005120ba1ff8005eb2fcd000000000004004050f0b685c0005d17db7400004000000404450b0b561c0005c0b4eb000000000004000050e0b265f0005a60f33004000000004004050b0a01b800053205b7004000000004000050b0a22e2000522776d000000000004004050f099b400004dff3b5000000000004000050d0976f80004ca81d9000000000004000040b08ca0000046cfb63000000000004000050c08a2fa000467f9bb000004000004004050a07f968000423e2e9000004000004004050b08016000041ed865000000000004000040b07b0c00003ee502d000000000004004050c0793560003db2013000004000004004050a07814a0003daca6f000000000004004050c079ae80003d66e27000000000004000051606f9f0000388b57900000000000400005150673fe000343ff2f000000000004004050b06612000033b0d09000000000004000040b06270000031e1c47000000000004000051305ee0c0002ff48e5000000000004000051205681a0002ba929b400004000000404450e0527240002a8edcd0040000000040040515052a760002a3ff57004000000004000050f0506b80002984cdf00400000000400405140506b80002917a19004000000004004050e04ea20000289adc9004000000004004051304bf3c00026c6f9d004000000004000050e049b7e00025fc39b000004000000004050b047f4000025240050000000000040040509046e15000250257f004000000004004050c043e9000022f06a700400000000400405110430440002225aa5004000000004000050c03faa700020af5b5000000000004000051503dc980001f6863f000000000004000051203d7958001f53129400004000000404450b03bf600001eae6f9000000000004000050e03af980001e205110000000000040000513038c700001cd3895400004000000404450a03836a0001cb3b2b004000000004000050b0359d00001b627cf004000000004004050f0359d00001b33b31000000000004000050c032eec00019ec2df004000000004004050e03125400018e30b5400004000000404450902cf8800016c37c1000004000000000050b02aa8000015f9d77000000000004000050b02ae4000015b80ad000004000000400060901eb6f800104e02f0000000000040040608015ca20000bd2c670400000000040044607015ce5d000bb49c7000000000004000050b0154500000b2e4530040000000040040608015471c000aff1cd00000400000040006090147630000ac86330040040004044044708011960d000990a5f004000000004004050b011b98000093c7bf004000000004000060e011821200092b3a100000400000040006080110d280008e851f000000000004004060800fa320000877197404004000404404460a00f03c000080b63b004000000004000060c00f1ee10007e3b4f000004000004004050b00e2e0000075347d000004000004004050a00d4b200006da4b7004000000004000060b00cbbb000069c2fd404004000404404460900c03000006614f1004000000004000060a00beff500062f037000000000004004060c00b69400005f12eb000004000004004060a00afc800005e413f000000000004004060800a82a00005aab3f004004000004004060a00a8d3b0005a9333404004000404404460900a35ca00056f565004004000404404460b009c400000533b8940400400040440447060097144000525e0d000000000004004060b0099c000004fa811440000000444004470600899db0004e6a2f004004000404404460a00927c00004ddcdb400004000000404460b00911b00004d82c9400004000000404460a008809500048829b004004000404404470800856c4000487e2d004004000004004060900870fc00047d5d90040040004044044706008726700047a51f40400400040440447050081bee0004560d500000000000400405110085980000454059004000000004004050e0080e800004454194040040004044044707007aeb800043826d004000000004004060e0076eea0003edf45000000000004004051b0079e000003e14fb004004000404404460900753000003dc0d1000000000004000050b00708000003ba1714040040004044044708006af040003b579d000000000004004051100708000003a057b000000000004004060c006f54000039838b4000040000004044609006cd44000398211004004000404404470800676e34003862230000000000040000512006cfc0000381e37000000000004004050f006ae00000372a95004000000004000060b006507c000367203000004000004004050e006720000036310b004000000004004060c0066b6d00036196b000000000004004060d0064f5000035538f000004000004004060a006010800033efb50040040004044044708005d048000330375004000000004004050b005dc000003142950000000000040000513005fa0000030e29b000000000004004060b005dc00000302ff10000000000040040516005dc000002f9dc34000040000004044608005ab0e0002f81b5000000000004004050f005a0000002e386f404004000404404460a00550f00002e14ff004000000004004060b00567f00002d5391000000000004004060a0057e400002d1413000000000004000051200573000002c81e500000000000400405150056b800002bfff5404004000404404460a00500dc0002ae769004000000004004060a00511710002a66f34040040004044044705004ea340002a392d0040040004044044707004af3800028d6cd0000000000040040513004fb00000286227000000000004004060f004cda00002841ab4040040004044044708004814800027f1ef40400400040440447060049458000277a55000004000004004050b004b00000027117f00000000000400405120048a8000024c459000004000004004050a0046500000248c3d000000000004004050c00474000002462e500000000000400405110046500000238fbf000000000004004050b0041a0000022b351000000000004000050c0042cc00002209ef404004000404404460900400b00002206fb00400000000400406090040df400021a119000000000004004060c003cd740001fb0f900000000000400406090038b440001f2a65000000000004004060b003a2f00001e7c5f0000000000040040608003809a0001e3915004004000004004060a0037cf80001e3111404004000404404460900360100001cfc77000000000004000050b00384000001c84dd000000000004004050f00384000001c542340400400040440447080032d588001c1c07004000000004004060800360f60001bc7dd000000000004000050c00357000001aff0d000000000004004060a00330900001aadd7000000000004004060b00333c00001a8d5b400004000000404460b002ff8000019d6430000000000040040509003138000019bed9000000000004004060a003008400018d6d1400004000000404460a002cf88000182b890000040000004000708002c6f0000182a0f0040040000040040609002ca6000017f1f30040040004044044706002cad800017e1b5000000000004000050b002d000000169e5740400400040440447070028f5f8001680cf004000000004004060e002751000014f517000000000004004060900266d000013b33340000400000040446090023fa0000132b5b0040040004044044708002231200012cb61004000000004004060c0021f48000120879004004000004004070500223bc00011fca94400000004440044706001f0dde00117f5d0000000000040040607001f7ac0001106b50000000000040040608002005800010461f4000040000004044608001dfb00000fd5e7004000000004004060b001c9800000f1bdb0400000000040044609001b4680000ee7c1444044440444404480500186a98000ece3b004000000004004060a001ace80000e22514040040004044044708001806a0000d50a5404004000404404470600186a98000d28c7000000000004004060800165300000b73b7444044440444404480400140500000b723d000004000000400060900155400000b57a9004000000004004060900157200000b35b30040040004044044705001483e0000ae189004004000004004070600134247000a3c29000000000004004070600116e800009f4dd00400400040440447090011b9800009c02100400000000400406080011df000009429f00000000000400406070011fd0000092aff4440444404444044804000f8eac0008e7134400000004440044706000edaf800086cbb000000000004000060c000fdd400008375d0040040004044044708000ec54000080e054040040004044044705000e6a600007b56d0000040000004000707000da420000780450000000000040040706000c8280000720ed4440444404444044804000bf7c00006ec9d000000000004000060b000d5c000006e2474440444404444044804000acfe800064e9f0040040000040040705000b685c0005fee30040040000040040707000aae380005d58b404004000404404470900099c0000055f6b404004000404404460b000974000005188b444044440444404480400088f290004e7d10000000000040040706000868800004c5a5404004000404404460a0008dcc00004c46104404044000400447070007ef7a0004a4bd404004000404404470900082b08000493a740400400040440447080008020000047037004004000404404470a000753000004191944404444044440448050006a810000409b34040040004044044705000726000003d6a744404444044440448040006abd00003d0bf4040040004044044609000717000003c7e3004004000004004070600065dd80003696300400400040440447090005dc000003400b40400400040440447080005a0a800031f8f444044440444404480400052be90002f7b100400400040440447080004e2000002af5740400400040440447050004ce00000291cf4040040004044044707000488d800028017444044440444404480400039aa000021a35000004000004004060b0003c00000020e654040040004044044709000333c00001ca79404004000404404460b000320000001b2d944404444044440448040002da500001a29b00000000000400407060002cd4800019737404004000404404460a0002ee00000196cb00400400040440447050002ee0000018def044040440004004470700029f9000018c3f40400400040440447090002b3400001868d40400400040440447080002ab2000017abd40400400040440447060002b3f80001764f004004000004004070900028698000164974440444404444044805000237d9000158914440444404444044804000238c000014595404004000404404460900025800000142a1000000000004004060c00023a0000012c7b000000000004004060800020d0000011e8f40400400040440447080001dc4000010a8544404444044440448040001b5a80000fd3b000000000004004060b0001e0000000fbc1000000000004004060a0001c2000000eb834040040004044044705000199e00000db45404004000404404470700017fc00000d55d0000000000040040706000157200000c4110000000000040040609000168000000bac94440444404444044804000133880000b3674400000004440044706000122f00000a5e7000000000004004060800012c0000009a4d004004000004004070a00010b30000095df44404444044440448050000e4c000008c6144404444044440448040000f35d00008b8900000400000040007080000e38000007e3f40400400040440447060000e4c000007cc500400400000400407090000d5c0000076dd44404444044440448060000b36000006f0f44404444044440448040000bd1000006c874440444404444044805000099c000005df944404444044440448040000668000003bcd004004000004004070500006ae0000038d9404004000404404470900005ac0000032f144404444044440448040000510c00002e83404004000404404470800004ba000002a15444044440444404480600003bc600002505444044440444404480400003e800000242d44404444044440448050000333c00001f53404004000404404470a0000258000001569444044440444404480400002228000013ef404004000404404470900001e00000010fb444044440444404480400001af100000f81000000000004004070600001a4000000f1540400400040440447080000190000000e074440444404444044805000014c800000cc344404444044440448050000111000000a71404004000404404470500000f000000081f444044440444404480400000b60000006a54440444404444044804000008e80000052b44404444044440448060000069e0000041d4440444404444044804000003c8000002374440444404444044806000002300000015f4440444404444044805000001e000000129444044440444404480400000140000000bd >>> (140*j)
  ⟨(z >>> 72)%16, z%4294967296, (z >>> 32)%4294967296,
    (z >>> 64)%256, goals.filter fun d => (z >>> 76).testBit d⟩

def marked (m a s i : ℕ) (ds : List ℕ) : Bool :=
  let j := jump a
  if 0<j ∧ j≤count then decide (row (j-1) = ⟨m,a,s,i,ds⟩) else false

def stage (j : ℕ) : Bool :=
  let r := row j
  sharded marked r.remaining r.a r.s r.i r.ds

theorem marked_ok_of_certificates (allStages : ∀ j, j<count → stage j=true)
    (m a s i : ℕ) (ds : List ℕ) (h : marked m a s i ds=true) :
    sharded marked m a s i ds=true := by
  by_cases hj : 0<jump a ∧ jump a≤count
  · have he : row (jump a-1) = ⟨m,a,s,i,ds⟩ := by
      simpa [marked,hj] using h
    have hst := allStages (jump a-1) (by omega)
    unfold stage at hst
    rw [he] at hst
    exact hst
  · simp [marked,hj] at h

end W9061584.Search.Cuts
end

section
namespace W9061584.Search.Cuts




set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage0 : stage 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage1 : stage 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage2 : stage 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage3 : stage 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage4 : stage 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage5 : stage 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage6 : stage 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage7 : stage 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage8 : stage 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage9 : stage 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage10 : stage 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage11 : stage 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage12 : stage 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage13 : stage 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage14 : stage 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage15 : stage 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage16 : stage 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage17 : stage 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage18 : stage 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage19 : stage 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage20 : stage 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage21 : stage 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage22 : stage 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage23 : stage 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage24 : stage 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage25 : stage 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage26 : stage 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage27 : stage 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage28 : stage 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage29 : stage 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage30 : stage 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage31 : stage 31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage32 : stage 32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage33 : stage 33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage34 : stage 34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage35 : stage 35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage36 : stage 36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage37 : stage 37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage38 : stage 38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage39 : stage 39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage40 : stage 40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage41 : stage 41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage42 : stage 42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage43 : stage 43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage44 : stage 44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage45 : stage 45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage46 : stage 46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage47 : stage 47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage48 : stage 48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage49 : stage 49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage50 : stage 50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage51 : stage 51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage52 : stage 52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage53 : stage 53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage54 : stage 54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage55 : stage 55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage56 : stage 56 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage57 : stage 57 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage58 : stage 58 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage59 : stage 59 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage60 : stage 60 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage61 : stage 61 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage62 : stage 62 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage63 : stage 63 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage64 : stage 64 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage65 : stage 65 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage66 : stage 66 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage67 : stage 67 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage68 : stage 68 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage69 : stage 69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage70 : stage 70 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage71 : stage 71 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage72 : stage 72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage73 : stage 73 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage74 : stage 74 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage75 : stage 75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage76 : stage 76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage77 : stage 77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage78 : stage 78 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage79 : stage 79 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage80 : stage 80 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage81 : stage 81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage82 : stage 82 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage83 : stage 83 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage84 : stage 84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage85 : stage 85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage86 : stage 86 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage87 : stage 87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage88 : stage 88 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage89 : stage 89 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage90 : stage 90 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage91 : stage 91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage92 : stage 92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage93 : stage 93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage94 : stage 94 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage95 : stage 95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage96 : stage 96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage97 : stage 97 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage98 : stage 98 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage99 : stage 99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage100 : stage 100 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage101 : stage 101 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage102 : stage 102 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage103 : stage 103 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage104 : stage 104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage105 : stage 105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage106 : stage 106 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage107 : stage 107 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage108 : stage 108 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage109 : stage 109 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage110 : stage 110 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage111 : stage 111 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage112 : stage 112 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage113 : stage 113 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage114 : stage 114 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage115 : stage 115 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage116 : stage 116 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage117 : stage 117 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage118 : stage 118 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage119 : stage 119 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage120 : stage 120 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage121 : stage 121 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage122 : stage 122 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage123 : stage 123 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage124 : stage 124 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage125 : stage 125 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage126 : stage 126 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage127 : stage 127 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage128 : stage 128 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage129 : stage 129 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage130 : stage 130 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage131 : stage 131 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage132 : stage 132 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage133 : stage 133 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage134 : stage 134 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage135 : stage 135 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage136 : stage 136 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage137 : stage 137 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage138 : stage 138 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage139 : stage 139 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage140 : stage 140 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage141 : stage 141 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage142 : stage 142 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage143 : stage 143 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage144 : stage 144 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage145 : stage 145 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage146 : stage 146 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage147 : stage 147 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage148 : stage 148 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage149 : stage 149 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage150 : stage 150 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage151 : stage 151 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage152 : stage 152 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage153 : stage 153 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage154 : stage 154 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage155 : stage 155 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage156 : stage 156 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage157 : stage 157 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage158 : stage 158 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage159 : stage 159 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage160 : stage 160 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage161 : stage 161 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage162 : stage 162 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage163 : stage 163 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage164 : stage 164 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage165 : stage 165 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage166 : stage 166 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage167 : stage 167 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage168 : stage 168 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage169 : stage 169 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage170 : stage 170 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage171 : stage 171 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage172 : stage 172 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage173 : stage 173 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage174 : stage 174 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage175 : stage 175 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage176 : stage 176 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage177 : stage 177 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage178 : stage 178 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage179 : stage 179 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage180 : stage 180 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage181 : stage 181 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage182 : stage 182 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage183 : stage 183 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage184 : stage 184 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage185 : stage 185 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage186 : stage 186 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage187 : stage 187 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage188 : stage 188 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage189 : stage 189 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage190 : stage 190 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage191 : stage 191 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage192 : stage 192 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage193 : stage 193 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage194 : stage 194 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage195 : stage 195 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage196 : stage 196 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage197 : stage 197 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage198 : stage 198 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage199 : stage 199 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage200 : stage 200 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage201 : stage 201 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage202 : stage 202 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage203 : stage 203 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage204 : stage 204 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage205 : stage 205 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage206 : stage 206 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage207 : stage 207 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage208 : stage 208 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage209 : stage 209 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage210 : stage 210 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage211 : stage 211 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage212 : stage 212 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage213 : stage 213 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage214 : stage 214 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage215 : stage 215 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage216 : stage 216 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage217 : stage 217 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage218 : stage 218 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage219 : stage 219 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage220 : stage 220 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage221 : stage 221 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage222 : stage 222 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage223 : stage 223 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage224 : stage 224 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage225 : stage 225 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage226 : stage 226 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage227 : stage 227 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage228 : stage 228 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage229 : stage 229 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage230 : stage 230 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage231 : stage 231 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage232 : stage 232 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage233 : stage 233 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage234 : stage 234 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage235 : stage 235 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage236 : stage 236 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage237 : stage 237 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage238 : stage 238 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage239 : stage 239 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage240 : stage 240 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage241 : stage 241 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage242 : stage 242 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage243 : stage 243 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage244 : stage 244 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage245 : stage 245 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage246 : stage 246 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage247 : stage 247 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage248 : stage 248 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage249 : stage 249 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage250 : stage 250 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage251 : stage 251 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage252 : stage 252 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage253 : stage 253 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage254 : stage 254 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage255 : stage 255 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage256 : stage 256 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage257 : stage 257 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage258 : stage 258 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage259 : stage 259 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage260 : stage 260 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage261 : stage 261 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage262 : stage 262 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage263 : stage 263 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage264 : stage 264 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage265 : stage 265 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage266 : stage 266 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage267 : stage 267 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage268 : stage 268 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage269 : stage 269 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage270 : stage 270 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage271 : stage 271 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage272 : stage 272 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage273 : stage 273 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage274 : stage 274 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage275 : stage 275 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage276 : stage 276 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage277 : stage 277 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage278 : stage 278 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage279 : stage 279 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage280 : stage 280 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage281 : stage 281 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage282 : stage 282 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage283 : stage 283 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage284 : stage 284 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage285 : stage 285 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage286 : stage 286 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage287 : stage 287 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage288 : stage 288 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage289 : stage 289 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage290 : stage 290 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage291 : stage 291 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage292 : stage 292 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage293 : stage 293 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage294 : stage 294 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage295 : stage 295 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage296 : stage 296 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage297 : stage 297 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage298 : stage 298 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem stage299 : stage 299 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem allStages : ∀ j, j<count → stage j=true
  | 0, _ => stage0
  | 1, _ => stage1
  | 2, _ => stage2
  | 3, _ => stage3
  | 4, _ => stage4
  | 5, _ => stage5
  | 6, _ => stage6
  | 7, _ => stage7
  | 8, _ => stage8
  | 9, _ => stage9
  | 10, _ => stage10
  | 11, _ => stage11
  | 12, _ => stage12
  | 13, _ => stage13
  | 14, _ => stage14
  | 15, _ => stage15
  | 16, _ => stage16
  | 17, _ => stage17
  | 18, _ => stage18
  | 19, _ => stage19
  | 20, _ => stage20
  | 21, _ => stage21
  | 22, _ => stage22
  | 23, _ => stage23
  | 24, _ => stage24
  | 25, _ => stage25
  | 26, _ => stage26
  | 27, _ => stage27
  | 28, _ => stage28
  | 29, _ => stage29
  | 30, _ => stage30
  | 31, _ => stage31
  | 32, _ => stage32
  | 33, _ => stage33
  | 34, _ => stage34
  | 35, _ => stage35
  | 36, _ => stage36
  | 37, _ => stage37
  | 38, _ => stage38
  | 39, _ => stage39
  | 40, _ => stage40
  | 41, _ => stage41
  | 42, _ => stage42
  | 43, _ => stage43
  | 44, _ => stage44
  | 45, _ => stage45
  | 46, _ => stage46
  | 47, _ => stage47
  | 48, _ => stage48
  | 49, _ => stage49
  | 50, _ => stage50
  | 51, _ => stage51
  | 52, _ => stage52
  | 53, _ => stage53
  | 54, _ => stage54
  | 55, _ => stage55
  | 56, _ => stage56
  | 57, _ => stage57
  | 58, _ => stage58
  | 59, _ => stage59
  | 60, _ => stage60
  | 61, _ => stage61
  | 62, _ => stage62
  | 63, _ => stage63
  | 64, _ => stage64
  | 65, _ => stage65
  | 66, _ => stage66
  | 67, _ => stage67
  | 68, _ => stage68
  | 69, _ => stage69
  | 70, _ => stage70
  | 71, _ => stage71
  | 72, _ => stage72
  | 73, _ => stage73
  | 74, _ => stage74
  | 75, _ => stage75
  | 76, _ => stage76
  | 77, _ => stage77
  | 78, _ => stage78
  | 79, _ => stage79
  | 80, _ => stage80
  | 81, _ => stage81
  | 82, _ => stage82
  | 83, _ => stage83
  | 84, _ => stage84
  | 85, _ => stage85
  | 86, _ => stage86
  | 87, _ => stage87
  | 88, _ => stage88
  | 89, _ => stage89
  | 90, _ => stage90
  | 91, _ => stage91
  | 92, _ => stage92
  | 93, _ => stage93
  | 94, _ => stage94
  | 95, _ => stage95
  | 96, _ => stage96
  | 97, _ => stage97
  | 98, _ => stage98
  | 99, _ => stage99
  | 100, _ => stage100
  | 101, _ => stage101
  | 102, _ => stage102
  | 103, _ => stage103
  | 104, _ => stage104
  | 105, _ => stage105
  | 106, _ => stage106
  | 107, _ => stage107
  | 108, _ => stage108
  | 109, _ => stage109
  | 110, _ => stage110
  | 111, _ => stage111
  | 112, _ => stage112
  | 113, _ => stage113
  | 114, _ => stage114
  | 115, _ => stage115
  | 116, _ => stage116
  | 117, _ => stage117
  | 118, _ => stage118
  | 119, _ => stage119
  | 120, _ => stage120
  | 121, _ => stage121
  | 122, _ => stage122
  | 123, _ => stage123
  | 124, _ => stage124
  | 125, _ => stage125
  | 126, _ => stage126
  | 127, _ => stage127
  | 128, _ => stage128
  | 129, _ => stage129
  | 130, _ => stage130
  | 131, _ => stage131
  | 132, _ => stage132
  | 133, _ => stage133
  | 134, _ => stage134
  | 135, _ => stage135
  | 136, _ => stage136
  | 137, _ => stage137
  | 138, _ => stage138
  | 139, _ => stage139
  | 140, _ => stage140
  | 141, _ => stage141
  | 142, _ => stage142
  | 143, _ => stage143
  | 144, _ => stage144
  | 145, _ => stage145
  | 146, _ => stage146
  | 147, _ => stage147
  | 148, _ => stage148
  | 149, _ => stage149
  | 150, _ => stage150
  | 151, _ => stage151
  | 152, _ => stage152
  | 153, _ => stage153
  | 154, _ => stage154
  | 155, _ => stage155
  | 156, _ => stage156
  | 157, _ => stage157
  | 158, _ => stage158
  | 159, _ => stage159
  | 160, _ => stage160
  | 161, _ => stage161
  | 162, _ => stage162
  | 163, _ => stage163
  | 164, _ => stage164
  | 165, _ => stage165
  | 166, _ => stage166
  | 167, _ => stage167
  | 168, _ => stage168
  | 169, _ => stage169
  | 170, _ => stage170
  | 171, _ => stage171
  | 172, _ => stage172
  | 173, _ => stage173
  | 174, _ => stage174
  | 175, _ => stage175
  | 176, _ => stage176
  | 177, _ => stage177
  | 178, _ => stage178
  | 179, _ => stage179
  | 180, _ => stage180
  | 181, _ => stage181
  | 182, _ => stage182
  | 183, _ => stage183
  | 184, _ => stage184
  | 185, _ => stage185
  | 186, _ => stage186
  | 187, _ => stage187
  | 188, _ => stage188
  | 189, _ => stage189
  | 190, _ => stage190
  | 191, _ => stage191
  | 192, _ => stage192
  | 193, _ => stage193
  | 194, _ => stage194
  | 195, _ => stage195
  | 196, _ => stage196
  | 197, _ => stage197
  | 198, _ => stage198
  | 199, _ => stage199
  | 200, _ => stage200
  | 201, _ => stage201
  | 202, _ => stage202
  | 203, _ => stage203
  | 204, _ => stage204
  | 205, _ => stage205
  | 206, _ => stage206
  | 207, _ => stage207
  | 208, _ => stage208
  | 209, _ => stage209
  | 210, _ => stage210
  | 211, _ => stage211
  | 212, _ => stage212
  | 213, _ => stage213
  | 214, _ => stage214
  | 215, _ => stage215
  | 216, _ => stage216
  | 217, _ => stage217
  | 218, _ => stage218
  | 219, _ => stage219
  | 220, _ => stage220
  | 221, _ => stage221
  | 222, _ => stage222
  | 223, _ => stage223
  | 224, _ => stage224
  | 225, _ => stage225
  | 226, _ => stage226
  | 227, _ => stage227
  | 228, _ => stage228
  | 229, _ => stage229
  | 230, _ => stage230
  | 231, _ => stage231
  | 232, _ => stage232
  | 233, _ => stage233
  | 234, _ => stage234
  | 235, _ => stage235
  | 236, _ => stage236
  | 237, _ => stage237
  | 238, _ => stage238
  | 239, _ => stage239
  | 240, _ => stage240
  | 241, _ => stage241
  | 242, _ => stage242
  | 243, _ => stage243
  | 244, _ => stage244
  | 245, _ => stage245
  | 246, _ => stage246
  | 247, _ => stage247
  | 248, _ => stage248
  | 249, _ => stage249
  | 250, _ => stage250
  | 251, _ => stage251
  | 252, _ => stage252
  | 253, _ => stage253
  | 254, _ => stage254
  | 255, _ => stage255
  | 256, _ => stage256
  | 257, _ => stage257
  | 258, _ => stage258
  | 259, _ => stage259
  | 260, _ => stage260
  | 261, _ => stage261
  | 262, _ => stage262
  | 263, _ => stage263
  | 264, _ => stage264
  | 265, _ => stage265
  | 266, _ => stage266
  | 267, _ => stage267
  | 268, _ => stage268
  | 269, _ => stage269
  | 270, _ => stage270
  | 271, _ => stage271
  | 272, _ => stage272
  | 273, _ => stage273
  | 274, _ => stage274
  | 275, _ => stage275
  | 276, _ => stage276
  | 277, _ => stage277
  | 278, _ => stage278
  | 279, _ => stage279
  | 280, _ => stage280
  | 281, _ => stage281
  | 282, _ => stage282
  | 283, _ => stage283
  | 284, _ => stage284
  | 285, _ => stage285
  | 286, _ => stage286
  | 287, _ => stage287
  | 288, _ => stage288
  | 289, _ => stage289
  | 290, _ => stage290
  | 291, _ => stage291
  | 292, _ => stage292
  | 293, _ => stage293
  | 294, _ => stage294
  | 295, _ => stage295
  | 296, _ => stage296
  | 297, _ => stage297
  | 298, _ => stage298
  | 299, _ => stage299
  | j+300, h => by change j+300 < 300 at h; omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem cut_eq (m a s i : ℕ) (ds : List ℕ) :
    sharded marked m a s i ds = verify m a s i ds :=
  sharded_eq marked (marked_ok_of_certificates allStages) m a s i ds

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
def rootStage (e : ℕ) : Bool :=
  let a := 3^e
  sharded marked 9 a ((3*a-1)/2) 3 goals

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root3 : rootStage 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root4 : rootStage 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root5 : rootStage 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root6 : rootStage 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root7 : rootStage 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root8 : rootStage 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root9 : rootStage 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root10 : rootStage 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root11 : rootStage 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root12 : rootStage 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root13 : rootStage 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root14 : rootStage 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root15 : rootStage 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root16 : rootStage 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root17 : rootStage 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root18 : rootStage 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root19 : rootStage 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root20 : rootStage 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root21 : rootStage 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root22 : rootStage 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root23 : rootStage 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root24 : rootStage 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root25 : rootStage 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root26 : rootStage 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root27 : rootStage 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root28 : rootStage 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root29 : rootStage 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root30 : rootStage 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root31 : rootStage 31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root32 : rootStage 32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root33 : rootStage 33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root34 : rootStage 34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root35 : rootStage 35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root36 : rootStage 36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root37 : rootStage 37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root38 : rootStage 38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root39 : rootStage 39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root40 : rootStage 40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root41 : rootStage 41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root42 : rootStage 42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root43 : rootStage 43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
private theorem root44 : rootStage 44 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem exhaustion {e : ℕ} (he : 3 ≤ e) (hu : e ≤ 44) : checkExponent e = true := by
  have hroot : rootStage e = true := by
    interval_cases e
    · exact root3
    · exact root4
    · exact root5
    · exact root6
    · exact root7
    · exact root8
    · exact root9
    · exact root10
    · exact root11
    · exact root12
    · exact root13
    · exact root14
    · exact root15
    · exact root16
    · exact root17
    · exact root18
    · exact root19
    · exact root20
    · exact root21
    · exact root22
    · exact root23
    · exact root24
    · exact root25
    · exact root26
    · exact root27
    · exact root28
    · exact root29
    · exact root30
    · exact root31
    · exact root32
    · exact root33
    · exact root34
    · exact root35
    · exact root36
    · exact root37
    · exact root38
    · exact root39
    · exact root40
    · exact root41
    · exact root42
    · exact root43
    · exact root44
  simpa only [rootStage, checkExponent, cut_eq] using hroot

end W9061584.Search.Cuts
end

open W9061584.Search in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro n bound odd abundant primitive card exp noFive excess
  exact canonical_case (fun _ hp _ before pos => primeAt_barrier hp before pos)
    (@branch_hit) (fun _ lo hi => Cuts.exhaustion lo hi)
    ⟨bound,abundant,primitive⟩ odd card exp noFive excess
