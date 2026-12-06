import Mathlib

/-!
# Exact prime counts through 710000

This prefix of the accepted wheel sieve in upstream PR #125387 uses its original
wheel words, offset encoding and correctness proofs. That submission credits
VestigeClub (#30900), Physbuzz (#9315), Daniel Veljjanoski, rleshner and Genbox.
The shortened range covers every lookup for the four A247824 forward slopes.
-/

namespace MSLReuse_ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private def eligibleDivisors : List Nat :=
  (List.range 3201).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
  1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
  1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
  1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
  1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
  2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
  2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
  2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
  2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
  2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 3201 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 3201) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 10240000) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 3201 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
private def primeMaskCore (lo len : Nat) : Nat := liveMask 1 lo len

private theorem primeMaskCore_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMaskCore lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMaskCore
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

def primeMask (lo len : Nat) : Nat :=
  if lo = 1 then primeMaskCore 2 (len-1) <<< 1 else primeMaskCore lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 1 ≤ lo) (hhi : lo+len ≤ 10240000)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  by_cases h : lo = 1
  · subst lo
    rw [if_pos rfl, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [Nat.not_prime_one]
    | succ i =>
      simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      rw [primeMaskCore_bit (by decide : 2 ≤ 2) (by omega : 2+(len-1) ≤ 10240000)
        (by omega : i < len-1), show 2+i = 1+i.succ by omega]
  · rw [if_neg h]
    exact primeMaskCore_bit (by omega) hhi hi

end MSLReuse_ColtonSieve


/- A small verified population-count table for packed prime flags. -/

namespace ColtonPop

open Finset

def popByte (word : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16

private lemma popByte_checked : ∀ b : Fin 256,
    popByte b.val = ∑ i ∈ range 8, (b.val.testBit i).toNat := by
  decide +kernel

private lemma popByte_eq (word : Nat) :
    popByte word = ∑ i ∈ range 8, (word.testBit i).toNat := by
  have h := popByte_checked ⟨word % 256, Nat.mod_lt _ (by decide)⟩
  have hp : popByte (word%256) = popByte word := by simp [popByte]
  change popByte (word % 256) = ∑ i ∈ range 8, ((word % 256).testBit i).toNat at h
  rw [hp] at h
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.mp hi
  rw [show (256:Nat) = 2^8 by decide, Nat.testBit_mod_two_pow]
  simp [hlt]

def popBytes : Nat → Nat → Nat
  | 0, _ => 0
  | len+1, word => popByte word + popBytes len (word >>> 8)

private lemma popBytes_eq (len word : Nat) :
    popBytes len word = ∑ i ∈ range (8*len), (word.testBit i).toNat := by
  induction len generalizing word with
  | zero => simp [popBytes]
  | succ len ih =>
    rw [popBytes, popByte_eq, ih]
    rw [show 8*(len+1) = 8 + 8*len by omega, sum_range_add]
    simp [Nat.testBit_shiftRight, Nat.add_comm]

/-- Counts the bits strictly below the given index. -/
def popPrefix (word len : Nat) : Nat :=
  popBytes (len/8) word + popByte ((word >>> (8*(len/8))) % (2^(len%8)))

theorem popPrefix_eq (word len : Nat) :
    popPrefix word len = ∑ i ∈ range len, (word.testBit i).toNat := by
  unfold popPrefix
  rw [popBytes_eq, popByte_eq]
  let base := 8*(len/8)
  let tail := len%8
  have hsum : base+tail=len := by
    dsimp [base,tail]
    omega
  conv_rhs => rw [← hsum, sum_range_add]
  apply congrArg (fun x : Nat => (∑ i ∈ range base, (word.testBit i).toNat) + x)
  rw [← sum_filter_add_sum_filter_not (s := range 8) (p := fun i => i < tail)]
  rw [show (range 8).filter (fun i => i < tail) = range tail by
    ext i
    rw [mem_filter, mem_range, mem_range]
    dsimp [tail]
    omega]
  have hz : (∑ i ∈ (range 8).filter (fun i => ¬ i < tail),
      (((word >>> base) % (2 ^ tail)).testBit i).toNat) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_filter.mp hi).2
    simp [Nat.testBit_mod_two_pow, hi']
  rw [hz, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h : i < len % 8 := mem_range.mp hi
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h, base, Nat.add_comm]

end ColtonPop



namespace WheelTableA10425

def index (n : ℕ) : ℕ := 8*(n/30) + ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16

def number (i : ℕ) : ℕ := 30*(i/8) + ((1021784272097 : ℕ) >>> (5*(i%8)))%32

theorem shift_index (q r : ℕ) : index (30*q+r) = 8*q+index r := by
  unfold index
  rw [Nat.mul_add_div (by decide : 0<30),Nat.mul_add_mod]
  omega

theorem shift_number (q j : ℕ) : number (8*q+j) = 30*q+number j := by
  unfold number
  rw [Nat.mul_add_div (by decide : 0<8),Nat.mul_add_mod]
  omega

theorem wheel_step (n : ℕ) :
    (index (n+1) = index n ∧ (2 ∣ n+1 ∨ 3 ∣ n+1 ∨ 5 ∣ n+1)) ∨
    (index (n+1) = index n+1 ∧ number (index n) = n+1) := by
  have tab : ∀ r : Fin 30,
      (index (r.1+1) = index r.1 ∧ (2 ∣ r.1+1 ∨ 3 ∣ r.1+1 ∨ 5 ∣ r.1+1)) ∨
      (index (r.1+1) = index r.1+1 ∧ number (index r.1) = r.1+1) := by decide +kernel
  let q := n/30
  let r := n%30
  have split : n = 30*q+r := (Nat.div_add_mod n 30).symm
  have next : n+1 = 30*q+(r+1) := by omega
  rcases tab ⟨r,Nat.mod_lt _ (by decide)⟩ with ⟨eq,hd⟩ | ⟨eq,hn⟩
  · left
    constructor
    · rw [next,split,shift_index,shift_index,eq]
    · rw [next]
      rcases hd with h|h|h
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 2 ∣ 30) q) h)
      · exact Or.inr (Or.inl (dvd_add (dvd_mul_of_dvd_left (by decide : 3 ∣ 30) q) h))
      · exact Or.inr (Or.inr (dvd_add (dvd_mul_of_dvd_left (by decide : 5 ∣ 30) q) h))
  · change index (r+1) = index r+1 at eq
    change number (index r) = r+1 at hn
    right
    constructor
    · rw [next,split,shift_index,shift_index,eq]
      omega
    · rw [next,split,shift_index,shift_number,hn]

theorem skips_composite {n : ℕ} (large : 5 < n) (d : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n) : ¬ n.Prime := by
  intro h
  rcases d with hd|hd|hd
  all_goals rcases (Nat.dvd_prime h).mp hd with e|e <;> omega

theorem index_bound {n b : ℕ} (h : n ≤ b) : index n < 8*(b/30+2) := by
  have t : ∀ r : Fin 30, ((703383147439395582067753010374709520 : ℕ) >>> (4*r.val))%16 ≤ 8 := by decide +kernel
  have a := t ⟨n%30,Nat.mod_lt _ (by decide)⟩
  change ((703383147439395582067753010374709520 : ℕ) >>> (4*(n%30)))%16 ≤ 8 at a
  have d : n/30 ≤ b/30 := Nat.div_le_div_right h
  unfold index
  omega


private def packet (i : ℕ) : ℕ := (if i < 46 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xe5360ca2f2ae68392e117599e589223849f164000000060e119d9b6d2b6344308218d32405aae522434c0a262c757b01689d1784d8c18ada9c22287ce2405618302abcad593d22770494d45aa5a8614089851b7e355602e1568bf88056a079c742f3ad40648d1c41e22a6502b96248dea735ca8950119f8246c44cbf10b43307a4c570c944ab202cdcdb50238f12cc383dc8219f6264e4c58b42aa71c8b5a4d33f3243e88518d99eb813c26c73811a0e3266581d892d287588f9265aefb72468c83e5081a9654ef17c19b717158214f8cbcc8b37ac18c54bf11453a2b4cb83a13f666e944fd2ef8a154039ff0a3d9554c2ade2dade35656a61e78bd92676aa559dd3bd3d30ce69eeda6eaf31e4fd5f93ddbb67eefdffe else 0xc0ac9a826b8ea04745a05b13c420d3274660c800003caa1aab3e1522a44b5155941180896a816b1474266d7588898f40c0fd888a1336730831c4901c11218e8021d1461b0180d5c788582a4742d9fa08ac312424892d5073110366302a4b01b6614e808d83c6ac476e0092ca50a614a84d62d2a8b9356c319653818c126cd91500ec0f60c2e0615a9d8d2182f54f00931a610461a81828bc61a44c88c2722c760421da13859b2104ac2b029c3d300a508e9861b265682818992787024225d4c8ed84446e5c16cb430300a25c31934e34730e982b129e91006c514dc3dcb142e644e1194e3471a2902ac8f81c5680a1cb59861572ae6c338b14873440319e032c8231e685da127105574a88388099a947a44d060391a67) else (if i < 3 then 0xb5ea99de43851e66c17e55d283d0c0244630d400006ffb7484c511415c0161a8596b4a171c00e2d050c8b409530c0197c9080613a698cd9364b110a844565866253324449301db2f02e6f1008977014780a82150eaae11483817d0c62a472c280308cf9324441912809c930700d06e0bb5812248c845938db21462d1ccc92c1834c29426c92b304002a54cd032bd37e47c008a48aa32e0c518403e1146428903c80a0805a42c4c525021058098e49076a4626448f309c6b2520cf8291bc083730adc5093211c1328a0cb018b1e120a3d629317a25562c022439c28252c20b750b88570ce409c41063206c478c980b50a0560e57012ca8840a61d0780191567e08150c826b36200ad654be00673ca30ca5111855624559 else (if i < 4 then 0xaea8f98a35809d569179525183a4ba244610ac0000a085a952b004238a29c30860982146a41a909532438eb84908c28221601d9188881c45009c16123701604484ac5b842d1522145352a53c102605e80848b24268a1a612c29522ec79b2cb618c242e1ca0180b2f000a50c4409b3230686435c3148061aecd9f8078851140c05b0838296320302808f2981148042391b8914542e144d8ca9445083dddc835014462046a0a352d11286981d9228d5442e88092671216cc88a3421c1634248d2692cf1064001da898452e13c015aa029ca1712421c40b64872222704a9188823548144410652a16061d12c82900406a851a1197b5528e3471023aae20ec48b5c2033c078e91eb4220891108190d51ca1022e8a89109579 else 0xade8897a2a7f9d26917a5291c3b4bd2205d0c00000cef43047663443486d26028088a811e1b0012a5510c8c02022c0ac891af329768430890ae3170184851a5208a1206a1ca2819e99312448f94a163544a8299653818f30800c84c2ac2c522860514324b021ecac44930a9342e04d1800300025c605f3101326344489b0593030404e496acac18010ca0c2543c220472a44ad18459c02a2d9990a4413512ce4bc11c09333800062c820307446154319473a1482016f9b6c2644aa6026910f995300209658580d14c62c8d991c382206c0ee4203a500a45c2ec1c1b220ccd07e91cf0071849c88c30aaf430c54a001148b010c1853c221ac2144a1d1c2680001e821b9016f3606e2e8c05a928c054270445ada2c14a02))) else (if i < 8 then (if i < 6 then 0xa8e7692e207cdca67d6d4e90e368b321c5b0b00000fd1458300a4e80050c95e009b10131a8508b0994855002a48910eb26462401584378051400a1968928a9160a29c448598174e0288dc974060102d140009fa811ca481e5312936166d48418240017e280704258a73380c10941511740005c1450243222442481990c8a34ac18069a41a5152aed22c04239040a65f583b28a342cc109c9ba22404cd08788cbb115a89c0641582a014a717d880e1d122480cb41540212a4f4cf12d1806168b0844aa0a6274e9116480b80032235089a2d9207802074000d0470862cc392a083460e442811ad3b424a48aa826816204c505e00560a24e8c594005f2a50e28daa01c6043284e445529094232cec38ca1c836400401f100 else (if i < 7 then 0xa726d9161979dbc655654e50936cb320c550b0000129c8130c418eb9c218218204627062818a1b02c068d3099728602615b108ce1821a08925594502620674c9520184006ac014582e2412e4a14413303211c248ac1a8b2523081c168930ac6448743c4b7d0413c821851a278231c200599016194288c52a9009a44420906102f01e24a0184541a6165064c071010d1e5528e4c2c02738114494738139111382a4a00b3c08664638c382c12314047c3908ec1225ca988500229b20ea3970c003930646141d817c8907244460c8522841a8a05a12820d006c6c3412250b3300e1d8438a8a5284b57008532344c82daa11110813ae4503502180208849341b60196184788e8858aa046a31781210192342d02a09d0b406c else 0xa6e6d9121d7adc1655664ed0a370ad2045a0a4000156202c18a6c03414144008d2424034614014a79b0a00508ce1a88a1b3572000949802c242484b1061340a8034aa1dd00698851424028808232458c2c1e437011620620e5c32d2b540014869b242a46a4acc2d949851768001003151512a86044c2a2a04060d934cb81160040b96e18e21a056c641181851842aa0cf4116e2a266015130304a120242ca318119a50c4cc8e492989600e8552d9c4243706a130d15606134204eacba4b114aa0412038b032262149d40980d2108f0e842afad04047155c2da8a0148510918121417c4100a8bb014212c0c7812468a43206846022d103602a11d10e63867820d1ec1711645284020919290540a20d50249a370684c158)) else (if i < 9 then 0xa125e8ca04759af619564a90537ca9204570b00001820a00b01a5404212f58801c1162a8c98a0c111106515d83a00a10421018422f005140c9129080a966e054248a32a7548a0810494b29344e60a75a420e0108d113c3499a440c6c90818b9602a4d049409a946404891518968a41a8448599a0141008404e41038c616804c5434211176209101bb921662a38b718220326a4518188a3220486e14e5a14871502113853460144c4202889c0b65324008a80cc061400a8c640350311c08851818d210208b005988e94452ab86b097b221542a5861a393531c8603013080864a2a81803d80b4506502850949411828d25508a8165a8051080619704008d5840fa0851a8347948a20250a2804142a4353566841d82659c1 else (if i < 10 then 0xa1a5f8c60876daf6115f4c50836cac1f8500a40001acd07184210d1841a210e2655410c42b04808c1e90a0072286580240fe207080888441b504538e0c4b40b19d54080141d9252c222889b8934882060069c002168566647022591ba9008099255073084642c0e580b1a8204ae93a901c306162045601252b060091414a9c15072c550d00b284602ad0629108a00240154048c70e218e34769a00a10182a94ad38580226405934050062460a138c3d0074202d985920d94342a394d13091042ec14240182992086c4aacb06bf20a0e98210758a024a08935a391c5326c40488822821a2390cc22833434a809c103628426c38e518f209520af008584823274809c30231140404010803d5a260ce406180072c45c09c2 else 0xa025a8be08779ae61d544a8ff350ac2145d0b00001d7b1ad51590303a8042ad2588570083d0141880c544624841190231204986948e100214ab53a8118120724f98100211636208d1082049c0120cd4703c200308e507a182d9d0040a45a0142307726949a0005135780e4ba1888a822064921c9632a400ee52800a21240ce902cc00c8714a0486543d7920486b90088ca8f132091f9435601212418c308210c32282c92d311a740603048432d0601c8b1cdd0290003e220f64a1a300440459389298a4688581542ec142086400b004a1721888d78011530068424b8983929032040214170a21604cda310420a5128a84602818a04649196cb42307066bc361b411300aa68a04bcf04506460144832a440cc0d04c13a1)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x9c64a885f971d9c5b148498f7338a81ec51094000202848260a0540d03761200a064f051841444025015c0488c078491b70042b406a80c86db4318008a294111710434c4a00842a3095308802792160301e2cc008254292764883108ec1772a608ab410a9a262c00025b851741c0bc510a918d540224864166880426b199506d821108a4b483fe10324011f4031801048c1c0191080330481864402802208a0109d19891416884158116187642dc8383b8b85404b18408258c61c0d0381899844260c44a4b8002750404648a462003022c42c25134448a59d091e2ae026650b1c0a803324000c28805bb044044344346396142158108eb1012c0c4a009ac9c02244cf04932133102801b0118a0514c708e18020244ce1 else (if i < 13 then 0x9f24f8960075db1625614d106374b222c5f0bc00022c0ea8a1409f0a30846076438122024271630102235480540bca8e04458c44ab1ba70903428039c20c194104c48912ac8a632821e302303502008c10413038254468065bc883300210241807075704580692813f0020c40850813b4124140211ea8c10640161c32aab40a0708013418121aa744841043c064e04d2192900220c81931322b056200cdc8135b0004665124a610670ca948809302d62cc9904907794014e80588188836646702188a01814a499d880a43d43081c7310940a3008c07a08a883266264d710411820c208c4002830478285f8802905402e21c5da022a12c4ad0d001503514281e8525a34252cd939809330018a381299eda4310215b88b8 else 0x9b240849ed70d985c146484fe350a51dc4d0900002569300a640002168880e14226440261a39844088e911817c0411c2e94692e9381000f01100d53145a859b39083a34402cc2000cc256488a89402200350a054a602b005172e4109016ab876002ccb120505012040360912a4304a1860ca988d74e24881885d2412c8010cc821993006c1069306a302a44ddb900c8820e0d108008632340c15b608409140cae0288918003100b01082eb0c01442418c072121182c00043a58065066c871051832028291c02d627504a11c3589699250a604e8381284366144491161441e4cd220a48a63480bd0013a49a43e244414a30256500050c59083406860816100b27548a2034c8e484326020a688c20c022c0898500c30720)) else (if i < 15 then 0x9963f851f27059e5c949478f3354a71f45109800027f9084c5a209601c60a0409282250b166c041a5ac19c30a000ad100901408a486a02678164040da0d0928d244e40050a271a17008120c041230468242100d713002800a609ff9546c459f109123e4108902913100060a410cdc8803042020500cb60ba1764a8448a55234048218e02841d27425d10d0202c644c600c49e10662008165101c8330600c3a90069802286dea18881d0146184040728d37a4a0d30872000208d056519004100a008e48a020450cb48bda2600506004c21a2e21632058d48169a054a22408581a3c55048904507b8d25ec0146c252230102b00111962700e214430980171424b4e842630a1064e85051851527201191438d10304e10800 else (if i < 16 then 0x9ca42871f370d9d5b949484fd33ca71f4580a40002a8534aa80914c21404c01b0860a2e946801f0421c20d904bc0a3110848df518199520c2480030401512041d3134d143508b8440b3cb61468080259488011c21d6101eb2a3466b0098b16195146212d48140400647442120ca0248a91a010b3234144d482c0521a6624c9241b33853042b88488010b02060053c105a01688183b892d00050065f09092190168287640988c42880415829a264400218f02c21c21009075801b88214ae05c192cb072c2c88300341a3700056408d41a204a588cc180aa4044e5064a87941108a8b8015223450800880bc11451a4415252008e2600592850ba0031083880c0d79e3464fd550088a144e85504881a024200c57ac20a245 else 0x99a41855e96f1945a147480f7330a71ec540900002d1f51582a9289a0b8d01823c44589021422e3430806c231500900482a9890040d827408f2b426e08c21140876402c9a2003c2c122455da58840c61cc00330104af024640981a0db230ce207950642314c88d02c800a4410c105401aaa320442d3c5aad037602482540a08604845079534322050c841811c00832848003498010768c940450d0807022f46490200a6560111792041461222176d00617432080149904b1658a596140122320444c29908a16224459640253b404822478100b2005060cfa88668e04804130c886322700019f02f103108cd0acc12100106e8454410486646021e941343214c0e126c82aa9638044620a0a2c420434150a1130158a406))) else (if i < 20 then (if i < 18 then 0x98a3b849e16e98d59142458f231c9a1d04d0900002fb080958a605434c402c8135180708609140a4a8028c81a501091505a08d8e98440c120a75059303200202ec9c002e1a40c028cd18c03811c0897650d4a2678c55aa81912526240c128324a4030028cd025202302478605325be5204110bc8e298270a10f11059941048490a8b2a0060e825330109045028e80809f000058840a1181e9d00e2a42d1154080762ac02998808018490d04804b94628c02448c20c4068246819388754409189806d2612840877084507442000fa136a31366200379242031284711889853602063106804b02100a3d0ac04b00274a90f11019305044096b037080550075811854804288d01610983620200088c961880202b03ed80a0 else (if i < 19 then 0x94a2d81de26ed955c14b46cf43309e1dc4e0ac000323a0a2100e283380cc384580c90391d13654a25048018c2c02a4200c4842855304b0510b802a204cb14a40680846ac18111852270602446a12b08407c20080d0308870a0081c00f532008a4928c22887112ecd30829101060070ee00210860e40480009e8a01a0e0604b13041304200b58ada810088544522028204035468b4093016a491058712014c61487404b2b662e91004a1b104604a04c0270ad14ca18605142b04402a00a09c3836422985902e60b34a038b001868770444c611289313168844019800a7306115450309102aa4d10c02a38412055830a89a34686f0a040192804c84900900128250e8c1243808260061169097e20318258a1c8c22642807 else 0x9b643869f1709995d549478f031ca61f0510b000034b820506da222d33024ca2817a200040118509e8001642b80b08379a15240d00511aa30182c84018cf26640011a10a4cac010444e41b24030302e4434189980624b51543a2963528b046815827008a85e0921d90404038271a380a36c825014b0411200a01639244a504026547808c190028fd8210413d34405418885a854320906a19c200038408d4d8b808474c705489223a04249c82d92b85514068f410bc0904c421d0c382a202823190990a16314240c202883c11e8804cc01421022200468112ae462288d109a091702430380a7105524e8483590893012c811843a09460c02d8941228210e8282c10863c01022522ca20ab440a14b090410c2744d86388c)) else (if i < 21 then 0x94627809d36bd895953f43ce83189c1d44b094000374c18190402a640512ac29130081871049a241c899329b3896044028c0908d25240e000491308e1020fc08ca43003048198c12ee831164e01d021c984646a1518813224500058acb600c22880584421188118c00915b100805247155912908028a241752048244e24810c88030222e4010c16920748c182c400b0b2002588682a1071080983193cd9b6264150c10790d0260c0990014a31008a997485616200850e1011800550a200b932000326a08584260000040e0d8926581572e15814a9a231240948489f0052642104ad0742201c8212c5005a025c2442b08a58253041c1ac084150208a8261294932188c0c381113d6420700748c330102000ae884802446 else (if i < 22 then 0x91a23801d66998558539460ee31ca01d44b0a000039c30a09d0c400412454c2180991802158250b882100514046ca1118014220c60ac811080326cc00243490840a415d18005101442eca4401a38034814318a03a9706ce82d084a0077c428c018848b246ee070400111022e80b808e889222289600210847404115011a1063208081fc0a401530ad5900aad00362291c50026141440808e0b601904801090035208608830a481e232004481439a8135104a491ac254830186114891fc0022445d42425096010c45b440b08101e8043c819133000a844c58632800c038a8c1213242aac0681a6695424c542583a284320c180880072d424800040a120c0168b920d01e024106d4d90082191246c471805c0061241c8c1 else 0x95a2981de56f5945c149478f6330a8200520a00003c2d21b443953a838139289a766004535521c0c0344f0e0c8cb0a308ca840c3818a6488d04080860c44a414c048a2913008400012041b42049808993422424205c910828e31889805007324450821384a471041022d10537303246804a94152290780c8a99a6222044e4074801800032009c5880b1d0260094288c2b60080056e083102506834ac89ac944322001dd20434552608878859a1018a087240012d026c419680e08d22cc6900929a20570a20c400490c14c4040bc04093078c2011814234352641ba407208350c083302a48140869cf102898e652a20445845224460358e1808b502a8c408d16aa11424141691010a06463d040ac3086242118b880b910))))) else (if i < 34 then (if i < 28 then (if i < 25 then (if i < 24 then 0x94a2980dd86b58759545478ee30c961b44909c0003eb5212c8504b41843034264582ca832070028900c0073410204578019f2c53002d928b3a86200441100818296408498742a132148a8100d1439926a8490a88e49503009c0908468243285c7a03331911246c98c02083274a7083020b8006249803084b204000e58482dc81108030c248c00a00209020138c184042210d000c3c1544810c12513163463c5018410021c4843a49e8af0008bd4202a307134484dc88a826546864c9416032448680b0826a8156402412d3a98c13ac418001d00636e07830934838258058a1481b1421885124c30310422689a780189160c60013010412008c10b500f2060126108908b8050066500082e2a045c620280b3b0540c8205 else 0x9562f811e46f18f59d41480f8338a91ec4f098000412f82882160041e0d483012e39014208d1cb30bf40800098031019600890e60a112d410800165840ac658e803a032a851780ac2010000c632254645280204222418090602d33089162c0a30124847054838c8222a8cd83915917206011ca82221a200030c348819d1042e4e052240a7560844c0880a81488b1320a44b65448002a49a020000270249073255084050440522253c0208910a03c14a8ad4b0081802746741f90570c2280090102ba100284e4a34a470a11c840001a11083300815892ab1060e80da04266a51360a58608dc2827246ce050428336e8152048101e018e4104900d36340a3d4143832804c208bc00208554a218e3016c054324302802119) else (if i < 26 then 0x9462c805db6c98a5993c464ee320a61ec540a400043abe2110c428041b81a2360c25140831006440c00c100b90216ce818025fb00240884889648e1086044ac326310324906350c18c0222348191801f2548e0014182ac40caa0704b07121102044602da38138e649180192512a6048cc0402942c4310818492a30e4042612c618228a00280141934100157a0830341680b1e01aa58c00287057c23108000c4019118a2425480cca4072920580e17089478c0264043243c22e00620da1d2a00852043106409080308088038200a222429599012488370015d940ce155184088809e18a40a40c7480bd212044118012c4ac0084344693521503a2a432512d00212039d1d1aa0300c0411581c720164e00e44894b005a8a else (if i < 27 then 0x90e217c9ce6958056d35444e7318971c44d0a000046220d8350919036202340290698400ccb928003d860200080059858014284d3102e88870065c9992b7040400e86d48d1b9040601250086004400f0a9880e2a25a495e3402229202424d11156151284c806811581130045d0188902204499850078304760217c1a5800440004d581402906aa38a05906241308f000800f91204a8840001a1b05c4d8f88808b7048041000148b23508d10b08450821e62089433411220a0450100cb066221900921180034a21c850629526664027c973244244b40c4a612033c41904c808282140641c8192194082306390030e5344012a40148a1108096e00040430a030d55281842160554c11010416ae0140d2098412e8a0da412 else 0x95e3081dde6ed995cd4b490fd33ca51fc560b4000488e000a106041426116396168045b24188185328cd4c025490022408a2c22436006294d389878a11422542401134000a64ca018c80514801341a2a2344a2ac940ac832208e094800ad17152051000010b84500ac60014235264088800190062384305508410a010a0ce01ba80152603190d0e60824c8803c091504060a8c34415b8d20c20185da0100308cf009899c04424e00489218010582714111d0190708a53608e6266660443241b28b2020711e486083310a28c11b8c88214a501453a53203a8b4ca890402140a41c0c0e11900a029020a4325206219040ade0f1408e9018a171415a2003a52052902e0e5540028245302841a02d48a060c70f95aa482416))) else (if i < 31 then (if i < 29 then 0x922227e9d16a58455530408e12fc931ac4a09c0004b0a5020982910185128041088a332d4608200380d92700a8cc6b01d00844086520812fa03380c4310b02295500dc0001341052aae0c80015ba20400402c9eb98406691204a3580040a8ca8c01820564670a1520081022c708000a01e074cf142506a8b21e8710f030aa92026a4419183095400d46040a0220488b44c53171c3080242e8a24122740615392481876021d27125500002808a41042b161e820441a0183400a0c04502d217144080398030a050a5923d38f00444e380d00701220a0d0a103582252047874488217412038c08890105062c10b020604300c28ad90502400c2894a80b4a060642407428020248051a459810e42c2290c4a003614c401244 else (if i < 30 then 0x95628805d46ad875753a450ed3109f1d8520980004d76789991c5422b48802a53266202418cb00a00362887ec9369003645c170a290a048e8414120437258a518d809001208c1c0cd1cab2038431c5010123556208f80a743a040c7078414497100264a112048620600086082028008a2c14c31d9341c868ec122d3400061130c9192d10c6408110400505c040878aa8900142ad524047104184c5091921050420511a8816862080254d12d202120a481b18902c402ad0c8038e88606004c7c02b0511e001ec8a0b3024042862595280442048a948a806344a802450b28c1006412e415292614618901935120282188002fc0043a011190190090388244c1a8411434c958dcb6000460620d90b13255280a51882ec004 else 0x8920376dba66176525243fcda2d8911bc480900004ff98034a61e80850a340405189815c80122054200821000242909291b104240cf50018e48244c02029db000506c22cb842910804882983520829600e81a0404b002488612c8061091028594200c78060820cc011510c66868038010209030880d0487200324234078b3911240c641e520cb4048c088b103b1205e0400410d705520835f14a508c2088248818f0185100010980878c106a4038020900272011b3818912504498c18098004020c1095155065020d01a12849130620489034c3851a0818008012310822c5c1805803186143219ca08000a411090ea16660498c4ca022b150e381081020043022453182a1e0044c8a902f08a0484a01101d2014266100)) else (if i < 32 then 0x9422c7f9d86bd8f59941450ed3189f1d8530b40005243d4640d08b40e0c0bc41c023628008624a700205c21821900e810026006998e08142a454630388ac350824554296993284f015830823324860049288841142154a0a320003c0c19483a08d602e41d0d0208050060d0d01691a5180104a10019025800d2a811882622e6440109a1627428c3102080c642060d10a148b00089c925985b10564d00910699600e838a1c20c9240c0c5b4905e0820a811208b5924202c808cca92110286a94108542b10402c4c01900247420197000d061246488bc1682526008c3c41860430ca10149129267208105d038126012495c0426122014881a0410e18270c681242238c542a2010811a087448a106c25510312cb057500e9 else (if i < 33 then 0x91e237f1d66998059d3f454ee30c981c44c09000054bcda0334c110081880003840c108804864222cd6803a00941661020416282140810ac4a54084686a0848896b60042002990983825a864c2181020302488d80146ac55a0b90502a08160e0d8f34a81095744048b9808086468ad20d94cb404080400801a00548c004401422c000808a088443d6508e1844057851108893081490026841c67008bb8252049410186323004e1aa08210150000ceb52342e062630811949aa0582059150321140aac12440cb30630a355443c026044a8508c85a0a31c01887d2051a10044c48d28702420a4c1480100227004142417eaa000c3cb602470c10e0e829099906020090528b023070aca510d820820142e4101b1098100c4 else 0x8fe197d9d16b58056933448f0318a01d0510b400057230495891c98a50408ce80310950580306208361e200c3443c9040a200280475a4020424020bcc10d8100206c90d044a15126788501312802c25138021201400ad0af40c200008a556a030110210c288591b18835e04c4942620d1588843b08a0941104646f4030160740a0448be100340011e3110910404208e889a03850c851b48a180950442c288024112240c98010981100c22056028b30410e981080c289054200024b4c26608828d809d107212a780401a486022e61831040b627240c0452088002e829dc09b1254686253613122e20e095855888062180802108181120a2a802025828072211420090b946a2190b426406532c542418538740a4b034482)))) else (if i < 40 then (if i < 37 then (if i < 35 then 0x92a277c1c768d7b5512d418e12e48f1b444088000598a2f3264080450500813b350208040004003464206a108480428c04801848bd250615508b3c0373a8d54950f19a12ccd8844138320726a106c02002210cb1a54b41831060280253f434062008101b0301504ac401d24210050c294ec2e38c20601014d152a1412a3c00001d0271c0c49241a610038401d350240d52a0c80111b11a120e500b10eaae402008b218628300208500904e94128c00500b03a4544c18a081d51a138c3880182c0021605945419c9800ac59880084a7222654600a52b4208810290265040220c03c89903c302424c2d20a04126219548054310500ed5c0a182105c801014020826462152080f2156502880192e10a052c1050528003002 else (if i < 36 then 0x90a197c9c96918058d3c43cec31ca31e0540b40005bf414e0048c9a604216a087411041603e2694c1af110012404a04a48295082dc0c50981f060e1108ca029021443d180182a9048474420875b941a048998940221600090211d0840068804548a4993428e49240892260ca9841014524022a2004c990084164042080002a04c2d88400b0286504b9881ad2053428800701582304824044118b8101060568caf62223a860de405004028a1c130228a2364861188284803308a0c6011a94420881b0800b9451406c030909243480b4348802144340c90a4a2c1215a4e90880d5110240ac69181aa841a4d020c8381140a881681000161246908450a10c462c00905a87a0552010315a4f2051020d1a838e01362410c7c else 0x8e21a7cdcc6857a5412840cde2f4931c44b0a00005e5fe1944835084086902009831ac1c104122034346c4425304201502000089200064c60c73881023518801e2486509070005b750010a360000b042271d0200e9409a40012420f84c02561225c0a12b81b53123008cf1c818ba6200001e004589614c1ca1182c11004c848109aab62648a1401a4237140225bc1360a9044018041330a1068e29800a47024146512242808520a00950430a0a62a4b1d090181455200429400800542c057a00810c3040203c590c2f4024c1131049b850ec00fa08208504a2400a41ab11038641145222804008bc09088701700460a700e323108c80035004804262991580ad000324901181160b30882de019821100c02c0f4181262)) else (if i < 38 then 0x8e6147a5c16796e52526420e0304a01e0550a400060bd620481430591302000e284c50270801ea300d11802a470405c900e0ad1600810a4330903020703f01f18022e228c1ca0c8a6120000c8a4c1062a0813dd2253100284de002161560022501898880422c88a1124c0a3486c086585b1e018ad87a8118a020cca40510c02e170000b24b029140a48c1a01a481310e58010209160420200c4025b8144c011012580211082900d00220058035415a338812aa612d0320063400200088109234c45524108e1805c28dab81519300804802800814020404cc0a6706200010198015a85320b0d8c80b8c6106b09001008113c0414248521c524214220901231022cd850bfc32434480e452330d210ca12910108345e0509 else (if i < 39 then 0x89a0177db86656f52920404d82cc8f1c04b090000631a443c10316170630304204324120a906833280050020154318230488f910514e080080a0411a060e21841124d11b8002a08c541864106640941988202914084db240048c332210b148010205640042508426320601d812580004e860e65a858c410078f00b8b8060002ca0022e1d1444082908903130845d02c3d5b2012a410680800050644180021e3020a08c154922190082901c0b813a0706450a024eb47040808b480004428a094240b40563c62871921b2860802c8c9a81100280c06090a20d10624c6600040104ac5088014a1002e01543830c2d5000408e00920222623422813c8d406041925106ba110091940a44225400c13400da213026400419298 else 0x92a227fdd56b5825793141ce230c9b1d048090000656631c2244c900ca1007428cb1a348108a21c81480032416344ca159092b181006a808c32a9014024c48102520056a10845ac300040c559090902f4246f02cca0111054a000192d40826e0184d81e62310a2554a88209442201c6552630e30c4a840c20c05440cc102538a96240831221209241108649e03838550ea01c680520b7064ad91002020360838860aeaba114c4435c052290440442209bd9005040889480002232c403418e0844000800bc80ca56120d08602e014162c285700101716228c10c8c88021e240e291800c322421b418062940ca286e9814b31406c90013d0826420219718202e40e0990a08808524a8540c50640101429458d080a403023))) else (if i < 43 then (if i < 41 then 0x8ce08785ba6516851527400d92e8901ac4709800067d98102503510664005187520c2430244438034a0201e6ac089829a0260045fa48d22e060800a419720a430cac76812030000a3414d168a2426004e7083001428a60f8090518020c2522c3808712c4c128021025644690c2c8d63f0040114cc19c204540011300319003a0c1e2800c03738000850224123286c80100ad8424480015492208604c301e12503751808420116d0072462c8108e0841480bc01480330700c380900380821c0911a014501602c08b218c49a6180906801c63a5080852153160832ea004f822038264090049044184126113b582124408205bcc0880c0006693440512402020890c89500020410e212e20d00ac4050408b1143004dbc801 else (if i < 42 then 0x936247f5d96d9895813843ce8300981c04907c0006a31a269006062d001a280053a8841808198d3306541300520066e20834930211134438a008030c24a4685ed2002946a28402118531200099920156901028408d0b211840c29405421113200a24c7030e0206c2b0c5991895016864021b400527027c02015921424aa89d126036340a0824508a272182696042020362c414b8901d04574448124b00840524498103269b52261c5c4121810004319f00c42022602dc0d95414406ae0a2009c0c324814c5c00ba0222a480403342254407109921d0314aa802750c9900560103c188a844486107048c696208c092511c08132202cc14214081600f140918e0a636091591309920080496082980022a42920c28185240 else 0x8f2147c1cc6a17c55530438e42f0931a8490980006ca2726010ac0a035630c297002458000ca900d41b50b2560308888c0121500246b93248351208452c28108104058740328836080482113981a0082c0400a511c24e09542808030034c81d5010624450258cb8b08231108b10a08d38232ce849b4001b36224601c8880a00248057c8078841780400280603547043991cb00a222600008c088003008884fc299850082a036105d1200a0e8e289d504612040e18126a850080c8b40421b1344840098943a7706501618281a54a481289163070102a5461b68b0104a1c0048ba08544c68a41041014586080108e828016800708359090300e0c280fa1c00041c8140023415a0810f029218514a0020d921080208e51cc)) else (if i < 44 then 0x8da0f78dc0675775452c420e02f4981c8490980006f069d0fc21044250415252a30400e943018111034e2457100792008041520a542d1008591503868760208c66908d344746408108a094012004e9d210b416c208580801902188249700418a064c9408492229018e0940c0308214481500d215a2616648e4804039108005b2c162915508801340e50023c4a888c82811100ab10502822c5028884c40110044ea211c52a11402440c25c83aa824227409988509204241e0425e07006444341100922288490010b007400609f1414c00002c249019d619018848881b0525132c40c210688811c090068b07a652006082430b89450a51a092b102108464240081292388c0e10858ae14c4610d00080202e60c0918c3103 else (if i < 45 then 0x8b606771bd64d7152d243f4d62bc8f1b04c0a0000716587064302cd04402000860160340900682082143510f1068a4a419700e0204d08a5221040026040d0014a140c6bd5709f4014080886100968470001d99180108214a605e199902400490dc01a78834a20c2c91003451080842080a1c3446406080328d002c08a1411318140ac9e208c11c1568044141db200486e11008923401c288114232a522241151198400012cd4b600a8924044018711220823eea90a0257210088a06c885788420060e209b20310243020508803740ce9611008802104197202582102ce3192810920410084088054220528902453319062040c020108813200919511218a00081d8440219214e28838c9ab9145a47c620000052206280 else 0x902187cdce68d7c57137440ed3149d1d4550a000073b208100c293250849a050441a43042473801198104041894a028446c610de1368a240e22914400499162c1110481a810662150c98e1103480090442250a21247419c0570b02a0083090231d7442d430027214028c617a48250260a0c810800dbc4060600090290c12082067000e04118aed80427a950282290181008a240a2cb0009f3e254490004069b0044a98160118022742804d100aa2420050a90196a10020f5d9482404210ab86850880025049157cb460264081442c9192010424868c28e0800a0500212232032a265b0d8081f540400c68091a21004044852033a21481d881008be63c6495281180531083c31481604220424234880b4462ae14a89a03)))))) else (if i < 69 then (if i < 57 then (if i < 51 then (if i < 48 then (if i < 47 then 0x8b60b7b9c76697653929420e9318a21dc4c0940007617f00300cc1e41a08000006204600501900621110002527310681b38000184624214002110211000435129005144230ca02470243222181934984430065a8500c1126ac1043c339084488a59553010570c050099233200408647b808e9043800c0e10402d200080820aa8b903a08d7e02c59e402c040150090f0204d41a130a02438681100a6a2700a200588012301404204049c8824226c00900451220c40820c0ec9420088003138610254248a480e10a148210ca4bb885112008c6512010004410091aa4ab6326d40040e82e02489520c931820140cc000ad61055c42db013e008128e103081f530040a714b008d2521204961935401206048cc88520216608 else 0x902197c9ca6957f55530424e52e8941dc4c0900007862409881255104580480e0180ac04e02846496aa222400028020e265602704c52249914a099521009810142201701989a324409c10208b964a445324ad2106000b4e500102c00207109c38a2401c8a52a09729742a0a1041a90881604001302328b000a8819106321670af046c0290505c0384442892a220c086588451a1684081002e8226224314440e4881264b08c0994986044859013040e0060092b415310160a057048150802426d5681508340e2f889803900320c78080039a301a8d115019000400ec524010602124010008a9a2475ac0cd001949111a02c4ac1048d442ac1c0802f0c2180289d00011254684c745804b934024067c0820010c20084cb8) else (if i < 49 then 0x88dfb735a95fd604ed133b4cd28c851883e0840007ac413400700890a503108a12e66014180114022c640380a194240e8598113c0510e84040c3e58c02a83cf40a8b07608a0ca80b092c544a91e898042021404411c00a026462e00208898a25468c3a0a32950280182400a180608268540034011306a00088ee20708018edd1410044880982c0c110722e2d06928b093428e0000891145406616400ce3c10800d0951003a2488515b01063540220022080c0d2024480612450103829c565039a41304d00999030000080836c02094020080acc04ea0512844b459d2240000001141ac0a2444516092b6190184205740c012428099200041880062000b001412148ca01152058823600ca0012812142080dc80a90200e else (if i < 50 then 0x88e00761ba65d715352840cdf2d8921bc4a0940007d0a18c50a8420395312c0c04c345982428b80c080b0c102045514018024580b8e8529208428804f180b02c630c80cc504e26426405030044b04080645802140024264110d902a140029020c06b05208838200a178831460c4dc18613008cc8130000a1512250b142281b0708a10408a00152c040a080841d4500a4071a631041ea015900123003888066890e21412041c699888122c25098025c236204890d80002b25248534028721264a148800e888628414700a149a448c818a0142140102a89a808999204c4046484400102414624a5221414084a290e5341148000518ab0160a04824c12c081240500288f0380566750b024a2822e28d811850bc002284100 else 0x8ca09791b96516d5312741ce3304981cc4c0a00007f588426c0204220100d007ad11405483130826442405a85a183c0006a8424850973180c50000408906e8899d18ad842244009ac0700f6520801a51b195410a08349284890642404bc2e50611201849000726006808f2414a81338440c1c0f2082486610113c4301000a04a0af2000446900c418c3041ee043a11300201e401c0018802508c310708548120420c808980a04048a04c81072651020d41112724014060120201011686207258220d10484038d0dc0e070889a8009e9b048078214106216108b14490180800e2513ac83214500425c810701a32040c129b083a2224409042a20071600c31887080464a6024093e01018428911b23a104a434850a32091))) else (if i < 54 then (if i < 52 then 0x8ea157adc868d8156d3d458ee338a71f4530a800081ad40000f419411499416268940228146420a09c00481844c80158522e0211e8452409b89425482d00428b81268e901492112022086807c2c12404803823c3060a07000c7100ec0c2540c0c10284b1242445b201d0040000008e82213e10643588080d240386045c0a28271420099210d81012804964180080226211310151100586100e9820a000cca45440588962e6082980b3844022102bc1022f620405c843420c3240801883a028104a4451098282048a0929111a1017a001084a3625622845f158602c1004c590105911300c706512a78811a0cd0390883963803864080c2212820c4889a0a402846c431bd296410e90d90a84122142119a91051201cc30c else (if i < 53 then 0x861f7739a962d645011e3e0d42bc8f1b84f0a0000840c08092100104882162000a230448c0179911b8402085104a6600650020b800a0850124382b01141d032211884acf2840682093436403054081c40928b95208240018c32850ea5000001d280680008c1000010022e52c121e0b4100c8471814393006884042789a30804932190181026438481191272048800c006282624834c20046140508ed00d00384004e60a503f20030001095c253342004088658d8a82488c10003c11846ac0543882c21422600c08062184300a113090180016450325828054242900291298a21008c60804e24000288d4183409620804005112285002553113a129014088a310c20e0460c910c000b2626819218191b11182d40282da0 else 0x8be0c7bdc96ad8255d3443ce93009c1e05009c00086423b704c8603288442170c42c3118c0aa106e082043651613804040902b8821060c22c2c082012831b0011089400080028194816428c8c7588508210e00d00a102410082001932a98702005450011200680898602d711258a1513c9502166008014ca081733862061c2ad03044e0c120251204102d41181242c446250f88082060020894c0b51111242e020500d391400d58298a21826c080c2c30504020aa154827a305580688698c022022a808d08b416014a19a0187821012480421284b1224c84c009102c26840cd908b420048c014a41e48a1160409452bd060160114242443a20a28864915c0145a8094c422d0032cc402010ab207264a89993062200822)) else (if i < 55 then 0x8ba0b799c46797954d2b41cdd2d49a1cc4e0ac000889d42c8858610e42840068dbad12012404051001103080193f406693000801149a84a9104a44828040226624c498098a21204a0803c01e1a25401540008c194046192218243657a41c9040c08800a0816818028740840070d904805500408f49e12415aa8d108042255048405c51400103e001b042b20c72a2cd94484a0121c0e00c0044122180543f508a88022a6902082e1463241d5008cc08508491f810429500e29098c83108074031449049247640ac28002722052000341a90201002042202c08c0444f188c3bf02040050ae08402f00223000928ab94042900619820261665463812c852228210858040800c4109312b419264244114a0c8e11040c8f815 else (if i < 56 then 0x8a1fb775ba6496d5192840ce22f09a1c44c0840008af20600f10c4b97b40c1a14400e84798900b44625d23886628330800f211b110432a4400812021400204948361085004b50e000bb24288c0085008880704187001b3a004803d85c33a0c070a00834045b010001832004d80216ee41a10a30603e0804840241f060460c053861610022ce7433010704084d1002200314c04125100861180c040999000632208160a730c5600009040900c40889848c0c7052406295c1181280304309309050142069832cb40390308a94200618b220450468100164400f194090d2a64c80129d91210018aa0845a98252022011143300d12e2648801442b6346484c00b2b43482910801939b6020a81e007201014015b900020c102 else 0x8fa197e1d26a98156d34444e5304951b8490740008d4548a0560d2002026aa60e00093054040ac8508500e60c4b004128da00408445250011b20a4183110431c20e6092200240716841100516101704024a48304a64328200a92c202176604be9204101328e04a8121a520c078564380086002652dc8152a758410830a82201184c01242583063a4a095814d12522041e1400a181184400d1901816222841cd2a1014200b0188a4286710a107e48350050a2ac58808e181424092403900d34001830832b0916482984588aa51160510601cf1020acb43480261473a0c1e108182417007511009402034c086c0a1123310c90854028a462623828133691464a88f88b408800ca4481c90085108024888b280004002840d)))) else (if i < 63 then (if i < 60 then (if i < 58 then 0x8de0f7a1bf64d6a511203f8d52b487194420700008fa6500008211265008098910056200d842642815ae1434c102044142642209aba026cc10c003c0275080083d10760a01883980982a9f1100115e105302020c61d480482436a20cb000d48d70887d0d022718316cc0088210bd226ca44640008a43c0311b0928030180a81440a9347168490240eb804424a1201b13201104a02112a10d21a2084c10801a0220456200ea20374284c84382981480885300941540e8d0001b1d236040d00e902e141242318748101500288856480894360449568289a1424445a84244161348112a008a8401089514801080030e34608928a700824091407034520845e209060a510048915294940204c01003091022a08811490a004 else (if i < 59 then 0x879fd75db462d614e5133a4ce2a8881884608c00091fc900840c0281808006205520881013100611280bd8200480142402018a02a450581001a01528214392e288340c90a08a5ba11242054608401811204546c3020030e2000d8232043042898dc23a3f2140291102c119450604bc10549532805d2309aa824124c5600a5316524008109124a8400e74824843ac000088634844a45622cc22c0d61924a0401782022106ec88340815052100e1201012000040412d90168002402d2b185085206494108034a213a0c82c00c5006140181148119e22400416400724718c018942240250884458d0822800ac118001200d0248808191411b0484888cc0703a004c4140900c0305401545082a1830064028c82ca0602824a else 0x871fb76db163d7053d253f4de2e08f1b04a088000943453000590425aa0850900024402cac0900682111425121127c920400102c80803224408800914316640000c80b84302584e19411068813002418013ca577226148880938010a108c4a528704c0450200382505a80002093a8006000da9083804048840298a0108112e5413004d01600a04579182890364489280c823602c14d20a0418700058438120260744e1538aa60072228126080480148081180b101124ae2894421088620c102151c221070c21641ad0b234409c6842c1a8416a040c00a414470459180b84082600d80c01228301c0b080c028287044a1051ac882500808c2d2151214a22064830021038468f1181a81000050100361095608292b10658)) else (if i < 61 then 0x899fb75db665d73545233f4d42a8901a04a09c000967149210084c0602309802643197026a0a502491079b00a40482a88a595730602c61b3c1310810862180430624414610c4006d00300e200c02112066a004190882b5210080508806225084b18010d088406e44aa0901191500144b104610420a90414052800280890680330c72001827d0890b7042ec84d9a908240ec1e74009042064606b1006292280d0411858b10460c0fa02482454a4881918b21c2144b030888ca4020234d083e40220861cb41332a24100048000c0840520595451000402ac21acc822393202d1051a41903060140842500846a2a04080b10460604408c000012720890e1240110220e0e44205ab0622811441821402c0387e190d9040c88 else (if i < 62 then 0x8e6107b1c667d7856136438e8308981c84f0b000098bd0a073421b894420b1ab08742626c241da0b1c24020c408913641b10e06cc08a200a700cd41100050a75680128182a310300690a00d934074805841a09a262041091029528418aa90950cb922162800810ce000224310808eda344c240e0c150a82028f0a941120001488083130409310c0450596206402098c400290052c208ca48970006064d9401b028200a9c3410b024520818a5ca4326108c4c31120198040098e29028ac43005890402c033504718148160212420ce14b88125448d589ca02242708942f42361003e208408a22091302445509a0a06428640c10c811010a110b905086246a2408914202014204a4008f8a506414430ab435468c61410ac else 0x88a0375db5641675151d3f0d92b486190450880009b25b182570aa20428a4025508651048329212502406e580982202050110011302304c12888ac936386154182022f440064bd1260881084e48a00051c104e610082020633a0b108c043951288094210920824282c8401e002106871b489a51412ca286a40408904244945001100018c956e00d82a16a2c90900000c032485505b878011c80c58429425560010000a8292448628905a0131012a21865258053000401382418564625494d10c3b110811608ac01404c2d57640161000ccc0aa190a12238200518140884528d94302700140260431c8b102420204184984220248008840118113c2600250629840840ca290c22c1668000d03200e304c6022080d88042))) else (if i < 66 then (if i < 64 then 0x86df7745aa619614d50f3acc82747d178440880009d700ec100d00319f030c500c406a2800c21804c33934110a280098140100c46813cae20c468060810206056344308a40750020c8c918c0d11864a6c044801b8c108011ca00a82a630830a8088518214860a6401482544220498840b0320a8d53005d340502048088433840ae7c20cae3a056820009405d0c048038809a4689152c503901c81000227d2381708805841102c1a004128c381511438c20080c611320142764e1128a091c500c813b025ca44020c49882889054e40422108a8000e80104191211200ca1040a2201254294601000800340703490469242201020002408012c450440061721009007032831064220c408883450c2b0494128104428208c8 else (if i < 65 then 0x89e0478dba6557755527408da2cc90198440940009fb02c35f220182b009913420430404794a801a0580c8a141c1834202f0309010130108118408c894008e2d020207124440c06a523604052871135292054200488d5a6200214461c408703300880c794241820424143200420602004d728902100684bc0818450401800c920904ad140c20434366380542212bc31f01104069944959a432281052105a8e0060e101020d26040c008c1ab68d30686861c2182040c0a1ca912033310410214834a852808d0348218c01e420265880243106a05400452407821084530293542a2dd8810c344220005490880212e05900c95b11044090618056a900020c41c100000004853d09a0a840820531882c81322028cd10d0036 else 0x88200765ae62d664fd1d3f4de2ec971c04909c000a201445023480980b84220ac491c1521a0504416f0052900444c112909020000a482901600640660118c2a68d408824d44a221a03223c47003091430ab14558e01c25a81431c0632100200570132c0421c00c60008b0e246a082049303e10809101528e2b100a30389344812004a0da809c00440454a2ca48252108e52009340020882404411804114a215802262214c43006813900524880021041192100501440b8a604606510420413640a0049d008251424001480902a4420c1091106ad6422d08900ba9021a4d874424311004e8c30020429002a44c891860c1462202bc223a402e08912080e2420a6040211402a30eec991504a0624c2088540c8320524084)) else (if i < 67 then 0x87df9759ab6316c50d213f8d72b88c1a848090000a44709e8800862208648609438a112021a49878165100a508501a00134a68368250040006181c0269206542e0a90804072142c42d519a220366400c18a23141c0951049de0551a0208a020084502218010021201402205940c28230a890550100944200e0968a462125a8286051a02a10a4d43cc09820628c4800d2220021a4851003150003c2c8c20010b800c610124910b5260821304bb310220628580985806420740f42a48456ac1401024986060221b082308003241114818026744ec021414a100108804518072a118a304c0085886060c8ac8112020564019a0254233080094d18240c30a0502e110087404050445b0992000021809b0e8342080c841216a else (if i < 68 then 0x8be06789bc669755492c418df2d88e1943f08c000a68bf124160240699210c4002853a404e192684241b10041133a8b441081c2f022a11144043b422200478c813a414082460810620664808d3086308000065989aea073200408400429405845828419722440025a201849421824160c9ca2020a414ce00318923208050593c203042c08410818047c239e90a01005128049200e11943001112404b83124c3c9883202251086841901500002e7000030ea94700f95b00369505008932c962a842007d4400938b1060b02a508020364a84874b0418628229d1115a0604a0e58a8af020110605040852a024660485d0601564c851288209010008107940908801e010868043001000010a8088ad5604897c10121f10005 else 0x88dfa765b865970521243f4d32b88c1a845094000a8e2000410ae0007088f42908830113821000d0902c2540c86880c18365001da190e10840e404d248800b12a81c4002011862008cd480098a0420a14181613004c095c0124912140a8806481810058650a0810805426c60a50054110382988c085d800180b546004c3800661c2c1939a844c090588292817500013c42148e0308602799200617248518082816026e2142402c901620c162c2339c008801b04ac1a52040008998df3c4286a060c8009030c80402c0001b200408c308f008226458e842068955a00122092181210814361220172340a1c4c247060524203881201002a028020980085108198201d18b1020e9098b9824100890e10a0a0614c02502c24))))) else (if i < 81 then (if i < 75 then (if i < 72 then (if i < 70 then 0x8a1fc74daf6356f52d23414e02d8911d8530ac000ab249882101000004c28190214814415224a012606c7a10a6a8432a00d3c28b0930444880c0c61237c428218090bd04ac980340590b40a2452708021a00449151090e812308c10c4b4000026058888080aa244a448600418c00429482815912000201205b393070821044024180604c70809216050104518b8aae1e0148a82152410126c4101400940c02000d008a14816500e92c1922084224c41e90180900260452d14c08628299c0113c1200e8644c08e50532400d8690028240a26d0002503535c280004048a034c2586041102000040db009448a05068490c2408502a8201102758120a4d0d40a900f010ae540018816028e05895922a500a8050451623c62a else (if i < 71 then 0x861fa755b4621654f9183d8d32bc911ac47080000ad6a122448810d10705068008c128af1020a45301e20110644002819130420605000003880408b00e8b00005760600853b39111e600058a58217400c80d008021060e40eb4295a420ee4420100b09406cd0440150345106858000062933882c31401010008290d1092c265744d481c2e11020480831087601528260440b43bc6088282052ca02446231144096012048214810003034408c1e1004bb000ac92318380241801da380309844243d2a1842104004002043108f0024108cc1249e40040083c20300120068dc834189006c48f600280c20067001404d1a3448d90018102a340ec15100930120c2e42b00180761e08c180850004288a0b010b60e028290204 else 0x871fb755b462d6850d1d3d8d12c0861a846084000afa600189823448e03843810a0042c08190d60000e2044110961820880125980d1850464538004c0640a49d8612c001322e088c1084214428511200c9220088ac0e09258653028018d0d205046448f153010452821939000a11020e2040c26c0b3004c8230302a040a40c20011b8d5422c42308e43c100c509200168043224483ca10384026d005810d8255e014560225310280492498c81c452c1460884086344804850a8a0806003002484617010cb10810c62a4528289d90901326e01050c26c00100c45a041110131a2044e100010024a1550938988208809400010b64502849c110c1902e0651310022e32848420188b144004706a081cb02582a8011002004)) else (if i < 73 then 0x881f973dae62d6a519223dcd62e4961bc4d090000b1e5861005440db492044009033900fb512ca25a6c02aa0450205450a50a860280c2d0ac035534cc08a404103240c210893d0a10482911800628130844c0300f2205084108849841e434e20744000822300d08d090a161424092140010640e040ca19d904140c104511980c128400380a4c164000600c00050b1562312640143a474e4c9189e8122746882281a210060414740af48a4062008483153100245000118380014601355020060100c06042181412203521c04801040a3584c8002a4182e00f90ba2d10682c1d1106006080251300a020268281830a602d0320403450c09860a220420b2506310c215c9289a0552c3002900203060864509887853504144 else (if i < 74 then 0x82de772da4619604e11b3c0d32c484178440a4000b42e08a80703734c4094208a83213a008f5121089510808be1030080702a11a014d200600250008380411602c10c934281008309010282734628c2001bf100004f9850020900400e4469210322120910c011b18220085180180015104ac6e03628c5300f845888c996022b40118022a042e882708500101884006c264812400048141a90b50ec04b81947014488a0a81a418910260132115601018400050082a05400c82303d0234100208808240613886078592d8c4260405082468856c690d51b00231422096e00798574c8101448220440041924919520000a092140848020002802c24000420a09a980a0204202544002f61d0200281a01e68120a4742212889 else 0x8920077dbc6657654126400e02f4951a449078000b66310710c481a9101105054e286090dc30048a8059101a0024007c4c81843e01248508038a850008019a00159621247820018836200e808580032e100210cf010a1050c081a4481994622860e30812812000190199bc31020640c90a24a00108c40b400110240c1d0c1904b55102006983ce0b350818325227090106d4121281071020250ed18006028081f5405aa2506a0c2080ce00500030840b12025082301c58052412820948503a221142d940100588256aa09108ab1b61c01d9a8808000084605442471743c890810905a2564e20c919c09600ae1c0081221117000800c0039d0668186140f1a0566880159104142180408a4a242a01024404509c0061880))) else (if i < 78 then (if i < 76 then 0x891fd781ba64d6d51d273fce02d8951bc4c098000b8ad6305c8100a6544a206d41130052a228a258a90022005d04d2300902c04895c1781902841104501a0230aa104003080061cc156308042031c0c0b04846a41220a498198508230438301089886428d49480c32065c2a01a18320112022c5848a0a5072430e482e1011608813000281c6640d00812918c04009800c044b30024e842080ca1154084e8c19c1e670410a302041041e6480308008d060405481300a01066388b004a1702204d348182ad24423814813b0110069420110424324018234a62a2112841484001032448893d809581032098e1024a020428e0911384830122800ac00000622e70cd4b218060ce888642701300428d0001f489504848025a9 else (if i < 77 then 0x88603779bc6757855529404d72d48c1b040080000bafa0431312040090c1641a3404018602c201028e204443800b310a8505000800302aa501c80b940140447e083015418000908199086486c0301006035600182450c8082028603880d2a3460898008830010760447009100d058084a3520018026c908180ac190044211a024710542690a24b1a25016088a408c730452a04e6089aac20a869815010053380084a82b53105c4601c529aa04262d50810908900e2c960c01c17060421c80a5180208200aad0253102280403cae5b802482db0114482156860248145041420618298402200884d01d2f60c5440b10e8802192026ac26014ea0604200c1094d23200418480084244008458511520102829c4012a885010 else 0x88600779b764d725312a400d92e4941b042084000bd3b0ce3580c09524410aa00350723c04004060130529422a808180100a0706518288380120200c1a0a85841360002bc8a08e6248c104118b943600301c88480201e0008e1001a4172208f2508a2260241c8492ae0101881006080c1020cc746202098304caa14811fe200180813000143c2000240343068040c0101c928c91750830c31aa1b62700891c194a0103c0841a12222461003c44d2032830e22808c9d0111488f109900124052844060292000520006200770524024d728308394080c1c450e70642c240d25204a50248a196800406318090ce12691111228cc200e3351388102708010e4224682800882015443100483e02108e045842808a022451910)) else (if i < 79 then 0x875f9761b16356750d233f4d52d48d1b045084000bf820008e80234a0945800c84060044d8007080140054170a790520a448ad49020a000221001a2f8414c2a14080d4082688006b9011a105801848c9042a4104382e5142871300580e8a0909006015110a4e0e110aa40210000006a045480337bc42e460d24a480a2044a00d92c42124405802024081012c4408c0d10104c8b06208650250428c89c32029458014144b141050a054790b20b06204e04dc12e00124c00ac8216b01660212210411800c02101489108228e34295237002100894750069b1006e11580401020e8885410290220229891c0782366883c6403000250c4804c821d024224408608429c45029540510c13000aa992904c14144410078101080 else (if i < 80 then 0x8a201771ba64d6e53d25414e52ec951c04b0b4000c1bf1200441c90008072588941450029320008c1249a0063402055183218a042c1c794011a1002a259a8a6c900300480701610c0228b0b940912c0242a0c280801110020145c253300602a09609870472e44c29c9442c03a0d0040824111044207c40242e424600048188a005080130d059051082209c1323ad11c41c46115288062cc410092a284002604a408b0d0500801080403a000ce122004c183402448043be10152c204511b29820a2a8954a0c8c054261800b20b00724b448082aa0142a8418d0003824481c569b280706000511111d0b000610c152d20c10a6800811c5130028048211041000e000ab4bc016028845e309d18d01e0788288052e104025d else 0x88202771b3645735492c434e62fc951c045098000c40651c0a240064849804420a2a10e2405b40801140045468084da1120219a0000684240899a841261822087401c891061528840b484910306894a642350053a064580148004606390012202252e4149810b220158c90a040300001448046839500234a08300960ab324048808b34820000098240a20772204800831501132c51198302044048040658009640202c240a5138172e61600028015202e508510e1d108629c018151a2122c9134054822142c80f8912a40606002a012eb2460c18e1403509108e60599a340e1020a0424221880742855e5203100528210849cc0964ca20e08a0a8600205101c0251200c40128909c20008ec915930cb802c4608500218)))) else (if i < 87 then (if i < 84 then (if i < 82 then 0x811e6719a36095e4f11b3e8d72d08e19447090000c64b1a4538080b8c3010614220950d05810108c008140a08042029d84031601104259c3804a3c10001411000d2021824ca008483013a690090180b9140095825002101364089200b8a344023010580880170608141941214282485cc8410106a260204182245244d58403fb100288090080062434a0005201598901800444190a06260450324224000300e57218008922a040090314090624308958061c20a08125900100026a0d6281730422803c2018692b140850011ac032560e408a8828233022a526809b120080688f08f894604081500100351580d1465ac012004000201310ad2124204a12008460428802831d81530a84e000830111c44103c00323468c4 else (if i < 83 then 0x88e00775b86496a509213f8dd2dc8e19847098000c8740c80a0b3a35408818150a010d0000e425130024426814ca58208412800cbc02060013800c9291a5303080098300d88502ea08a8c90916410038620288260180a90452548306ec28e99801a00302010148440a0720d05c412403312c381c02a1a0564c90104105046542b164496b10054840449034b400a00487d1320000260c889a000127c821470821211580492050801224209530189110360401818188a82388406010e489000654e3c305307208054513c09200e80164c83d830200ccb019040c258a38a19b820a60620110cb0c0151cc40004204a020427c14118500018e490800a7a202c09510801006022844220193902140208d03240b4744640982a else 0x809dc6d1955b9544ad0c3a4cb2887e1744209c000caba0352266c820449a13a5006c25191118a22382a84d18019050e69101406220708cdd3201e2084268280e8b0000404285d05a880c2504240d8a44060000c08091898002423456522185302878840b4a0300448004804527202020298098000040b4b300b894034200c04a02895584bc98130090400c8018181c126462c1100122284224a0209816a1400085ac89508d20043015006388540e001808a50050028081823b1e0404c94a024e2b240a606001cc0000224ceb41301a342430e01280105028680f80101335001406806c3204808062084020030a0c0640310020482c34001221240280804359050046608000038204805901d043ba422021e0809a8a162)) else (if i < 85 then 0x849f0741ab62d705051e400d82c48c1a045084000cce7102bd8201303351aac02c00e2301666581610e922008060388288204080906d985c8300e02c23410100002c344300601114065168c0da0622a0608b0110853006d0b40218001008018a518d08070200910223205240240e0000285200305201112362889db848290076cc01a848799901c418401117900100817080be82016054314316100408804a09461b200400081009801740d1068b0a3254008962994a2104c028c053120c45c605065128a830628904491817154480c00a481111c8492c10d821262e88b40051004022054a01c2a6000084d508020350ec200ecb200605022482806036214c0420932494134848f003479104ca2425088001040028094 else (if i < 86 then 0x851ed735a7609645011a3e4dd2d0901bc44088000cf250080293232808705123112148a0f50898847022148c4804184486198a5942825460a4260010852208115009c820102e20914ac40d24c0712080c004108e855a83002120a42449183a831502490a89b00a340044891844041108880409801e0122c10a83c61244841104ca490401a000741a5309062248a040028a14466031d1400f20402806480c223026d545811000454a80240880204426440b00200101a0a03d00661951621088022c31404cb0ce40410054220594d0209502208966190e2062400cd5109b0a400234204284340106c863c82108250e542c5306980048691280e50270e088c309d0901000050850150403a00481c08104034225d68046304 else 0x879f9761b964d72535223e8d82cc901b04e0ac000d15fc404608660a60881084382b10489103642c40011f12312411e009d0920480c84050138450001c0e0828121102d00619a12463a0280313108143e08004081028060465060a1aa05684c0a0c1002404cc91068022062446a821c2010a014a4016891295430455c208ea310508801203800e310810ebc09cae5228601211441a204808c4804c2054ea41440a37b820244981c1208106041c101bdd3a20008103004a1210cc180c41c8202046303801f82301068828c082865128204113641502803009c9883150608102c060862244a05a422f8204002810410c801580054180e20860844430002c311380086fc0482a0482451d00c43a6220e80418833e07224c8))) else (if i < 90 then (if i < 88 then 0x859f2731aa61d604f5173cccf2b0861783e06c000d3a29a1101604000089744ad81010a80d1001428814e8412cd0c6266008012192040931e4087a535ca8200400918044121204152042068a600c98150893002048541012002155482000030f0e02a608890b7317500a2430c1443c010278c682080526a0909c01b63924008024c80521004284060003024546904388931561a288ca08583c74a011401304891040640c5021884160911089888622688848185405460a24609048a1260440640b1086022c2508c16711200a088c90a212354c202a03001b404841b4910fa8006080814bba206020410018918c534808539030001500b519020c0a062a040f1014901162893000ba1906e600400120002004040412c20 else (if i < 89 then 0x861ff76db56456f5191a3d8cf2a0891a844094000d5d948f5520306150a6043040400a8a0190304401148040000242244e830c2101200112429429700441b199092a2080f0000a890267429088801c88348068098114a20508c1b0182b8070604413c240091124183342571202201c6042842a00204144912302438804d15920b143c0890689180c20e2090692708b3628ac2440f40a520281a01033110444ac16c08a23020e20998190211380084ac0309206880dea58000f706c6494029891174460c80a0082764a2080c111240082a10040202416202101c1290020c6c000d944011104d80002e4012102e0611250b9456a94180820146564084800688004040c0158648b002a0c434010221602754303881c02661 else 0x86dfa751b564d6c531233e0d92cc921ac4a09c000d816ec0e25808910060040a03181820a0201808900862809418c10aa9212044045a040020862888882001474264cf1061aa50048c00124730500200385046891068496188402050a67414420a320108700088a536210a61701090904020e49588228221060511022c1125806481121514002a882d0911160164044250e21465c4ac08d16a20048008d253449057a63c2011c8850068903c0118081080900c82862500068c608300026182d10b015b1c668201000a020442aca10a0956100162c41283209343086043100828108e94b2484992040209120ac730640401a1094b21008614a90283284708086040a03e10042120810c9a24e4d90d09329d40c00541000)) else (if i < 91 then 0x87dfe765b36356d52923408da2cc931c04a074000da510083002800c9008900041267114412385120a11a4da0004400040a0c8628d110631001201030704f40500d60406e041b08b3c102080780150411550aa888e1810282700c59880a518120c0d600824a55020a4829a858055880010080b073402080009221d0602514282132611469540029121406238238992a6010040514b4a206728300842e01802c4206000188a306a44c1d10108756aac01d804360000807a42880830800072430a8826e07d180a30180784a00152e08c25008100800b2920aa1062008d07208090100a548962047040510714002c54bb10a50b360a101013410a1640294c0859b140e889060bc9b051401c84100a04440a108d822820500 else (if i < 92 then 0x875f976daf621624f91d3ccd52ac8a1a048090000dc8d10429440124062106742408b483542a011a8ac8a222089417403a910408009080020442c04132880001242a200953c12c228491ce80260101ea89675112814520249b18310117420c01004e3a148c0d1451510a03ac502c01a492220204845a4ca4400018300a16301088287241229d440819e01002841400208548e12c2404d1464004ab014ab50212c512076cc0c908168c0364412001600d4004108108141052485883589808632a858398a3120248203a03090102002498808989254230524240241406a031d02408120680e1c24983006c5810030e392020403590000400a0c1608a20025100511b50828d2046a0860b10907162308c098c2030a008864 else 0x88e00765b76557052924408d92e0981bc450a0000dece1820296050090280141192444c0e10045a0004481130280827120016a41e2183146a01d4b09202208401552261c01e220400831b21040c0d0106ea02728002258ca00220899044881101104a92c8a222a3080386752060902a408ab088122204409290200883484d02802471332463c259b04130000848411ce06606c948ac00ab051c28460190800020240c18851a0364255950a281a04cc98038811322008e46810191106c0315001d8a10024003a08a4ac0308840010808821401c8e01219c2100805d88458842c208c34a10175560c9ce9026286468250542b8a50004c42040283820821042884808310c914810831224441d2401681505e60c0a40d4a01)))))))

/-- Spread a byte of wheel flags into their positions in a thirty-number interval. -/
private def spreadByte (x : ℕ) : ℕ :=
  (0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % 2^30

private theorem residue_lt (r : ℕ) : number (r%8) - 1 < 30 := by
  have h : ∀ a : Fin 8, number a.val - 1 < 30 := by decide +kernel
  exact h ⟨r%8, Nat.mod_lt _ (by decide)⟩

private theorem spreadByte_spec (x r : ℕ) (hr : r < 8) :
    (spreadByte x).testBit (number r - 1) = x.testBit r := by
  have h : ∀ b : Fin 256, ∀ i : Fin 8,
      (spreadByte b.val).testBit (number i.val - 1) = b.val.testBit i.val := by decide +kernel
  have h0 := h ⟨x%256, Nat.mod_lt _ (by decide)⟩ ⟨r, hr⟩
  change (spreadByte (x%256)).testBit (number r-1) = (x%256).testBit r at h0
  rw [show spreadByte (x%256) = spreadByte x by simp [spreadByte],
    show (256:ℕ)=2^8 by decide, Nat.testBit_mod_two_pow] at h0
  simpa only [hr, decide_true, Bool.true_and] using h0

private def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, x => ((spread l (x >>> 8)) <<< 30) ||| spreadByte x

private theorem spread_spec (l x q r : ℕ) (hq : q < l) (hr : r < 8) :
    (spread l x).testBit (30*q+(number r-1)) = x.testBit (8*q+r) := by
  induction l generalizing x q with
  | zero => omega
  | succ l ih =>
    have hlim : number r - 1 < 30 := by simpa [Nat.mod_eq_of_lt hr] using residue_lt r
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases q with
    | zero => simp [Nat.not_le.mpr hlim, spreadByte_spec x r hr]
    | succ q =>
      have hc : ¬ 30*q.succ + (number r-1) < 30 := by omega
      have hd : 30 ≤ 30*q.succ + (number r-1) := by omega
      have he : 30*q.succ + (number r-1) - 30 = 30*q+(number r-1) := by omega
      rw [show (spreadByte x).testBit (30*q.succ+(number r-1)) = false by
        change ((0x411451050451440411450050451400411441050451040411440050451000411411050450440411410050450400411401050450040411400050450000411051050441440411050050441400411041050441040411040050441000411011050440440411010050440400411001050440040411000050440000410451050411440410450050411400410441050411040410440050411000410411050410440410410050410400410401050410040410400050410000410051050401440410050050401400410041050401040410040050401000410011050400440410010050400400410001050400040410000050400000401451050051440401450050051400401441050051040401440050051000401411050050440401410050050400401401050050040401400050050000401051050041440401050050041400401041050041040401040050041000401011050040440401010050040400401001050040040401000050040000400451050011440400450050011400400441050011040400440050011000400411050010440400410050010400400401050010040400400050010000400051050001440400050050001400400041050001040400040050001000400011050000440400010050000400400001050000040400000050000000011451040451440011450040451400011441040451040011440040451000011411040450440011410040450400011401040450040011400040450000011051040441440011050040441400011041040441040011040040441000011011040440440011010040440400011001040440040011000040440000010451040411440010450040411400010441040411040010440040411000010411040410440010410040410400010401040410040010400040410000010051040401440010050040401400010041040401040010040040401000010011040400440010010040400400010001040400040010000040400000001451040051440001450040051400001441040051040001440040051000001411040050440001410040050400001401040050040001400040050000001051040041440001050040041400001041040041040001040040041000001011040040440001010040040400001001040040040001000040040000000451040011440000450040011400000441040011040000440040011000000411040010440000410040010400000401040010040000400040010000000051040001440000050040001400000041040001040000040040001000000011040000440000010040000400000001040000040000000040000000 >>> (30*(x%256))) % (2^30)).testBit _ = false
        rw [Nat.testBit_mod_two_pow]
        simp [hc]]
      simp only [Bool.or_false, hd, decide_true, Bool.true_and, he, ih _ _ (by omega : q<l), Nat.testBit_shiftRight]
      congr 1
      omega

private def word (q : ℕ) : ℕ := packet (q/16) >>> (128*(q%16))

private def offset (q : ℕ) : ℕ :=
  let data := packet (q/16)
  (data >>> 2048) % 2^20 + (data >>> (2068+10*(q%16))) % 1024

private def raw (j : ℕ) : ℕ := offset (j/128) + ColtonPop.popPrefix (word (j/128)) (j%128)

private def small (n : ℕ) : ℕ := if 5≤n then 3 else if 3≤n then 2 else if 2≤n then 1 else 0

def direct (n : ℕ) : ℕ := raw (index n) + small n

private def checkPacket (i : ℕ) : Bool :=
  (spread 256 (packet i) ||| if i=0 then 22 else 0) ==
    MSLReuse_ColtonSieve.primeMask (7680*i+1) 7680

private def checkOffset (i : ℕ) : Bool :=
  offset (i+1) == offset i + ColtonPop.popPrefix (word i) 128

private def good (test : ℕ → Bool) (lo count : ℕ) : Prop := (List.range' lo count).all test = true

private theorem join_good (test : ℕ → Bool) (lo a b : ℕ)
    (u : good test lo a) (v : good test (lo+a) b) : good test lo (a+b) := by
  unfold good at *
  rw [←List.range'_append_1,List.all_append,u,v]
  rfl

private theorem of_good (test : ℕ → Bool) {n j : ℕ} (h : good test 0 n) (hj : j < n) : test j = true :=
  List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa using hj⟩)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def p0 : PLift (good checkPacket 0 5) := ⟨by unfold good; decide +kernel⟩
private def p5 : PLift (good checkPacket 5 6) := ⟨by unfold good; decide +kernel⟩
private def p11 : PLift (good checkPacket 11 6) := ⟨by unfold good; decide +kernel⟩
private def p17 : PLift (good checkPacket 17 6) := ⟨by unfold good; decide +kernel⟩
private def p23 : PLift (good checkPacket 23 5) := ⟨by unfold good; decide +kernel⟩
private def p28 : PLift (good checkPacket 28 6) := ⟨by unfold good; decide +kernel⟩
private def p34 : PLift (good checkPacket 34 6) := ⟨by unfold good; decide +kernel⟩
private def p40 : PLift (good checkPacket 40 6) := ⟨by unfold good; decide +kernel⟩
private def p46 : PLift (good checkPacket 46 5) := ⟨by unfold good; decide +kernel⟩
private def p51 : PLift (good checkPacket 51 6) := ⟨by unfold good; decide +kernel⟩
private def p57 : PLift (good checkPacket 57 6) := ⟨by unfold good; decide +kernel⟩
private def p63 : PLift (good checkPacket 63 6) := ⟨by unfold good; decide +kernel⟩
private def p69 : PLift (good checkPacket 69 6) := ⟨by unfold good; decide +kernel⟩
private def p75 : PLift (good checkPacket 75 6) := ⟨by unfold good; decide +kernel⟩
private def p81 : PLift (good checkPacket 81 6) := ⟨by unfold good; decide +kernel⟩
private def p87 : PLift (good checkPacket 87 6) := ⟨by unfold good; decide +kernel⟩
private theorem packets_ok : good checkPacket 0 93 := (join_good checkPacket 0 46 47 (join_good checkPacket 0 23 23 (join_good checkPacket 0 11 12 (join_good checkPacket 0 5 6 p0.down p5.down) (join_good checkPacket 11 6 6 p11.down p17.down)) (join_good checkPacket 23 11 12 (join_good checkPacket 23 5 6 p23.down p28.down) (join_good checkPacket 34 6 6 p34.down p40.down))) (join_good checkPacket 46 23 24 (join_good checkPacket 46 11 12 (join_good checkPacket 46 5 6 p46.down p51.down) (join_good checkPacket 57 6 6 p57.down p63.down)) (join_good checkPacket 69 12 12 (join_good checkPacket 69 6 6 p69.down p75.down) (join_good checkPacket 81 6 6 p81.down p87.down))))
private def o0 : PLift (good checkOffset 0 92) := ⟨by unfold good; decide +kernel⟩
private def o92 : PLift (good checkOffset 92 93) := ⟨by unfold good; decide +kernel⟩
private def o185 : PLift (good checkOffset 185 92) := ⟨by unfold good; decide +kernel⟩
private def o277 : PLift (good checkOffset 277 93) := ⟨by unfold good; decide +kernel⟩
private def o370 : PLift (good checkOffset 370 92) := ⟨by unfold good; decide +kernel⟩
private def o462 : PLift (good checkOffset 462 93) := ⟨by unfold good; decide +kernel⟩
private def o555 : PLift (good checkOffset 555 92) := ⟨by unfold good; decide +kernel⟩
private def o647 : PLift (good checkOffset 647 93) := ⟨by unfold good; decide +kernel⟩
private def o740 : PLift (good checkOffset 740 92) := ⟨by unfold good; decide +kernel⟩
private def o832 : PLift (good checkOffset 832 93) := ⟨by unfold good; decide +kernel⟩
private def o925 : PLift (good checkOffset 925 92) := ⟨by unfold good; decide +kernel⟩
private def o1017 : PLift (good checkOffset 1017 93) := ⟨by unfold good; decide +kernel⟩
private def o1110 : PLift (good checkOffset 1110 92) := ⟨by unfold good; decide +kernel⟩
private def o1202 : PLift (good checkOffset 1202 93) := ⟨by unfold good; decide +kernel⟩
private def o1295 : PLift (good checkOffset 1295 92) := ⟨by unfold good; decide +kernel⟩
private def o1387 : PLift (good checkOffset 1387 93) := ⟨by unfold good; decide +kernel⟩
private theorem offsets_ok : good checkOffset 0 1480 := (join_good checkOffset 0 740 740 (join_good checkOffset 0 370 370 (join_good checkOffset 0 185 185 (join_good checkOffset 0 92 93 o0.down o92.down) (join_good checkOffset 185 92 93 o185.down o277.down)) (join_good checkOffset 370 185 185 (join_good checkOffset 370 92 93 o370.down o462.down) (join_good checkOffset 555 92 93 o555.down o647.down))) (join_good checkOffset 740 370 370 (join_good checkOffset 740 185 185 (join_good checkOffset 740 92 93 o740.down o832.down) (join_good checkOffset 925 92 93 o925.down o1017.down)) (join_good checkOffset 1110 185 185 (join_good checkOffset 1110 92 93 o1110.down o1202.down) (join_good checkOffset 1295 92 93 o1295.down o1387.down))))
end


private theorem flag_correct (j : ℕ) (hj : j < 189344) :
    (word (j/128)).testBit (j%128) = true ↔ (number j).Prime := by
  let i := j/2048
  let q := j%2048/8
  let r := j%8
  have hbound : i < 93 := by dsimp [i]; omega
  have hc := beq_iff_eq.mp (of_good checkPacket packets_ok hbound)
  let bit := 30*q+(number r-1)
  have hlt : bit < 7680 := by
    have h := residue_lt j
    dsimp [bit,q,r]; omega
  have hnum : 7680*i+1+bit = number j := by
    have hp : 0 < number r := by
      have f : ∀ a : Fin 8, 0 < number a.val := by decide +kernel
      exact f ⟨r, Nat.mod_lt _ (by decide)⟩
    have hw : number j = 30*(j/8)+number r := by
      conv_lhs => rw [show j = 8*(j/8)+r by dsimp [r]; omega]
      exact shift_number _ _
    dsimp [i,q,r,bit] at *
    omega
  have he := congrArg (fun x : ℕ => x.testBit bit) hc
  change ((spread 256 (packet i)) ||| _).testBit bit = _ at he
  rw [Nat.testBit_or, spread_spec 256 (packet i) q r (by dsimp [q]; omega)
    (Nat.mod_lt _ (by decide))] at he
  have hspecial : (if i=0 then (22:ℕ) else 0).testBit bit = false := by
    split_ifs with h0
    · by_cases q0 : q = 0
      ·
        have f : ∀ a : Fin 8, (22:ℕ).testBit (number a.val-1) = false := by decide +kernel
        simpa only [bit, q0, Nat.mul_zero, Nat.zero_add] using f ⟨r, Nat.mod_lt _ (by decide)⟩
      · have hh : bit ≥ 30 := by dsimp only [bit]; omega
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 22 < (2:ℕ)^30)
          (Nat.pow_le_pow_right (by decide) hh))
    · simp
  rw [hspecial, Bool.or_false] at he
  rw [word, Nat.testBit_shiftRight]
  have hp : (j/128)/16 = i := by dsimp [i]; omega
  have hq : 128*(j/128%16)+j%128 = 8*q+r := by dsimp [q,r]; omega
  have cap : 7680*i+1+7680 ≤ 10240000 := by omega
  rw [hp,hq,he, MSLReuse_ColtonSieve.primeMask_bit (by dsimp [i]; omega) cap hlt, hnum]

private theorem raw_succ (j : ℕ) (hj : j < 189344) :
    raw (j+1) = raw j + ((word (j/128)).testBit (j%128)).toNat := by
  let q := j/128
  let r := j%128
  have hq : q < 1480 := by dsimp [q]; omega
  have hp : ColtonPop.popPrefix (word q) (r+1) =
      ColtonPop.popPrefix (word q) r + ((word q).testBit r).toNat := by
    simp only [ColtonPop.popPrefix_eq, Finset.sum_range_succ]
  by_cases h : r+1=128
  · have he : (j+1)/128 = q+1 := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = 0 := by dsimp [r] at *; omega
    have ho := beq_iff_eq.mp (of_good checkOffset offsets_ok hq)
    change offset (q+1) = offset q + ColtonPop.popPrefix (word q) 128 at ho
    unfold raw
    rw [he, hm, ho, show ColtonPop.popPrefix (word q) 128 = _ from h ▸ hp,
      show ColtonPop.popPrefix (word (q+1)) 0 = 0 by simp [ColtonPop.popPrefix_eq], Nat.add_zero]
    exact (Nat.add_assoc ..).symm
  · have heir : (j+1)/128 = q := by dsimp [q,r] at *; omega
    have hm : (j+1)%128 = r+1 := by dsimp [r] at *; omega
    unfold raw
    rw [heir, hm, hp]
    exact (Nat.add_assoc ..).symm

theorem direct_correct (n : ℕ) (bound : n ≤ 710000) : direct n = Nat.primeCounting n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases smallN : n < 6
    · have tests : ∀ i : Fin 7, direct i.val = Nat.primeCounting i.val := by decide +kernel
      exact tests ⟨n+1,by omega⟩
    · have unchanged : small (n+1) = small n := by simp [small,show 5≤n by omega,show 5≤n+1 by omega]
      rw [show Nat.primeCounting (n+1) = Nat.primeCounting n + (if (n+1).Prime then 1 else 0)
          from Nat.count_succ Nat.Prime (n+1),←ih (by omega)]
      rcases wheel_step n with ⟨e,hd⟩ | ⟨e,whose⟩
      · have hp := skips_composite (by omega : 5<n+1) hd
        simp only [direct,e,unchanged,if_neg hp,Nat.add_zero]
      · have ix := index_bound (show n≤710000 by omega)
        rw [direct, direct, unchanged, e, raw_succ _ ix]
        have hh := flag_correct _ ix
        rw [whose] at hh
        by_cases hp : (n+1).Prime
        · simp [hp,hh.mpr hp,Nat.add_right_comm]
        · simp [hp, Bool.eq_false_iff.mpr (hp ∘ hh.mp)]

def prime (n : ℕ) : Bool :=
  if n ≤ 5 then decide n.Prime else
    let j := index (n-1)
    if number j = n then (word (j/128)).testBit (j%128) else false

theorem prime_ok (n : ℕ) (hn : n ≤ 710000) : prime n = true ↔ n.Prime := by
  simp only [prime]
  split_ifs with hsmall hnum
  · simp
  · have hj := index_bound (show n-1 ≤ 710000 by omega)
    exact (flag_correct _ hj).trans (by rw [hnum])
  · simp only [Bool.false_eq_true, false_iff]
    have e : n-1+1 = n := by omega
    rcases wheel_step (n-1) with ⟨_,ht⟩ | ⟨_,ht⟩
    · rw [e] at ht
      exact skips_composite (by omega) ht
    · rw [e] at ht
      exact (hnum ht).elim

/-- Direct ranks for the small arguments used most often in the Meissel recurrence. -/
private def tinyPacket (i : ℕ) : ℕ := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7c1e0781e0781e0781e0781e0781e0781e0781d0741d0741c0701b06c1b06c1a0681906419064180601806018060180601705c1705c1705c1605816058150541505415054140501304c1304c120481204812048110441004010040100400f03c0f03c0f03c0e0380e0380d0340c0300c0300b02c0b02c0b02c0a02809024090240902408020080200701c06018060180501404010040100300c020080100000 else (if i < 2 then 0xd8360d8360d8350d4350d4350d4350d4350d4340d0330cc330cc330cc320c8320c8310c4300c0300c02f0bc2f0bc2f0bc2f0bc2f0bc2f0bc2e0b82e0b82e0b82e0b82e0b82e0b82d0b42c0b02c0b02b0ac2a0a82a0a82a0a82a0a82a0a8290a4280a0280a0280a02709c2709c2709c26098260982509425094250942409024090240902308c2208822088220882208822088210842008020080200801f07c1f else 0x1304b12c4b12c4a1284a1284a128491244912449124481204812048120481204711c4711c4711c46118461184511444110441104411044110441104310c4310c4310c421084210842108421084210842108421084110441104401003f0fc3f0fc3e0f83e0f83e0f83e0f83e0f83e0f83e0f83d0f43d0f43d0f43d0f43d0f43c0f03b0ec3b0ec3a0e83a0e83a0e8390e4380e0380e0380e0370dc370dc370dc36)) else (if i < 5 then (if i < 4 then 0x184611846018060180601805f17c5f17c5e1785e1785e1785e1785d1745d1745c1705c1705c1705c1705b16c5b16c5b16c5b16c5b16c5b16c5a1685a1685916458160581605715c5715c5715c5715c56158561585615855154551545415054150541505314c52148521485214852148521485114450140501405014050140501404f13c4f13c4f13c4f13c4e1384e1384d1344d1344d1344d1344c1304c1304c else 0x1cc731cc731cc731cc731cc721c8721c8721c8721c8721c8721c8711c4701c0701c06f1bc6f1bc6f1bc6e1b86e1b86e1b86d1b46c1b06c1b06c1b06b1ac6b1ac6b1ac6a1a86a1a86a1a86a1a86a1a8691a4691a4691a4681a06719c6719c6719c66198661986619865194651946519465194651946419064190641906318c6318c6318c6318c6318c6318c6318c6318c6318c621886118461184611846118461) else (if i < 6 then 0x21c8721c8721c8721c8621886218852148521485214842108421084210842108320c8320c822088220882208812048120481204802008020080200802007f1fc7f1fc7f1fc7f1fc7f1fc7e1f87e1f87e1f87e1f87d1f47d1f47d1f47d1f47d1f47c1f07c1f07c1f07c1f07b1ec7b1ec7b1ec7a1e87a1e8791e4791e4791e4791e4791e4791e4781e0771dc771dc771dc761d8761d8761d8751d4751d4741d073 else 0x2689a2689a2689a2689a2689926499264982609725c9725c962589625896258962589625896258962589525495254942509324c9324c922489224892248922489224892248922489124491244912449124491244902408f23c8f23c8e2388d2348d2348d2348d2348d2348c2308b22c8b22c8b22c8b22c8b22c8b22c8a2288a2288a2288a2288a22889224892248922489224892248922489224882208822087))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x2b0ac2b0ab2acaa2a8aa2a8aa2a8a92a4a92a4a82a0a82a0a82a0a82a0a82a0a82a0a729ca729ca729ca6298a6298a6298a6298a5294a5294a5294a4290a4290a4290a328ca328ca2288a2288a2288a2288a2288a2288a2288a1284a1284a1284a0280a0280a02809f27c9f27c9e2789e2789e2789e2789d2749d2749d2749d2749d2749c2709c2709c2709c2709b26c9b26c9a2689a2689a2689a2689a2689a else 0x2f8bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bd2f4bc2f0bc2f0bc2f0bb2ecbb2ecbb2ecba2e8ba2e8ba2e8ba2e8b92e4b92e4b92e4b82e0b82e0b82e0b72dcb72dcb62d8b52d4b52d4b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b42d0b32ccb32ccb32ccb22c8b12c4b12c4b12c4b12c4b12c4b02c0af2bcaf2bcaf2bcaf2bcaf2bcae2b8ae2b8ae2b8ad2b4ac2b0ac2b0ac2b0ac) else (if i < 10 then 0x33cce338cd334cd334cd334cd334cd334cd334cd334cd334cd334cc330cc330cc330cc330cc330cb32ccb32ccb32ccb32ccb32ccb32cca328ca328ca328c9324c8320c8320c8320c731cc731cc731cc6318c6318c5314c5314c5314c5314c5314c5314c4310c4310c4310c4310c330cc330cc330cc2308c2308c2308c1304c1304c1304c1304c1304c0300c0300c0300c0300bf2fcbf2fcbf2fcbf2fcbf2fcbe else 0x378de378de378de378de378dd374dd374dd374dd374dd374dd374dd374dd374dd374dc370dc370dc370dc370db36cdb36cdb36cda368da368da368d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d9364d8360d8360d8360d735cd6358d6358d6358d6358d6358d6358d5354d5354d4350d334cd334cd2348d2348d2348d1344d0340d0340d0340cf33ccf)) else (if i < 13 then (if i < 12 then 0x3c8f23c8f23c8f13c4f13c4f13c4f13c4f03c0f03c0f03c0f03c0f03c0f03c0ef3bcef3bcef3bcef3bcef3bcef3bcee3b8ee3b8ee3b8ed3b4ed3b4ec3b0eb3aceb3acea3a8e93a4e93a4e93a4e93a4e93a4e83a0e83a0e83a0e83a0e83a0e83a0e739ce739ce739ce6398e5394e5394e4390e4390e4390e4390e338ce338ce338ce2388e2388e1384e0380e0380df37cdf37cdf37cdf37cdf37cdf37cdf37cde else 0x4150441104411044110340d0340d0340d0340d0340d0340d0340d0340d0340d0340d024090240902409024090240901405014050140500400ff3fcff3fcff3fcfe3f8fe3f8fd3f4fc3f0fc3f0fc3f0fb3ecfb3ecfa3e8fa3e8fa3e8fa3e8fa3e8fa3e8fa3e8f93e4f93e4f83e0f83e0f83e0f83e0f73dcf73dcf63d8f63d8f63d8f63d8f53d4f53d4f53d4f43d0f43d0f33ccf33ccf33ccf23c8f23c8f23c8f2) else (if i < 14 then 0x459164591545514451144511344d1344d1344d1244912449124491244912449124491244912449124491144511445114451044110441104410f43d0f43d0f43d0e4390e4390e4390e4390d4350d4350d4350d4350d4350c4310b42d0b42d0b42d0b42d0b42d0b42d0a4290a4290a4290a4290a4290942508421084210741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d064190541505 else 0x4952549525495254952449124491244912348d2348d2348d2248922489224892248922489224892148521485214852148521485204811f47d1f47d1e4791d4751d4751c4711c4711c4711b46d1b46d1b46d1b46d1b46d1b46d1b46d1a4691a4691a4691a4691a4691a4691a4691a469194651946519465194651846118461184611846118461184611745d1745d1745d1745d1745d1645916459164591645916)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x4d5354d5354d5354d5354d5344d1344d1344d1344d1344d1334cd324c9324c9324c9324c9324c9314c5314c5314c5304c1304c1304c1304c12f4bd2f4bd2e4b92d4b52d4b52c4b12c4b12c4b12b4ad2b4ad2b4ad2b4ad2a4a92a4a92a4a9294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5284a12749d2749d2749d2749d2749d2749d2749d2749d26499254952549525495254952549525 else (if i < 17 then 0x519465194651946519465194651946519465194551545515455154551544511445114451144511445114350d4250942509415054150541505405013f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3f4fd3e4f93d4f53d4f53d4f53d4f53d4f53d4f53c4f13c4f13c4f13c4f13c4f13b4ed3a4e93a4e9394e5384e1384e1384e1384e1384e1384e1374dd374dd374dd364d9364d9364d9364d9364d9354d5354d535 else 0x55956559565595655955555555555455154551545515354d5354d5354d525495254952549525495154551545505414f53d4f53d4f53d4f53d4f53d4f53d4f53d4f53d4e5394e5394e5394e5394d5354d5354c5314b52d4b52d4b52d4b52d4b52d4b52d4b52d4b52d4a5294a5294a5294a52949525495254952548521485214751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4751d4651946)) else (if i < 20 then (if i < 19 then 0x5a1685a1685a1685a1685a16759d6759d6759d6659966599665996559565595655956559565595655956459164591645916358d6358d6258962589625896158560581605815f57d5f57d5f57d5e5795e5795e5795e5795e5795e5795e5795d5755d5755d5755c5715c5715b56d5b56d5b56d5a56959565595655956558561585615856158561585615856158561585615856158561585615755d565595655956 else 0x5dd775dd765d9765d9765d9755d5745d1745d1745d1735cd735cd725c9725c9725c9725c9715c5715c5715c5715c5715c5705c1705c1705c1705c1705c1705c1705c1705c1705c16f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6e5b96e5b96d5b56d5b56d5b56c5b16c5b16c5b16c5b16b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5a96a5a96a5a9695a5695a5685a1685a168) else (if i < 21 then 0x61985615856158461184611846118360d8360d8360d826098260982609826098160581605806017f5fd7f5fd7f5fd7f5fd7f5fd7e5f97e5f97e5f97e5f97e5f97e5f97e5f97d5f57d5f57d5f57d5f57d5f57d5f57c5f17c5f17b5ed7b5ed7b5ed7b5ed7a5e97a5e97a5e97a5e97a5e97a5e97a5e97a5e9795e5785e1785e1785e1785e1785e1785e1775dd775dd775dd775dd775dd775dd775dd775dd775dd77 else 0x665996659966599665996659966599665986619765d9765d966599665996659956559465194651946519465194651946519364d9364d9364d9364d9364d926499264992649926499264992649926499164591645906419064190641906418f63d8f63d8f63d8f63d8f63d8e6398d6358d6358d6358d6358d6358c6318c6318c6318b62d8a6298a629896258962589625896258862188621886218761d8761d86))) else (if i < 26 then (if i < 24 then (if i < 23 then 0x6a1a86a1a86a1a769da769da769da769da769da769da6699a6699a6699a6699a6699a5695a5695a5695a5695a4691a4691a4691a368da368da368da2689a2689a2689a2689a2689a1685a1685a1685a1685a0681a0681a0681a0681a0681a0681a0681a0681a06819f67d9f67d9e6799e6799e6799d6759d6759d6759d6759c6719c6719c6719b66d9b66d9a6699a6699a6699a6699a6699a6699a6699966599 else 0x6ddb76ddb76ddb66d9b66d9b66d9b56d5b56d5b56d5b56d5b56d5b56d5b46d1b46d1b46d1b46d1b36cdb36cdb26c9b26c9b26c9b26c9b26c9b26c9b26c9b16c5b16c5b06c1b06c1b06c1b06c1af6bdaf6bdaf6bdaf6bdaf6bdae6b9ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ac6b1ab6adab6adab6adaa6a9aa6a9aa6a9a96a5a96a5a86a1a86a1a86a1a86a1a8) else (if i < 25 then 0x711c4711c4711c4711c4711c370dc370dc2709c2709c2709c1705c1705c1705c1705c1705c1705c0701bf6fdbf6fdbe6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9be6f9bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bd6f5bc6f1bb6edbb6edbb6edbb6edbb6edba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9ba6e9b96e5b96e5b96e5b86e1b86e1b76ddb76ddb76ddb7 else 0x751d4751d4751d374dd374dd2749d2749d2749d1745d1745d1745d0741d0741d0741cf73dce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cd735cd735cd735cd735cd735cd735cc731cb72dcb72dca729c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c9725c8721c8721c8721c8721c771dc771dc6719c6719c6719c6719c5715c5715c5715c4711c4)) else (if i < 28 then (if i < 27 then 0x789e2789e2789e2789e1785e1785e1785e1785e1785e1785e1785e1785e0781e0781e0781e0781e0781e0781e0781e0781e0781e0781df77ddf77ddf77dde779de779de779de779de779de779de779de779dd775dc771dc771dc771dc771dc771dc771dc771dc771db76dda769da769da769da769da769d9765d8761d8761d8761d8761d8761d8761d775dd775dd6759d6759d6759d6759d6759d6759d5755d4 else 0x7d9f57d5f47d1f47d1f47d1f47d1f47d1f37cdf37cdf37cdf37cdf37cdf37cdf27c9f17c5f17c5f17c5f17c5f17c5f07c1f07c1f07c1ef7bdee7b9ee7b9ee7b9ed7b5ed7b5ec7b1eb7adeb7adeb7adeb7adeb7adea7a9ea7a9ea7a9e97a5e97a5e97a5e97a5e97a5e97a5e87a1e87a1e87a1e87a1e779de779de779de779de779de779de779de779de779de779de779de6799e5795e5795e4791e378de378de2) else (if i < 29 then 0x81a0681a0581605816058160581604812048120380e0380e0380e0280a0280a0280a0280a0280a0280a0280a018060180600801ff7fdff7fdff7fdff7fdff7fdff7fdfe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fe7f9fd7f5fd7f5fd7f5fc7f1fc7f1fc7f1fb7edfb7edfb7edfb7edfa7e9fa7e9fa7e9f97e5f97e5f87e1f87e1f87e1f77ddf77ddf77ddf77ddf77ddf77ddf77ddf67d9f67d9f67d9f67d9f6 else 0x8521485214852148521384e1384e1384e1384e1384e1284a1184611846118461184611846118461184611846118461084210842108420f83e0f83e0e83a0e83a0e83a0e83a0e83a0e83a0e83a0d8360d8360d8360d8360d8360c8320b82e0b82e0b82e0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0a82a0982609826098260882208822088220781e0781e0781e0781e0681a0681a0681a06)))))
private def tiny (n : ℕ) : ℕ := (tinyPacket (n/128) >>> (10*(n%128))) % 1024
private def checkTiny (n : ℕ) : Bool := tiny n == direct n

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
section
private def t0 : PLift (good checkTiny 0 480) := ⟨by unfold good; decide +kernel⟩
private def t480 : PLift (good checkTiny 480 480) := ⟨by unfold good; decide +kernel⟩
private def t960 : PLift (good checkTiny 960 480) := ⟨by unfold good; decide +kernel⟩
private def t1440 : PLift (good checkTiny 1440 480) := ⟨by unfold good; decide +kernel⟩
private def t1920 : PLift (good checkTiny 1920 480) := ⟨by unfold good; decide +kernel⟩
private def t2400 : PLift (good checkTiny 2400 480) := ⟨by unfold good; decide +kernel⟩
private def t2880 : PLift (good checkTiny 2880 480) := ⟨by unfold good; decide +kernel⟩
private def t3360 : PLift (good checkTiny 3360 480) := ⟨by unfold good; decide +kernel⟩
private theorem tiny_ok : good checkTiny 0 3840 := (join_good checkTiny 0 1920 1920 (join_good checkTiny 0 960 960 (join_good checkTiny 0 480 480 t0.down t480.down) (join_good checkTiny 960 480 480 t960.down t1440.down)) (join_good checkTiny 1920 960 960 (join_good checkTiny 1920 480 480 t1920.down t2400.down) (join_good checkTiny 2880 480 480 t2880.down t3360.down)))
end

def fast (n : ℕ) : ℕ := if n < 3840 then tiny n else direct n

theorem fast_correct (n : ℕ) (hn : n ≤ 710000) : fast n = Nat.primeCounting n := by
  rw [← direct_correct n hn, fast]
  split_ifs with h
  · exact beq_iff_eq.mp (of_good checkTiny tiny_ok h)
  · rfl

end WheelTableA10425
