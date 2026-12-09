import Mathlib
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
Numeric certificates for the four finite ruler bands in the dyadic Erdős 39 construction.
The table gives (running offset, required cardinality), indexed by the actual scale.
Only 114 small table rows are enumerated. The integer ruler intervals are never enumerated.
-/
namespace Erdos39.BandNumbers

private def runTable : Array (ℕ × ℕ) := #[
  -- Scales 0 through 22
  (0, 1), (0, 1), (0, 1),
  (0, 1), (0, 1), (0, 1),
  (0, 1), (0, 1), (0, 1),
  (0, 1), (0, 1), (0, 1),
  (0, 1), (0, 1), (0, 1),
  (0, 1), (0, 1), (0, 2),
  (0, 2), (0, 2), (0, 3),
  (0, 3), (0, 4),
  -- Scales 23 through 28
  (0, 5), (5, 7), (12, 8),
  (20, 11), (31, 14), (45, 19),
  -- Scales 29 through 41
  (0, 25), (25, 32), (57, 43),
  (100, 57), (157, 76), (233, 102),
  (335, 136), (471, 182), (653, 244),
  (897, 328), (1225, 442), (1667, 595),
  (2262, 803),
  -- Scales 42 through 66
  (0, 1084), (1084, 1465), (2549, 1983),
  (4532, 2686), (7218, 3641), (10859, 4941),
  (15800, 6711), (22511, 9123), (31634, 12410),
  (44044, 16894), (60938, 23015), (83953, 31374),
  (115327, 42800), (158127, 58422), (216549, 79797),
  (296346, 109057), (405403, 149131), (554534, 204045),
  (758579, 279330), (1037909, 382591), (1420500, 524288),
  (1944788, 718817), (2663605, 985989), (3649594, 1353086),
  (5002680, 1857685),
  -- Scales 67 through 113
  (0, 2551566), (2551566, 3506096), (6057662, 4819680),
  (10877342, 6628036), (17505378, 9118411), (26623789, 12549211),
  (39173000, 17277159), (56450159, 23794833), (80244992, 32782600),
  (113027592, 45180459), (158208051, 62287465), (220495516, 85899346),
  (306394862, 118499029), (424893891, 163520469), (588414360, 225714075),
  (814128435, 311652956), (1125781391, 430434397), (1556215788, 594652044),
  (2150867832, 821743563), (2972611395, 1135859120), (4108470515, 1570452475),
  (5678922990, 2171874821), (7850797811, 3004360355), (10855158166, 4156943773),
  (15012101939, 5753060030), (20765161969, 7963868739), (28729030708, 11026751511),
  (39755782219, 15270994831), (55026777050, 21153455710), (76180232760, 29308098367),
  (105488331127, 40614807626), (146103138753, 56294995343), (202398134096, 78044452414),
  (280442586510, 108217984126), (388660570636, 150086051290), (538746621926, 208191550822),
  (746938172748, 288845880841), (1035784053589, 400818763561), (1436602817150, 556297639316),
  (1992900456466, 772222158329), (2765122614795, 1072140673770), (3837263288565, 1488793265247),
  (5326056553812, 2067706086365), (7393762640177, 2872193639905), (10265956280082, 3990321354860),
  (14256277634942, 5544597879189), (19800875514131, 7705468942187)]

def offset (j : ℕ) : ℕ := (runTable[j]?.getD (0, 0)).1

def count (j : ℕ) : ℕ := (runTable[j]?.getD (0, 0)).2

def modulus (j : ℕ) : ℕ :=
  if j ≤ 28 then 67 else if j ≤ 41 then 3067 else if j ≤ 66 then 6860389
  else 27506344456337

def diameterBound (j : ℕ) : ℕ :=
  if j ≤ 28 then 2413 else if j ≤ 41 then 4918589 else if j ≤ 66 then 25488864554212
  else 423898565842729516379190456

def ruler (p x : ℕ) : ℕ := 2 * p * x + x ^ 2 % p

def span (j : ℕ) : ℕ :=
  ruler (modulus j) (offset j + (count j - 1)) - ruler (modulus j) (offset j)

abbrev RowBounds (j : ℕ) : Prop :=
  0 < count j ∧
  (count j - 1) ^ 2 * (j + 2) ^ 4 < 2 ^ j ∧ 2 ^ j ≤ count j ^ 2 * (j + 2) ^ 4 ∧
  offset j + count j ≤ modulus j ∧ span j < 2 ^ j ∧ span j ≤ diameterBound j

private theorem all_rows : ∀ i : Fin 91, RowBounds (23 + i.val) := by
  decide +kernel

theorem row_bounds (j : ℕ) (hlo : 23 ≤ j) (hhi : j ≤ 113) : RowBounds j := by
  let t : Fin 91 := ⟨j - 23, by omega⟩
  have h : 23 + t.val = j := by dsimp [t]; omega
  exact h ▸ all_rows t

private theorem all_adjacent : ∀ i : Fin 90, let j := 23 + i.val
    modulus j = modulus (j + 1) → offset j + count j = offset (j + 1) := by
  decide +kernel

theorem adjacent (j : ℕ) (hlo : 23 ≤ j) (hhi : j < 113)
    (hband : modulus j = modulus (j + 1)) :
    offset j + count j = offset (j + 1) := by
  let t : Fin 90 := ⟨j - 23, by omega⟩
  have h : 23 + t.val = j := by dsimp [t]; omega
  have step := all_adjacent t
  change modulus (23 + t.val) = modulus (23 + t.val + 1) →
    offset (23 + t.val) + count (23 + t.val) = offset (23 + t.val + 1) at step
  rw [h] at step
  exact step hband

private theorem modulus_mono : Monotone modulus := by
  intro i j hij
  unfold modulus
  split_ifs <;> omega

theorem same_band_order (i : ℕ) (hi : 23 ≤ i) :
    ∀ j : ℕ, i < j → j ≤ 113 → modulus i = modulus j → offset i + count i ≤ offset j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hij hj heq
    have h₁ := modulus_mono (show i ≤ j by omega)
    have h₂ := modulus_mono (Nat.le_succ j)
    change modulus j ≤ modulus (j + 1) at h₂
    change modulus i = modulus (j + 1) at heq
    have hsame : modulus j = modulus (j + 1) := by omega
    have hstep := adjacent j (by omega) (by omega) hsame
    by_cases h : i = j
    · subst j
      exact hstep.le
    · have hprev := ih (by omega) (by omega) (by omega)
      omega

theorem earlier_band_clearance {i j : ℕ} (hij : i < j)
    (hne : modulus i ≠ modulus j) : diameterBound i < modulus j := by
  simp only [diameterBound, modulus] at *
  split_ifs at * <;> omega

theorem seed_clearance (j : ℕ) : 29 < modulus j := by
  unfold modulus
  split_ifs <;> decide

theorem last_size : count 113 = 7705468942187 := by decide +kernel

theorem prime_2 : Nat.Prime 2 := by norm_num
theorem prime_3 : Nat.Prime 3 := by norm_num
theorem prime_5 : Nat.Prime 5 := by norm_num
theorem prime_7 : Nat.Prime 7 := by norm_num
theorem prime_11 : Nat.Prime 11 := by norm_num
theorem prime_67 : Nat.Prime 67 := by norm_num
theorem prime_71 : Nat.Prime 71 := by norm_num
theorem prime_199 : Nat.Prime 199 := by norm_num
theorem prime_569 : Nat.Prime 569 := by norm_num
theorem prime_3067 : Nat.Prime 3067 := by norm_num
theorem prime_3529 : Nat.Prime 3529 := by norm_num

theorem prime_571699 : Nat.Prime 571699 := by
  apply lucas_primality 571699 (7 : ZMod 571699)
  · change (7 : ZMod 571699) ^ 571698 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (3 * (3 * (3 * (3 * 3529))))) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_3529] at hd
    have cases_q : q = 2 ∨ q = 3 ∨ q = 3529 := by tauto
    rcases cases_q with h | h | h
    · subst q
      change (7 : ZMod 571699) ^ 285849 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (7 : ZMod 571699) ^ 190566 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (7 : ZMod 571699) ^ 162 ≠ 1
      reduce_mod_char <;> decide

theorem prime_6860389 : Nat.Prime 6860389 := by
  apply lucas_primality 6860389 (10 : ZMod 6860389)
  · change (10 : ZMod 6860389) ^ 6860388 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (2 * (3 * 571699))) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_571699] at hd
    have cases_q : q = 2 ∨ q = 3 ∨ q = 571699 := by tauto
    rcases cases_q with h | h | h
    · subst q
      change (10 : ZMod 6860389) ^ 3430194 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 6860389) ^ 2286796 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 6860389) ^ 12 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1689931 : Nat.Prime 1689931 := by
  apply lucas_primality 1689931 (10 : ZMod 1689931)
  · change (10 : ZMod 1689931) ^ 1689930 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (3 * (3 * (3 * (5 * (11 * 569)))))) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_569] at hd
    have cases_q : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 569 := by tauto
    rcases cases_q with h | h | h | h | h
    · subst q
      change (10 : ZMod 1689931) ^ 844965 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 1689931) ^ 563310 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 1689931) ^ 337986 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 1689931) ^ 153630 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (10 : ZMod 1689931) ^ 2970 ≠ 1
      reduce_mod_char <;> decide

theorem prime_1439821213 : Nat.Prime 1439821213 := by
  apply lucas_primality 1439821213 (2 : ZMod 1439821213)
  · change (2 : ZMod 1439821213) ^ 1439821212 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (2 * (3 * (71 * 1689931)))) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_71, Nat.prime_dvd_prime_iff_eq hq prime_1689931] at hd
    have cases_q : q = 2 ∨ q = 3 ∨ q = 71 ∨ q = 1689931 := by tauto
    rcases cases_q with h | h | h | h
    · subst q
      change (2 : ZMod 1439821213) ^ 719910606 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (2 : ZMod 1439821213) ^ 479940404 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (2 : ZMod 1439821213) ^ 20279172 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (2 : ZMod 1439821213) ^ 852 ≠ 1
      reduce_mod_char <;> decide

theorem prime_8638927279 : Nat.Prime 8638927279 := by
  apply lucas_primality 8638927279 (6 : ZMod 8638927279)
  · change (6 : ZMod 8638927279) ^ 8638927278 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (3 * 1439821213)) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_1439821213] at hd
    have cases_q : q = 2 ∨ q = 3 ∨ q = 1439821213 := by tauto
    rcases cases_q with h | h | h
    · subst q
      change (6 : ZMod 8638927279) ^ 4319463639 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (6 : ZMod 8638927279) ^ 2879642426 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (6 : ZMod 8638927279) ^ 6 ≠ 1
      reduce_mod_char <;> decide

theorem prime_27506344456337 : Nat.Prime 27506344456337 := by
  apply lucas_primality 27506344456337 (3 : ZMod 27506344456337)
  · change (3 : ZMod 27506344456337) ^ 27506344456336 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ (2 * (2 * (2 * (2 * (199 * 8638927279))))) at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_199, Nat.prime_dvd_prime_iff_eq hq prime_8638927279] at hd
    have cases_q : q = 2 ∨ q = 199 ∨ q = 8638927279 := by tauto
    rcases cases_q with h | h | h
    · subst q
      change (3 : ZMod 27506344456337) ^ 13753172228168 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (3 : ZMod 27506344456337) ^ 138222836464 ≠ 1
      reduce_mod_char <;> decide
    · subst q
      change (3 : ZMod 27506344456337) ^ 3184 ≠ 1
      reduce_mod_char <;> decide

theorem prime_modulus (j : ℕ) : Nat.Prime (modulus j) := by
  unfold modulus
  split_ifs <;> first | exact prime_67 | exact prime_3067 | exact prime_6860389 | exact prime_27506344456337

end Erdos39.BandNumbers
