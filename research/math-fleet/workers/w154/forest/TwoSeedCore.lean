import Mathlib

/-! Exact finite interval certificates for the two possible colorings of the seven-prime
core, according to whether 13 is known to be in the first seed. The two tables permit
respectively four and eight component assignments. The final theorems start from an
assigned row and its 2-adic budget. The number-theoretic forest supplies those hypotheses. -/
namespace TwoSeedCore

structure Window where
  lowNum : ℕ
  lowDen : ℕ
  highNum : ℕ
  highDen : ℕ
  firstCost : ℕ
  deriving DecidableEq, Repr

/-- These four rows put 3, 5, 7 and 13 in the first forest. The optional components
are {127} and {211,421}. Each cost sums the first forest's known 2-adic valuations. -/
def withThirteen : List Window :=
  [⟨128, 65, 53467, 27136, 7⟩, ⟨54272, 27365, 127, 64, 10⟩,
   ⟨16384, 8255, 421, 212, 14⟩, ⟨6946816, 3475355, 2, 1, 17⟩]

/-- Four more assignments are possible when the component {7,13} may have either color. -/
def allWindows : List Window :=
  [⟨8, 5, 695071, 434176, 3⟩, ⟨3392, 2105, 1651, 1024, 6⟩,
   ⟨1024, 635, 5473, 3392, 10⟩, ⟨434176, 267335, 13, 8, 13⟩] ++ withThirteen

/-- The three flags put {7,13}, {127}, and {211,421}, respectively, in seed U. -/
def colorRow (b c d : Bool) : Window :=
  let i := (if b then 4 else 0) + (if c then 2 else 0) + (if d then 1 else 0)
  (allWindows[i]?).getD ⟨0, 1, 0, 1, 0⟩

def colorWeight (b c d : Bool) : ℚ :=
  (if b then 16/13 else 1) * (if c then 128/127 else 1) * (if d then 424/421 else 1)

/-- All table endpoints and costs are the ones obtained from the four prime components. -/
theorem colorRow_spec (b c d : Bool) :
    let w := colorRow b c d
    w ∈ allWindows ∧ (b = true → w ∈ withThirteen) ∧ 0 < w.lowDen ∧ 0 < w.highDen ∧
    (w.lowNum : ℚ)/w.lowDen = (8/5)*colorWeight b c d ∧
    (w.highNum : ℚ)/w.highDen = 2/colorWeight (!b) (!c) (!d) ∧
    w.firstCost = 3 + (if b then 4 else 0) + (if c then 7 else 0) + (if d then 3 else 0) := by
  cases b <;> cases c <;> cases d <;> decide +kernel

def Fits (w : Window) (x y : ℕ) : Prop :=
  w.lowNum * y < x * w.lowDen ∧ x * w.highDen < w.highNum * y

instance (w : Window) (x y : ℕ) : Decidable (Fits w x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fits_iff_rat (w : Window) (x y : ℕ) (hy : 0 < y)
    (hl : 0 < w.lowDen) (hh : 0 < w.highDen) :
    Fits w x y ↔ (w.lowNum : ℚ) / w.lowDen < (x : ℚ) / y ∧
      (x : ℚ) / y < (w.highNum : ℚ) / w.highDen := by
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have hl' : (0 : ℚ) < w.lowDen := by exact_mod_cast hl
  have hh' : (0 : ℚ) < w.highDen := by exact_mod_cast hh
  rw [div_lt_div_iff₀ hl' hy', div_lt_div_iff₀ hy' hh']
  unfold Fits
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private def goodAt (rows : List Window) (tMin costMin t x : ℕ) : Bool :=
  rows.all fun w => !decide (Fits w x (2 ^ x.log2)) ||
    (decide (tMin ≤ t) && decide (costMin ≤ x.log2 + w.firstCost))

private def scan (rows : List Window) (tMin costMin : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, t, x => goodAt rows tMin costMin t x && scan rows tMin costMin fuel (t+1) (x*53)

private theorem goodAt_sound {rows : List Window} {w : Window} {tMin costMin t x : ℕ}
    (h : goodAt rows tMin costMin t x = true) (hw : w ∈ rows)
    (hf : Fits w x (2 ^ x.log2)) : tMin ≤ t ∧ costMin ≤ x.log2 + w.firstCost := by
  have hr := List.all_eq_true.mp h w hw
  simpa [hf] using hr

private theorem scan_sound {rows : List Window} {w : Window} {tMin costMin : ℕ}
    (hw : w ∈ rows) (fuel start x j : ℕ)
    (hc : scan rows tMin costMin fuel start x = true) (hj : j < fuel)
    (hf : Fits w (x*53^j) (2 ^ (x*53^j).log2)) :
    tMin ≤ start + j ∧ costMin ≤ (x*53^j).log2 + w.firstCost := by
  induction fuel generalizing start x j with
  | zero => omega
  | succ fuel ih =>
    change (goodAt rows tMin costMin start x && scan rows tMin costMin fuel (start+1) (x*53)) = true at hc
    obtain ⟨hnow, hrest⟩ := Bool.and_eq_true_iff.mp hc
    cases j with
    | zero =>
      have hf' : Fits w x (2 ^ x.log2) := by simpa using hf
      simpa using goodAt_sound hnow hw hf'
    | succ j =>
      have hj' : j < fuel := by omega
      have heq : (x*53)*53^j = x*53^(j+1) := by rw [pow_succ]; ac_rfl
      have hnext := ih (start+1) (x*53) j hrest hj' (heq.symm ▸ hf)
      simpa only [heq, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using hnext

/-- Multiplication by 53 advances the binary exponent by five or six. This
avoids re-evaluating `Nat.log2` on large integers inside every kernel test. -/
private def nextExponent (x k : ℕ) : ℕ := if x*53 < 2^(k+6) then k+5 else k+6

private theorem next_range {x k : ℕ} (low : 2^k ≤ x) (high : x < 2^(k+1)) :
    2^(nextExponent x k) ≤ x*53 ∧ x*53 < 2^(nextExponent x k + 1) := by
  rw [pow_succ] at high
  unfold nextExponent
  split
  · rename_i h
    constructor
    · rw [pow_add]
      norm_num
      omega
    · exact h
  · rename_i h
    constructor
    · omega
    · change x*53 < 2^(k+7)
      rw [pow_add]
      norm_num
      omega

private def scanFast (rows : List Window) (tMin costMin : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, t, x, k =>
    (rows.all fun w => !decide (Fits w x (2^k)) ||
      (decide (tMin ≤ t) && decide (costMin ≤ k+w.firstCost))) &&
        scanFast rows tMin costMin n (t+1) (x*53) (nextExponent x k)

private theorem scanFast_eq (rows : List Window) (tMin costMin n t x k : ℕ)
    (low : 2^k ≤ x) (high : x < 2^(k+1)) :
    scanFast rows tMin costMin n t x k = scan rows tMin costMin n t x := by
  induction n generalizing t x k with
  | zero => rfl
  | succ n ih =>
    have hk : x.log2 = k := Nat.log2_eq_log_two.trans (Nat.log_eq_of_pow_le_of_lt_pow low high)
    obtain ⟨l,h⟩ := next_range low high
    simp only [scanFast, scan, goodAt, hk, ih (t+1) (x*53) (nextExponent x k) l h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_all : scan allWindows 82 479 84 0 1 = true := by
  rw [← scanFast_eq allWindows 82 479 84 0 1 0 (by decide) (by decide)]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_thirteen : scan withThirteen 1948 11167 1950 0 1 = true := by
  rw [← scanFast_eq withThirteen 1948 11167 1950 0 1 0 (by decide) (by decide)]
  decide +kernel

private theorem log2_lower {r t b : ℕ} (hrt : r ≤ t) (hc : 2^b ≤ (53:ℕ)^r) :
    b ≤ ((53:ℕ)^t).log2 := by
  by_contra! h
  have ht : (53:ℕ)^r ≤ 53^t := pow_le_pow_right₀ (by norm_num) hrt
  have hu : (53:ℕ)^t < 2^(((53:ℕ)^t).log2+1) := Nat.lt_log2_self
  have hp : ((53:ℕ)^t).log2+1 ≤ b := by omega
  have hq : (2:ℕ)^(((53:ℕ)^t).log2+1) ≤ 2^b := pow_le_pow_right₀ (by norm_num) hp
  exact (not_lt_of_ge (hq.trans (hc.trans ht))) hu

/-- The exact intervals alone exclude all exponents below 82. -/
theorem exponent_floor {w : Window} {t : ℕ} (hw : w ∈ allWindows)
    (hf : Fits w (53^t) (2 ^ (53^t : ℕ).log2)) : 82 ≤ t := by
  by_contra! ht
  have hf' : Fits w (1*53^t) (2 ^ (1*53^t : ℕ).log2) := by simpa using hf
  have h := scan_sound hw 84 0 1 t check_all (by omega) hf'
  omega

/-- When the first seed contains 13, all exponents below 1948 are excluded. -/
theorem exponent_floor_three {w : Window} {t : ℕ} (hw : w ∈ withThirteen)
    (hf : Fits w (53^t) (2 ^ (53^t : ℕ).log2)) : 1948 ≤ t := by
  by_contra! ht
  have hf' : Fits w (1*53^t) (2 ^ (1*53^t : ℕ).log2) := by simpa using hf
  have h := scan_sound hw 1950 0 1 t check_thirteen (by omega) hf'
  omega

/-- Common seven-prime core, without placing {7,13} in the first seed. -/
theorem core_bound {w : Window} {t a : ℕ} (hw : w ∈ allWindows)
    (hf : Fits w (53^t) (2 ^ (53^t : ℕ).log2))
    (hb : (53^t : ℕ).log2 + w.firstCost ≤ a) (ha : a % 4 = 2) :
    82 ≤ t ∧ 469 ≤ (53^t : ℕ).log2 ∧ 482 ≤ a := by
  have h : 82 ≤ t ∧ 479 ≤ a := by
    by_cases ht : t < 84
    · have hf' : Fits w (1*53^t) (2 ^ (1*53^t : ℕ).log2) := by simpa using hf
      have h := scan_sound hw 84 0 1 t check_all ht hf'
      simp only [Nat.zero_add, Nat.one_mul] at h
      exact ⟨h.1, h.2.trans hb⟩
    · have hk : 481 ≤ (53^t : ℕ).log2 := log2_lower (r := 84) (by omega) (by decide +kernel)
      omega
  exact ⟨h.1, log2_lower (r := 82) h.1 (by decide +kernel), by omega⟩

/-- Common seven-prime core when 3 divides a, so 13 is supplied by the first seed. -/
theorem core_bound_three {w : Window} {t a : ℕ} (hw : w ∈ withThirteen)
    (hf : Fits w (53^t) (2 ^ (53^t : ℕ).log2))
    (hb : (53^t : ℕ).log2 + w.firstCost ≤ a) (ha : a % 4 = 2) (h3 : 3 ∣ a) :
    1948 ≤ t ∧ 11157 ≤ (53^t : ℕ).log2 ∧ 11178 ≤ a := by
  have h : 1948 ≤ t ∧ 11167 ≤ a := by
    by_cases ht : t < 1950
    · have hf' : Fits w (1*53^t) (2 ^ (1*53^t : ℕ).log2) := by simpa using hf
      have h := scan_sound hw 1950 0 1 t check_thirteen ht hf'
      simp only [Nat.zero_add, Nat.one_mul] at h
      exact ⟨h.1, h.2.trans hb⟩
    · have hk : 11169 ≤ (53^t : ℕ).log2 := log2_lower (r := 1950) (by omega) (by decide +kernel)
      omega
  exact ⟨h.1, log2_lower (r := 1948) h.1 (by decide +kernel), by omega⟩

end TwoSeedCore
