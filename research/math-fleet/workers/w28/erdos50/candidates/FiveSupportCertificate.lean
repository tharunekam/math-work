import Mathlib

open scoped BigOperators

namespace MathFleet.W28.FiveSupport

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def sieve (p : ℕ) : Bool := decide (
  p ≠ 3 ∧ p ≠ 5 ∧
  (p = 3 ∨ p % 3 ≠ 0) ∧ (p = 5 ∨ p % 5 ≠ 0) ∧
  (p = 7 ∨ p % 7 ≠ 0) ∧ (p = 11 ∨ p % 11 ≠ 0) ∧
  (p = 13 ∨ p % 13 ≠ 0) ∧ (p = 17 ∨ p % 17 ≠ 0) ∧
  (p = 19 ∨ p % 19 ≠ 0))

def candidates (r : ℕ) : List ℕ :=
  ((List.range 9).flatMap fun i =>
    (List.range 5).flatMap fun e =>
      (List.range (if r = 1 then 1 else 4)).map fun f =>
        1 + 2 ^ (i + 1) * 5 ^ e * r ^ f).filter sieve

def boxProduct (r : ℕ) : ℚ :=
  let ps := candidates r
  ((((ps.map (fun p => p - 1)).prod : ℕ) : ℚ) / ((ps.prod : ℕ) : ℚ))

def segment (x : ℚ) (u n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, x^(u+i)

def envelope (x : ℚ) (u : ℕ) : ℚ := x^u/(1-x)

def strip (z : ℚ) (a e f A E F : ℕ) : ℚ :=
  segment (1/2) a A * segment (1/5) e E * segment z f F

def stripBudget (z : ℚ) (a e f : ℕ) : ℚ :=
  envelope (1/2) a * envelope (1/5) e * envelope z f

def exterior (z : ℚ) : ℚ :=
  stripBudget z 10 0 0 + stripBudget z 1 5 0 + stripBudget z 1 0 4

def tail (r : ℕ) : ℚ := exterior (if r = 1 then 0 else 1/(r:ℚ))

def reciprocal (r : ℕ) : ℚ :=
  ((candidates r).map (fun p => (1:ℚ)/(p:ℚ))).sum + tail r

def lower (r : ℕ) : ℚ := boxProduct r * (1 - tail r)

def ratioBound (r : ℕ) : ℚ :=
  if 19 ≤ r then lower 1 * (1 - 5/72) else lower r

def third (r : ℕ) : Prop :=
  r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ 19 ≤ r

/-- Every prime outside the two explicitly omitted values survives the sieve. -/
theorem sieve_prime (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    sieve p = true := by
  have ok (q : ℕ) (hq : 2 ≤ q) : p = q ∨ p % q ≠ 0 := by
    by_cases h : p % q = 0
    · exact Or.inl (((Nat.dvd_prime_two_le hp hq).1 (Nat.dvd_of_mod_eq_zero h)).symm)
    · exact Or.inr h
  unfold sieve
  apply decide_eq_true
  exact ⟨h3, h5, ok 3 (by decide), ok 5 (by decide), ok 7 (by decide),
    ok 11 (by decide), ok 13 (by decide), ok 17 (by decide), ok 19 (by decide)⟩

/-- A geometric budget from u onward, valid for every finite tail length. -/
theorem geometric_budget (x : ℚ) (u n : ℕ) (hx : 0 ≤ x) (hlt : x < 1) :
    (∑ i ∈ Finset.range n, x^(u+i)) ≤ x^u/(1-x) := by
  have hsum : (∑ i ∈ Finset.range n, x^(u+i)) * (1-x) =
      x^u - x^(u+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, Nat.add_succ, pow_succ]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hlt)).2
  rw [hsum]
  linarith [pow_nonneg hx (u+n)]

theorem strip_le (z : ℚ) (a e f A E F : ℕ) (hz : 0 ≤ z) (hz' : z < 1) :
    strip z a e f A E F ≤ stripBudget z a e f := by
  have sn (x : ℚ) (u n : ℕ) (hx : 0 ≤ x) : 0 ≤ segment x u n :=
    Finset.sum_nonneg (fun _ _ => pow_nonneg hx _)
  have en (x : ℚ) (u : ℕ) (hx : 0 ≤ x) (hx' : x < 1) : 0 ≤ envelope x u :=
    div_nonneg (pow_nonneg hx _) (sub_pos.mpr hx').le
  have h2 : segment (1/2) a A ≤ envelope (1/2) a :=
    geometric_budget _ _ _ (by norm_num) (by norm_num)
  have h5 : segment (1/5) e E ≤ envelope (1/5) e :=
    geometric_budget _ _ _ (by norm_num) (by norm_num)
  have hzseg : segment z f F ≤ envelope z f := geometric_budget _ _ _ hz hz'
  have h2n : 0 ≤ envelope (1/2) a := en _ _ (by norm_num) (by norm_num)
  have h5n : 0 ≤ envelope (1/5) e := en _ _ (by norm_num) (by norm_num)
  have h25 := mul_le_mul h2 h5 (sn _ _ _ (by norm_num)) h2n
  exact mul_le_mul h25 hzseg (sn _ _ _ hz) (mul_nonneg h2n h5n)

/-- Three strips cover the exterior of 1..9 by 0..4 by 0..3.
    Each length is arbitrary, including zero. -/
theorem exterior_budget (z : ℚ) (A E F : ℕ) (hz : 0 ≤ z) (hz' : z < 1) :
    strip z 10 0 0 A E F + strip z 1 5 0 A E F + strip z 1 0 4 A E F ≤ exterior z :=
  add_le_add (add_le_add (strip_le _ _ _ _ _ _ _ hz hz')
    (strip_le _ _ _ _ _ _ _ hz hz')) (strip_le _ _ _ _ _ _ _ hz hz')

theorem pure_reciprocal : reciprocal 1 < (201:ℚ)/1000 := by decide +kernel

theorem pure_bound : (813:ℚ)/1000 < lower 1 := by decide +kernel

theorem mixed_budget (r : ℕ) (hr : 19 ≤ r) :
    (5:ℚ)/(4*((r:ℚ)-1)) ≤ 5/72 := by
  have hrq : (19:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ) < 4*((r:ℚ)-1)) (by norm_num)).2
  linarith

theorem all_mixed (r A E F : ℕ) (hr : 19 ≤ r) :
    strip (1/(r:ℚ)) 1 0 1 A E F ≤ 5/72 := by
  have hrq : (19:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
  have hrpos : (0:ℚ) < (r:ℚ) := by linarith
  have hz : (1:ℚ)/(r:ℚ) ≤ 1/19 := by
    apply (div_le_div_iff₀ hrpos (by norm_num : (0:ℚ) < 19)).2
    linarith
  have hz' : (1:ℚ)/(r:ℚ) < 1 := by linarith
  have hdiv : ((1:ℚ)/(r:ℚ))/(1-1/(r:ℚ)) ≤ 1/18 := by
    apply (div_le_iff₀ (sub_pos.mpr hz')).2
    linarith
  calc
    _ ≤ stripBudget (1/(r:ℚ)) 1 0 1 :=
      strip_le _ _ _ _ _ _ _ (by positivity) hz'
    _ = (5/4:ℚ) * ((1/(r:ℚ))/(1-1/(r:ℚ))) := by norm_num [stripBudget, envelope]
    _ ≤ (5/4:ℚ) * (1/18) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = _ := by norm_num

theorem third_bound (r : ℕ) (hr : third r) :
    (271:ℚ)/360 < ratioBound r := by
  rcases hr with h | h | h | h | h
  · subst r
    decide +kernel
  · subst r
    decide +kernel
  · subst r
    decide +kernel
  · subst r
    decide +kernel
  · rw [ratioBound, if_pos h]
    decide +kernel

/-- v represents φ(m). The Euler-product comparison is an explicit hypothesis. -/
theorem no_solution (r m N v : ℕ) (hr : r = 1 ∨ third r)
    (hNv : N = 4*v) (hNm : N = 3*m+1)
    (hsize : if r = 1 then 40 ≤ N else 280 ≤ N)
    (hEuler : ratioBound r * (m:ℚ) ≤ (v:ℚ)) : False := by
  have heq : (4:ℚ)*(v:ℚ) = 3*(m:ℚ)+1 := by
    exact_mod_cast hNv.symm.trans hNm
  rcases hr with h | h
  · subst r
    have hsize' : 40 ≤ N := by simpa using hsize
    have hm : (13:ℚ) ≤ (m:ℚ) := by exact_mod_cast (by omega : 13 ≤ m)
    have hmpos : (0:ℚ) < (m:ℚ) := by linarith
    change lower 1 * (m:ℚ) ≤ (v:ℚ) at hEuler
    have hstrict := (mul_lt_mul_of_pos_right pure_bound hmpos).trans_le hEuler
    linarith only [hstrict, heq, hm]
  · have hr1 : r ≠ 1 := by
      intro he
      subst r
      norm_num [third] at h
    have hsize' : 280 ≤ N := by simpa [hr1] using hsize
    have hm : (93:ℚ) ≤ (m:ℚ) := by exact_mod_cast (by omega : 93 ≤ m)
    have hmpos : (0:ℚ) < (m:ℚ) := by linarith
    have hstrict := (mul_lt_mul_of_pos_right (third_bound r h) hmpos).trans_le hEuler
    linarith only [hstrict, heq, hm]

theorem five_support_certificate :
    (∀ (p : ℕ), p.Prime → p ≠ 3 → p ≠ 5 → sieve p = true) ∧
    (∀ (x : ℚ) (u n : ℕ), 0 ≤ x → x < 1 →
      (∑ i ∈ Finset.range n, x^(u+i)) ≤ x^u/(1-x)) ∧
    (∀ (z : ℚ) (A E F : ℕ), 0 ≤ z → z < 1 →
      strip z 10 0 0 A E F + strip z 1 5 0 A E F + strip z 1 0 4 A E F ≤ exterior z) ∧
    (reciprocal 1 < (201:ℚ)/1000) ∧
    ((813:ℚ)/1000 < lower 1) ∧
    (∀ (r : ℕ), 19 ≤ r → (5:ℚ)/(4*((r:ℚ)-1)) ≤ 5/72) ∧
    (∀ (r A E F : ℕ), 19 ≤ r → strip (1/(r:ℚ)) 1 0 1 A E F ≤ 5/72) ∧
    (∀ (r : ℕ), third r → (271:ℚ)/360 < ratioBound r) ∧
    (∀ (r m N v : ℕ), (r = 1 ∨ third r) → N = 4*v → N = 3*m+1 →
      (if r = 1 then 40 ≤ N else 280 ≤ N) →
      ratioBound r * (m:ℚ) ≤ (v:ℚ) → False) := by
  exact ⟨sieve_prime, geometric_budget, exterior_budget, pure_reciprocal, pure_bound,
    mixed_budget, all_mixed, third_bound, no_solution⟩

end MathFleet.W28.FiveSupport
