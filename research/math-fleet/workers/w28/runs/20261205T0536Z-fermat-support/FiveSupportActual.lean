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

namespace MathFleet.W28.FiveSupport

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def factor (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ) / (p:ℚ)

def prodL (l : List ℕ) : ℚ := (l.map factor).prod

def lossL (l : List ℕ) : ℚ := (l.map (fun p => 1-factor p)).sum

def core (r : ℕ) : ℕ := if 19 ≤ r then 1 else r

def mixed (r : ℕ) : ℚ := if 19 ≤ r then 5/72 else 0

def shifted (r a e f : ℕ) : ℕ := 2^a * 5^e * r^f + 1

def slot (r a e f : ℕ) : List ℕ :=
  if r=1 ∧ f≠0 then [] else [shifted r a e f]

def block (r a e f A E F : ℕ) : List ℕ :=
  (List.range A).flatMap fun i =>
    (List.range E).flatMap fun j =>
      (List.range F).flatMap fun k => slot r (a+i) (e+j) (f+k)

def zbase (r : ℕ) : ℚ := if r=1 then 0 else 1/(r:ℚ)

def overflow (r B : ℕ) : List ℕ :=
  (block r 10 0 0 B B B ++ block r 1 5 0 B B B) ++ block r 1 0 4 B B B

theorem factor_bounds (p : ℕ) : 0 ≤ factor p ∧ factor p ≤ 1 := by
  cases p with
  | zero => norm_num [factor]
  | succ p =>
    constructor
    · unfold factor
      positivity
    · simp only [factor, Nat.succ_sub_one, Nat.cast_succ]
      apply (div_le_iff₀ (by positivity : (0:ℚ) < (p:ℚ)+1)).2
      linarith

theorem prodL_nonneg (l : List ℕ) : 0 ≤ prodL l := by
  induction l with
  | nil => norm_num [prodL]
  | cons p l ih =>
    change 0 ≤ factor p * prodL l
    exact mul_nonneg (factor_bounds p).1 ih

theorem lossL_nonneg (l : List ℕ) : 0 ≤ lossL l := by
  induction l with
  | nil => norm_num [lossL]
  | cons p l ih =>
    change 0 ≤ (1-factor p) + lossL l
    exact add_nonneg (sub_nonneg.mpr (factor_bounds p).2) ih

theorem budget_to_prod (l : List ℕ) : 1 - lossL l ≤ prodL l := by
  induction l with
  | nil => norm_num [lossL, prodL]
  | cons p l ih =>
    change 1 - ((1-factor p)+lossL l) ≤ factor p * prodL l
    calc
      _ ≤ factor p * (1-lossL l) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (factor_bounds p).2) (lossL_nonneg l)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (factor_bounds p).1

theorem cover_prod (l : List ℕ) (s : Finset ℕ) (hc : ∀ p ∈ s, p ∈ l) :
    prodL l ≤ ∏ p ∈ s, factor p := by
  induction l generalizing s with
  | nil =>
    have hs : s = ∅ := by
      ext p
      constructor
      · intro hp
        have hn := hc p hp
        simp at hn
      · intro hp
        simp at hp
    simp [hs, prodL]
  | cons q l ih =>
    change factor q * prodL l ≤ ∏ p ∈ s, factor p
    by_cases hq : q ∈ s
    · have hc' : ∀ p ∈ s.erase q, p ∈ l := by
        intro p hp
        obtain ⟨hpq,hps⟩ := Finset.mem_erase.mp hp
        exact (List.mem_cons.mp (hc p hps)).resolve_left hpq
      rw [← Finset.mul_prod_erase s factor hq]
      exact mul_le_mul_of_nonneg_left (ih _ hc') (factor_bounds q).1
    · have hc' : ∀ p ∈ s, p ∈ l := by
        intro p hp
        exact (List.mem_cons.mp (hc p hp)).resolve_left (fun he => hq (he ▸ hp))
      calc
        _ ≤ 1 * prodL l := mul_le_mul_of_nonneg_right (factor_bounds q).2 (prodL_nonneg l)
        _ ≤ _ := by simpa using ih s hc'

theorem list_exact (l : List ℕ) :
    prodL l = ((((l.map (fun p => p-1)).prod : ℕ) : ℚ) / ((l.prod : ℕ) : ℚ)) := by
  induction l with
  | nil => norm_num [prodL]
  | cons p l ih =>
    change factor p * prodL l = _
    rw [ih]
    simp [factor, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem ratio_from_cover (r : ℕ) (s : Finset ℕ) (a b : List ℕ)
    (hcover : ∀ p ∈ s, p ∈ (candidates (core r) ++ a) ++ b)
    (ha : lossL a ≤ tail (core r)) (hb : lossL b ≤ mixed r) :
    ratioBound r ≤ ∏ p ∈ s, factor p := by
  have hi := cover_prod ((candidates (core r) ++ a) ++ b) s hcover
  have h1 : 1-tail (core r) ≤ prodL a := le_trans (by linarith only [ha]) (budget_to_prod a)
  have h2 : 1-mixed r ≤ prodL b := le_trans (by linarith only [hb]) (budget_to_prod b)
  have hm : 0 ≤ 1-mixed r := by unfold mixed; split <;> norm_num
  have hc : prodL (candidates (core r)) = boxProduct (core r) := list_exact _
  have he : ratioBound r = (prodL (candidates (core r)) * (1-tail (core r))) * (1-mixed r) := by
    rw [hc]
    by_cases h : 19 ≤ r <;> simp [ratioBound, core, mixed, lower, h]
  rw [he]
  calc
    _ ≤ (prodL (candidates (core r)) * prodL a) * (1-mixed r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (prodL_nonneg _)) hm
    _ ≤ (prodL (candidates (core r)) * prodL a) * prodL b :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (prodL_nonneg _) (prodL_nonneg _))
    _ ≤ _ := by simpa [prodL, List.map_append, List.prod_append, mul_assoc] using hi

theorem equation_from_cover (r m N v : ℕ) (s : Finset ℕ) (a b : List ℕ)
    (hr : r = 1 ∨ third r) (hNv : N = 4*v) (hNm : N = 3*m+1)
    (hsize : if r = 1 then 40 ≤ N else 280 ≤ N)
    (hfactor : (∏ p ∈ s, factor p)*(m:ℚ) = (v:ℚ))
    (hcover : ∀ p ∈ s, p ∈ (candidates (core r) ++ a) ++ b)
    (ha : lossL a ≤ tail (core r)) (hb : lossL b ≤ mixed r) : False := by
  apply no_solution r m N v hr hNv hNm hsize
  rw [← hfactor]
  exact mul_le_mul_of_nonneg_right (ratio_from_cover r s a b hcover ha hb) (by positivity)

theorem lossL_append (l t : List ℕ) : lossL (l++t) = lossL l + lossL t := by
  simp [lossL, List.map_append, List.sum_append]

theorem loss_flat (n : ℕ) (g : ℕ → List ℕ) :
    lossL ((List.range n).flatMap g) = ∑ i ∈ Finset.range n, lossL (g i) := by
  induction n with
  | zero => simp [lossL]
  | succ n ih =>
    simp [List.range_succ, List.flatMap_append, lossL_append, Finset.sum_range_succ, ih]

theorem loss_single (d : ℕ) (hd : 0 < d) : lossL [d+1] ≤ 1/(d:ℚ) := by
  have hdq : (0:ℚ) < (d:ℚ) := by exact_mod_cast hd
  have he : 1-factor (d+1) = 1/((d:ℚ)+1) := by
    simp only [factor, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  change (1-factor (d+1)) + 0 ≤ _
  rw [he, add_zero]
  apply (div_le_div_iff₀ (by positivity) hdq).2
  linarith

theorem slot_cost (r a e f : ℕ) (hr : 0 < r) :
    lossL (slot r a e f) ≤ (1/2:ℚ)^a * (1/5:ℚ)^e * (zbase r)^f := by
  by_cases h : r=1 ∧ f≠0
  · simp [slot, h, h.1, h.2, lossL, zbase]
  · have hf : (zbase r)^f = (1/(r:ℚ))^f := by
      by_cases h1 : r=1
      · have hf0 : f=0 := by by_contra hn; exact h ⟨h1,hn⟩
        simp [hf0]
      · simp [zbase,h1]
    rw [hf, slot, if_neg h]
    have hd : 0 < 2^a * 5^e * r^f := by positivity
    calc
      _ ≤ 1/((2^a * 5^e * r^f : ℕ):ℚ) := loss_single _ hd
      _ = _ := by simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem block_cost (r a e f A E F : ℕ) (hr : 0 < r) :
    lossL (block r a e f A E F) ≤ strip (zbase r) a e f A E F := by
  unfold block
  simp only [loss_flat]
  calc
    _ ≤ ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range E, ∑ k ∈ Finset.range F,
        (1/2:ℚ)^(a+i) * (1/5:ℚ)^(e+j) * (zbase r)^(f+k) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      exact slot_cost _ _ _ _ hr
    _ = _ := by
      let x := fun i : ℕ => (1/2:ℚ)^(a+i)
      let y := fun j : ℕ => (1/5:ℚ)^(e+j)
      let z := fun k : ℕ => (zbase r)^(f+k)
      change (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range E, ∑ k ∈ Finset.range F,
        x i * y j * z k) = ((∑ i ∈ Finset.range A, x i) * (∑ j ∈ Finset.range E, y j)) *
          (∑ k ∈ Finset.range F, z k)
      have hxy : (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range E, x i * y j) =
          (∑ i ∈ Finset.range A, x i) * (∑ j ∈ Finset.range E, y j) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      calc
        _ = (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range E, x i * y j) *
              (∑ k ∈ Finset.range F, z k) := by
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
        _ = _ := by rw [hxy]

theorem overflow_cost (r B : ℕ) (hr : r=1 ∨ 2≤r) :
    lossL (overflow r B) ≤ tail r := by
  have hrpos : 0<r := by omega
  have hz0 : 0 ≤ zbase r := by unfold zbase; split <;> positivity
  have hz1 : zbase r < 1 := by
    rcases hr with hr | hr
    · simp [zbase,hr]
    · have hrq : (2:ℚ) ≤ (r:ℚ) := by exact_mod_cast hr
      have hne : r≠1 := by omega
      simp only [zbase, if_neg hne]
      apply (div_lt_iff₀ (by linarith : (0:ℚ) < (r:ℚ))).2
      linarith
  rw [overflow, lossL_append, lossL_append]
  exact le_trans (add_le_add (add_le_add (block_cost _ _ _ _ _ _ _ hrpos)
    (block_cost _ _ _ _ _ _ _ hrpos)) (block_cost _ _ _ _ _ _ _ hrpos))
    (exterior_budget (zbase r) B B B hz0 hz1)

theorem block_mem (r a e f A E F x y z : ℕ)
    (hax : a≤x) (hxa : x<a+A) (hey : e≤y) (hye : y<e+E)
    (hfz : f≤z) (hzf : z<f+F) (hs : r=1 → z=0) :
    shifted r x y z ∈ block r a e f A E F := by
  unfold block
  apply List.mem_flatMap.mpr
  refine ⟨x-a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨y-e,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨z-f,List.mem_range.mpr (by omega),?_⟩
  have ex : a+(x-a)=x := by omega
  have ey : e+(y-e)=y := by omega
  have ez : f+(z-f)=z := by omega
  have hn : ¬(r=1 ∧ z≠0) := fun h => h.2 (hs h.1)
  simp [ex,ey,ez,slot,hn]

theorem rectangle_mem (r a e f p : ℕ) (hp : p.Prime) (h3 : p≠3) (h5 : p≠5)
    (hpa : p=shifted r a e f) (ha : 1≤a) (ha9 : a≤9) (he4 : e≤4)
    (hf3 : f≤3) (hs : r=1 → f=0) : p ∈ candidates r := by
  unfold candidates
  apply List.mem_filter.mpr
  refine ⟨?_,sieve_prime _ hp h3 h5⟩
  apply List.mem_flatMap.mpr
  refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  have hf : f < (if r=1 then 1 else 4) := by
    split
    · rename_i h
      rw [hs h]
      decide
    · omega
  refine ⟨f,List.mem_range.mpr hf,?_⟩
  have hpow : a-1+1=a := by omega
  simp [hpa,shifted,hpow,Nat.add_comm]

theorem cover_small (r B p a e f : ℕ) (hp : p.Prime) (h3 : p≠3) (h5 : p≠5)
    (hpa : p=shifted r a e f) (ha : 1≤a) (hB : a<B ∧ e<B ∧ f<B)
    (hs : r=1 → f=0) :
    p ∈ candidates r ++ overflow r B := by
  by_cases h1 : 10≤a
  · apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_left
    rw [hpa]
    exact block_mem _ _ _ _ _ _ _ _ _ _ h1 (by omega) (by omega) (by omega)
      (by omega) (by omega) hs
  by_cases h2 : 5≤e
  · apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_right
    rw [hpa]
    exact block_mem _ _ _ _ _ _ _ _ _ _ ha (by omega) h2 (by omega)
      (by omega) (by omega) hs
  by_cases h3' : 4≤f
  · apply List.mem_append_right
    apply List.mem_append_right
    rw [hpa]
    exact block_mem _ _ _ _ _ _ _ _ _ _ ha (by omega) (by omega) (by omega)
      h3' (by omega) hs
  apply List.mem_append_left
  exact rectangle_mem _ _ _ _ _ hp h3 h5 hpa ha (by omega) (by omega) (by omega) hs

theorem ratio_from_shifted_primes (r B : ℕ) (s : Finset ℕ) (hr : r=1 ∨ third r)
    (hpr : ∀ p ∈ s, p.Prime ∧ p≠3 ∧ p≠5)
    (hrep : ∀ p ∈ s, ∃ a e f : ℕ, p=shifted r a e f ∧ 1≤a ∧
      (a<B ∧ e<B ∧ f<B) ∧ (r=1 → f=0)) :
    ratioBound r ≤ ∏ p ∈ s, factor p := by
  have hr2 : r=1 ∨ 2≤r := by
    rcases hr with h | h
    · exact Or.inl h
    · right
      unfold third at h
      omega
  by_cases hlarge : 19≤r
  · have hrpos : 0<r := by omega
    have hne : r≠1 := by omega
    apply ratio_from_cover r s (overflow 1 B) (block r 1 0 1 B B B)
    · intro p hp
      obtain ⟨hpp,h3,h5⟩ := hpr p hp
      obtain ⟨a,e,f,hpa,ha,hB,hs⟩ := hrep p hp
      by_cases hf : f=0
      · apply List.mem_append_left
        have hpc : p=shifted 1 a e f := by simpa [shifted,hf] using hpa
        simpa [core,hlarge] using cover_small 1 B p a e f hpp h3 h5 hpc ha hB (fun _ => hf)
      · apply List.mem_append_right
        rw [hpa]
        exact block_mem _ _ _ _ _ _ _ _ _ _ ha (by omega) (by omega) (by omega)
          (by omega) (by omega) hs
    · simpa [core,hlarge] using overflow_cost 1 B (Or.inl rfl)
    · have h := (block_cost r 1 0 1 B B B hrpos)
      simpa [mixed,hlarge,zbase,hne] using (h.trans (by
        simpa [zbase,hne] using all_mixed r B B B hlarge))
  · apply ratio_from_cover r s (overflow r B) []
    · intro p hp
      obtain ⟨hpp,h3,h5⟩ := hpr p hp
      obtain ⟨a,e,f,hpa,ha,hB,hs⟩ := hrep p hp
      simpa [core,hlarge] using cover_small r B p a e f hpp h3 h5 hpa ha hB hs
    · simpa [core,hlarge] using overflow_cost r B hr2
    · simp [lossL,mixed,hlarge]

theorem no_solution_from_shifted_primes (r B m N v : ℕ) (s : Finset ℕ)
    (hr : r=1 ∨ third r) (hNv : N=4*v) (hNm : N=3*m+1)
    (hsize : if r=1 then 40≤N else 280≤N)
    (hpr : ∀ p ∈ s, p.Prime ∧ p≠3 ∧ p≠5)
    (hrep : ∀ p ∈ s, ∃ a e f : ℕ, p=shifted r a e f ∧ 1≤a ∧
      (a<B ∧ e<B ∧ f<B) ∧ (r=1 → f=0))
    (hphi : (∏ p ∈ s, factor p)*(m:ℚ) = (v:ℚ)) : False := by
  apply no_solution r m N v hr hNv hNm hsize
  rw [← hphi]
  exact mul_le_mul_of_nonneg_right (ratio_from_shifted_primes r B s hr hpr hrep) (by positivity)

theorem peel_power (q : ℕ) (hq : q.Prime) (t d k : ℕ)
    (hd : d ∣ q^t*k) : ∃ a u : ℕ, a≤t ∧ u∣k ∧ d=q^a*u := by
  induction t generalizing d with
  | zero =>
    exact ⟨0,d,by omega,by simpa using hd,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv⟩ := hd
    have he : q*(q^t*k) = d*v := by simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hv
    by_cases hqd : q∣d
    · obtain ⟨d',hd'⟩ := hqd
      have hcancel : q^t*k=d'*v := Nat.eq_of_mul_eq_mul_left hq.pos
        (by simpa [hd',mul_assoc] using he)
      obtain ⟨a,u,ha,hu,hd''⟩ := ih d' ⟨v,hcancel⟩
      refine ⟨a+1,u,by omega,hu,?_⟩
      rw [hd',hd'',pow_succ]
      ring
    · have hqv : q∣v := (hq.dvd_mul.mp ⟨q^t*k,he.symm⟩).resolve_left hqd
      obtain ⟨v',hv'⟩ := hqv
      have hcancel : q^t*k = d*v' := Nat.eq_of_mul_eq_mul_left hq.pos
        (by simpa [hv',mul_assoc,mul_comm,mul_left_comm] using he)
      obtain ⟨a,u,ha,hu,he'⟩ := ih d ⟨v',hcancel⟩
      exact ⟨a,u,by omega,hu,he'⟩

theorem three_base_divisor (r T b c d : ℕ) (hr : r=1 ∨ r.Prime)
    (hd : d∣2^T*5^b*r^c) : ∃ a e f : ℕ, a≤T ∧ e≤b ∧ f≤c ∧
      d=2^a*5^e*r^f ∧ (r=1 → f=0) := by
  obtain ⟨a,u,ha,hu,he⟩ := peel_power 2 Nat.prime_two T d (5^b*r^c)
    (by simpa [mul_assoc] using hd)
  obtain ⟨e,v,he',hv,hu'⟩ := peel_power 5 (by decide) b u (r^c) hu
  rcases hr with h | h
  · subst r
    have hv' : v=1 := by simpa using hv
    refine ⟨a,e,0,ha,he',by omega,?_,fun _ => rfl⟩
    simp [he,hu',hv']
  · obtain ⟨f,w,hf,hw,hv'⟩ := peel_power r h c v 1 (by simpa using hv)
    have hw' : w=1 := by simpa using hw
    refine ⟨a,e,f,ha,he',hf,?_,fun h1 => False.elim (h.ne_one h1)⟩
    simp [he,hu',hv',hw',mul_assoc]

theorem shifted_representation (r T b c p : ℕ) (hr : r=1 ∨ r.Prime)
    (hr2 : ¬2∣r) (hp : p.Prime) (hp2 : p≠2) (hd : p-1∣2^T*5^b*r^c) :
    ∃ a e f : ℕ, p=shifted r a e f ∧ 1≤a ∧
      (a<T+b+c+1 ∧ e<T+b+c+1 ∧ f<T+b+c+1) ∧ (r=1 → f=0) := by
  obtain ⟨a,e,f,ha,he,hf,hd',hpure⟩ := three_base_divisor _ _ _ _ _ hr hd
  have ho : Odd p := hp.odd_of_ne_two hp2
  have two : 2∣p-1 := by obtain ⟨v,hv⟩ := ho; omega
  have ha' : 1≤a := by
    by_contra hn
    have h0 : a=0 := by omega
    have hh : 2∣5^e*r^f := by simpa [hd',h0] using two
    rcases Nat.prime_two.dvd_mul.mp hh with h5 | hR
    · exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow h5)
    · exact hr2 (Nat.prime_two.dvd_of_dvd_pow hR)
  refine ⟨a,e,f,?_,ha',by omega,hpure⟩
  unfold shifted
  have hpp := hp.pos
  omega


theorem nat_euler (m : ℕ) :
    (∏ p ∈ m.primeFactors, factor p) * (m:ℚ) = (m.totient:ℚ) := by
  have hnat : m.totient * (∏ p ∈ m.primeFactors, p) =
      m * (∏ p ∈ m.primeFactors, (p-1)) := by
    first
    | exact Nat.totient_mul_prod_primeFactors m
    | simpa [mul_comm] using Nat.totient_mul_prod_primeFactors m
    | exact?
  have hq : (m.totient:ℚ) * (∏ p ∈ m.primeFactors, (p:ℚ)) =
      (m:ℚ) * (∏ p ∈ m.primeFactors, ((p-1:ℕ):ℚ)) := by
    first
    | simpa only [map_mul, map_prod, Nat.castRingHom_apply] using
        congrArg (Nat.castRingHom ℚ) hnat
    | simpa only [Nat.cast_mul, Nat.cast_prod] using
        congrArg (fun t : ℕ => (t : ℚ)) hnat
  have hpos : 0 < ∏ p ∈ m.primeFactors, (p:ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  simp only [factor, Finset.prod_div_distrib]
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (ne_of_gt hpos)).2
  simpa only [mul_comm] using hq.symm

theorem shifted_divides (p m : ℕ) (hp : p.Prime) (hpm : p∣m) : p-1∣m.totient := by
  have ht : p.totient ∣ m.totient := by
    first
    | exact Nat.totient_dvd_of_dvd hpm
    | exact?
  simpa [Nat.totient_prime hp] using ht

theorem prod_le_factor (s : Finset ℕ) (p : ℕ) (hp : p∈s) :
    (∏ q ∈ s, factor q) ≤ factor p := by
  have h1 : (∏ q ∈ s.erase p, factor q) ≤ 1 :=
    Finset.prod_le_one (fun q _ => (factor_bounds q).1) (fun q _ => (factor_bounds q).2)
  rw [← Finset.mul_prod_erase s factor hp]
  simpa using mul_le_mul_of_nonneg_left h1 (factor_bounds p).1

theorem small_by_five : ∀ i : Fin 90,
    ¬(4*(i:ℕ).totient=3*(i:ℕ)+1 ∧ 5∣4*(i:ℕ).totient) := by decide +kernel

theorem base_dvd_pow (q n : ℕ) (hn : 0<n) : q∣q^n := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨q^n,?_⟩
    rw [pow_succ,mul_comm]

/-- No positive-unit-defect totient with the given exact power support.
    r=1 is the pure 2,5 case, and every third prime, including r=3, is allowed. -/
theorem five_support_actual (r T b c m : ℕ)
    (hr : r=1 ∨ r.Prime) (hr2 : r≠2) (hr5 : r≠5) (hb : 0<b)
    (hc : r=1 ∨ 0<c) (heq : 4*m.totient=3*m+1)
    (hshape : 4*m.totient=2^T*5^b*r^c) : False := by
  have hFive : 5∣4*m.totient := by
    obtain ⟨v,hv⟩ := base_dvd_pow 5 b hb
    refine ⟨2^T*v*r^c,?_⟩
    rw [hshape,hv]
    ring
  have hr3 : r≠3 := by
    intro h
    subst r
    have hcp : 0<c := by omega
    obtain ⟨v,hv⟩ := base_dvd_pow 3 c hcp
    have hh : 3∣4*m.totient := by
      refine ⟨2^T*5^b*v,?_⟩
      rw [hshape,hv]
      ring
    omega
  have hcases : r=1 ∨ third r := by
    rcases hr with h | h
    · exact Or.inl h
    · right
      unfold third
      by_cases h19 : 19≤r
      · exact Or.inr (Or.inr (Or.inr (Or.inr h19)))
      · have hup : r≤18 := by omega
        interval_cases r <;> norm_num at *
  have hrOdd : ¬ 2∣r := by
    rcases hr with h | h
    · simp [h]
    · intro hd
      exact hr2 (((Nat.dvd_prime_two_le h (by decide : 2≤2)).1 hd).symm)
  have hrat : (4:ℚ)*(m.totient:ℚ)=3*(m:ℚ)+1 := by exact_mod_cast heq
  have hpinfo (p : ℕ) (hp : p∈m.primeFactors) : p.Prime ∧ p≠3 ∧ p≠5 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpp,?_,?_⟩
    · intro h
      subst p
      have h := prod_le_factor m.primeFactors 3 hp
      have hthree : factor 3 = (2/3:ℚ) := by norm_num [factor]
      rw [hthree] at h
      have h' := mul_le_mul_of_nonneg_right h (show (0:ℚ)≤(m:ℚ) by positivity)
      rw [nat_euler m] at h'
      linarith only [hrat,h']
    · intro h
      subst p
      omega
  have hrep (p : ℕ) (hp : p∈m.primeFactors) :
      ∃ a e f : ℕ, p=shifted r a e f ∧ 1≤a ∧
        (a<T+b+c+1 ∧ e<T+b+c+1 ∧ f<T+b+c+1) ∧ (r=1 → f=0) := by
    have hpp := (hpinfo p hp).1
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p≠2 := by intro h; subst p; omega
    have hphi := shifted_divides p m hpp hpm
    have hd : p-1∣2^T*5^b*r^c := by
      rw [← hshape]
      obtain ⟨v,hv⟩ := hphi
      refine ⟨4*v,?_⟩
      rw [hv]
      ring
    exact shifted_representation _ _ _ _ _ hr hrOdd hpp hp2 hd
  have hg := ratio_from_shifted_primes r (T+b+c+1) m.primeFactors hcases hpinfo hrep
  have hlow : (271:ℚ)/360 < ratioBound r := by
    rcases hcases with h | h
    · subst r
      change (271:ℚ)/360 < lower 1
      exact lt_trans (by norm_num : (271:ℚ)/360 < 813/1000) pure_bound
    · exact third_bound r h
  have hmpos : 0 < m := by omega
  have hmposQ : (0:ℚ) < (m:ℚ) := by exact_mod_cast hmpos
  have hh := mul_lt_mul_of_pos_right (hlow.trans_le hg) hmposQ
  rw [nat_euler m] at hh
  have hm90 : m < 90 := by
    by_contra hn
    have h90Nat : 90 ≤ m := by omega
    have h90 : (90 : ℚ) ≤ (m : ℚ) := by exact_mod_cast h90Nat
    linarith only [h90,hrat,hh]
  exact small_by_five ⟨m,hm90⟩ ⟨heq,hFive⟩

end MathFleet.W28.FiveSupport
