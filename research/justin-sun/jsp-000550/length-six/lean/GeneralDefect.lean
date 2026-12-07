import IntervalDefect
import Transport
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All-length bounds on the consecutive-interval product/LCM defect. -/
namespace JSP550General
open JSP550Defect JSP550Transport Finset
open scoped Nat

def count (n k t : ℕ) : ℕ := ∑ i ∈ range k, if t ≤ i ∧ t ∣ n+i+1 then 1 else 0

theorem count_eq (n k t : ℕ) :
    count n k t = (n+k)/t - (n+min k t)/t := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    change (∑ i ∈ range (k+1), if t ≤ i ∧ t ∣ n+i+1 then 1 else 0) = _
    rw [sum_range_succ]
    change count n k t + _ = _
    rw [ih]
    by_cases h : t ≤ k
    · have h' : t ≤ k+1 := by omega
      rw [min_eq_right h, min_eq_right h', ← Nat.add_assoc, Nat.succ_div]
      simp only [h, true_and]
      have hle := Nat.div_le_div_right (show n+t ≤ n+k by omega) (c := t)
      split <;> omega
    · have h' : k+1 ≤ t := by omega
      rw [min_eq_left (by omega), min_eq_left h']
      simp [h]

theorem count_bounds (n k t : ℕ) (ht : 0 < t) :
    count 0 k t ≤ count n k t ∧ count n k t ≤ (k-1)/t := by
  cases k with
  | zero => simp [count]
  | succ k =>
    simp only [count_eq, Nat.zero_add, Nat.add_sub_cancel]
    by_cases h : t ≤ k+1
    · rw [min_eq_right h, Nat.add_div_right _ ht, Nat.div_self ht,
        @Nat.add_div n (k+1) t ht]
      have hrem := Nat.mod_lt n ht
      have hkd := Nat.succ_div (a := k) (b := t)
      have hq : 0 < (k+1)/t := Nat.div_pos h ht
      by_cases hd : t ∣ k+1
      · have hm := Nat.mod_eq_zero_of_dvd hd
        simp only [hm, add_zero, not_le.mpr hrem, if_false, hd, if_true] at *
        omega
      · simp only [hd, if_false, add_zero] at hkd
        split <;> omega
    · rw [min_eq_left (by omega)]
      simp

private theorem defect_pos (n k : ℕ) : 0 < blockDefect n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega)) ih

private theorem pow_dvd_initial {p : ℕ} (hp : p.Prime) (e j : ℕ) (he : 0 < e) :
    p^e ∣ lcmInterval 0 j ↔ p^e ≤ j := by
  by_cases hj : j = 0
  · subst j
    simp [lcmInterval, Nat.dvd_one, hp.ne_one, hp.ne_zero, he.ne']
  · rw [primePower_dvd_interval_iff 0 j p e (Nat.pos_of_ne_zero hj) hp, zero_add]
    constructor
    · rintro ⟨a,ha,haj,hd⟩
      exact (Nat.le_of_dvd ha hd).trans haj
    · intro h
      exact ⟨p^e, Nat.pow_pos hp.pos, h, dvd_rfl⟩

private theorem gcd_valuation (n j b p : ℕ) (hb : j < b) (hp : p.Prime) :
    ((n+j+1).gcd (lcmInterval 0 j)).factorization p =
      ∑ e ∈ Ico 1 b, if p^e ≤ j ∧ p^e ∣ n+j+1 then 1 else 0 := by
  let g := (n+j+1).gcd (lcmInterval 0 j)
  have hn : g ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have htest (e : ℕ) (he : 0 < e) :
      e ≤ g.factorization p ↔ p^e ≤ j ∧ p^e ∣ n+j+1 := by
    rw [← hp.pow_dvd_iff_le_factorization hn]
    change p^e ∣ (n+j+1).gcd (lcmInterval 0 j) ↔ _
    rw [Nat.dvd_gcd_iff, pow_dvd_initial hp e j he, and_comm]
  have hcut : g.factorization p < b := by
    by_contra! h
    have hpow := (htest b (by omega)).mp h
    have hlt : b < p^b := Nat.lt_pow_self hp.one_lt
    omega
  have hset : (Ico 1 b).filter (fun e => p^e ≤ j ∧ p^e ∣ n+j+1) =
      Icc 1 (g.factorization p) := by
    ext e
    simp only [mem_filter, mem_Ico, mem_Icc]
    by_cases he : 0 < e
    · rw [← htest e he]; omega
    · omega
  rw [Finset.sum_boole, hset, Nat.card_Icc]
  change g.factorization p = _
  simp

theorem defect_valuation (n k b p : ℕ) (hk : k ≤ b) (hp : p.Prime) :
    (blockDefect n k).factorization p = ∑ e ∈ Ico 1 b, count n k (p^e) := by
  induction k with
  | zero => simp [blockDefect, count]
  | succ k ih =>
    rw [blockDefect, Nat.factorization_mul (Nat.gcd_ne_zero_left (by omega)) (defect_pos n k).ne',
      Finsupp.add_apply, ih (by omega), gcd_valuation n k b p (by omega) hp, ← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    simp only [count, sum_range_succ, add_comm]

/-- Every defect is a multiple of the zero-start defect and divides (k−1)!. -/
theorem defect_sandwich (n k : ℕ) :
    blockDefect 0 k ∣ blockDefect n k ∧ blockDefect n k ∣ (k-1)! := by
  rw [← Nat.factorization_le_iff_dvd (defect_pos 0 k).ne' (defect_pos n k).ne',
    ← Nat.factorization_le_iff_dvd (defect_pos n k).ne' (Nat.factorial_pos _).ne']
  constructor
  · intro p
    by_cases hp : p.Prime
    · rw [defect_valuation 0 k (k+1) p (by omega) hp, defect_valuation n k (k+1) p (by omega) hp]
      exact sum_le_sum fun i _ => (count_bounds n k (p^i) (Nat.pow_pos hp.pos)).1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro p
    by_cases hp : p.Prime
    · have hb : Nat.log p (k-1) < k+1 := (Nat.log_le_self p (k-1)).trans_lt (by omega)
      rw [defect_valuation n k (k+1) p (by omega) hp, Nat.factorization_factorial hp hb]
      exact sum_le_sum fun i _ => (count_bounds n k (p^i) (Nat.pow_pos hp.pos)).2
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

#print axioms count_bounds
#print axioms defect_valuation
#print axioms defect_sandwich
private theorem zero_product (k : ℕ) : blockProduct 0 k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blockProduct, Nat.factorial_succ, ih]

/-- Dividing every defect by the zero-start defect leaves a divisor of
the initial interval LCM divided by k. -/
theorem normalized_defect_dvd (n k : ℕ) (hk : 0 < k) :
    blockDefect n k / blockDefect 0 k ∣ lcmInterval 0 k / k := by
  obtain ⟨hlo, hhi⟩ := defect_sandwich n k
  obtain ⟨u,hu⟩ := hlo
  obtain ⟨v,hv⟩ := hhi
  have hfac : k.factorial = k*(k-1)! := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    subst k
    simp [Nat.factorial_succ]
  have hzero := (blockProduct_eq 0 k).symm.trans (zero_product k)
  have hperiod : lcmInterval 0 k = k*(u*v) := by
    apply Nat.eq_of_mul_eq_mul_left (defect_pos 0 k)
    calc
      blockDefect 0 k * lcmInterval 0 k = k.factorial := hzero
      _ = k*(k-1)! := hfac
      _ = _ := by rw [hv,hu]; ring
  rw [hu, Nat.mul_div_cancel_left _ (defect_pos 0 k), hperiod, Nat.mul_div_cancel_left _ hk]
  exact Nat.dvd_mul_right _ _

/-- Every collision at every positive length yields a reduced increasing
coefficient ratio with product dividing lcm(1,...,k)/k. -/
theorem collision_coefficients {n m k : ℕ} (hk : 0 < k) (hnm : n < m)
    (heq : lcmInterval m k = lcmInterval n k) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a.Coprime b ∧ a*b ∣ lcmInterval 0 k / k ∧
      a*blockProduct m k = b*blockProduct n k := by
  let base := blockDefect 0 k
  let u := blockDefect n k / base
  let v := blockDefect m k / base
  let g := u.gcd v
  let a := u/g
  let b := v/g
  have hnu : base*u = blockDefect n k := Nat.mul_div_cancel_left' (defect_sandwich n k).1
  have hmv : base*v = blockDefect m k := Nat.mul_div_cancel_left' (defect_sandwich m k).1
  have hbaseu : 0 < base*u := by rw [hnu]; exact defect_pos n k
  have hu : 0 < u := Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hbaseu; omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hga : g*a = u := Nat.mul_div_cancel_left' (Nat.gcd_dvd_left _ _)
  have hgb : g*b = v := Nat.mul_div_cancel_left' (Nat.gcd_dvd_right _ _)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) hg
  have hco : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hP : blockProduct n k < blockProduct m k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using blockProduct_strict n m (k-1) hnm
  rw [blockProduct_eq n k, blockProduct_eq m k, heq] at hP
  have hab : a < b := by
    by_contra! h
    have h' := Nat.mul_le_mul_left base (Nat.mul_le_mul_left g h)
    rw [hga,hgb,hnu,hmv] at h'
    exact (not_le_of_gt hP) (Nat.mul_le_mul_right _ h')
  have haT : a ∣ lcmInterval 0 k/k := by
    apply Dvd.dvd.trans _ (normalized_defect_dvd n k hk)
    change a ∣ u
    rw [← hga]; exact Nat.dvd_mul_left _ _
  have hbT : b ∣ lcmInterval 0 k/k := by
    apply Dvd.dvd.trans _ (normalized_defect_dvd m k hk)
    change b ∣ v
    rw [← hgb]; exact Nat.dvd_mul_left _ _
  refine ⟨a,b,ha,hab,hco,hco.mul_dvd_of_dvd_of_dvd haT hbT,?_⟩
  rw [blockProduct_eq m k, blockProduct_eq n k, heq, ← hmv, ← hnu, ← hgb, ← hga]
  ring

#print axioms normalized_defect_dvd
#print axioms collision_coefficients
end JSP550General
