import OMAStatements.S_mse_3336724
import Mathlib
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

namespace MathFleet.W864

/-- A divisor of a fourth power whose common primes with its cofactor
are confined to two and three belongs to one of sixteen quartic classes. -/
theorem sixteen_fourth_power_classes (t j k : ℕ) (ht : t ≠ 0) (hj : j ≠ 0)
    (hk : t * j = k ^ 4)
    (hcommon : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ j → p = 2 ∨ p = 3) :
    ∃ a b x : ℕ, a < 4 ∧ b < 4 ∧ 0 < x ∧ t = 2 ^ a * 3 ^ b * x ^ 4 := by
  classical
  let a := t.factorization 2 % 4
  let b := t.factorization 3 % 4
  let S := insert 2 (insert 3 t.factorization.support)
  let x := ∏ p ∈ S, p ^ (t.factorization p / 4)
  have hrem (p : ℕ) (h2 : p ≠ 2) (h3 : p ≠ 3) : t.factorization p % 4 = 0 := by
    by_cases hp : p.Prime
    · by_cases hpt : p ∣ t
      · have hpn : ¬ p ∣ j := fun h => (hcommon p hp hpt h).elim h2 h3
        have hval := congrArg (fun n : ℕ => n.factorization p) hk
        change (t * j).factorization p = (k ^ 4).factorization p at hval
        rw [Nat.factorization_mul ht hj, Nat.factorization_pow] at hval
        simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hval
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpt]
    · rw [Nat.factorization_eq_zero_of_not_prime t hp]
  have hsplit (p : ℕ) : p ^ (t.factorization p % 4) =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) := by
    by_cases h2 : p = 2
    · subst p
      simp [a]
    · by_cases h3 : p = 3
      · subst p
        simp [b]
      · simp [h2, h3, hrem p h2 h3]
  have hterm (p : ℕ) : p ^ t.factorization p =
      (if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
        (p ^ (t.factorization p / 4)) ^ 4 := by
    calc
      _ = p ^ (t.factorization p % 4 + t.factorization p / 4 * 4) := by
        congr 1
        omega
      _ = _ := by rw [pow_add, pow_mul, hsplit]
  have hfull : (∏ p ∈ S, p ^ t.factorization p) = t := by
    calc
      _ = ∏ p ∈ t.factorization.support, p ^ t.factorization p := by
        symm
        apply Finset.prod_subset
        · intro p hp
          simp [S, hp]
        · intro p _ hp
          have hz : t.factorization p = 0 := by
            by_contra h
            exact hp (Finsupp.mem_support_iff.mpr h)
          simp [hz]
      _ = t := Nat.prod_factorization_pow_eq_self ht
  have htwo : (∏ p ∈ S, (if p = 2 then 2 ^ a else 1)) = 2 ^ a := by
    rw [Finset.prod_ite_eq' S 2 (fun _ => 2 ^ a)]
    simp [S]
  have hthree : (∏ p ∈ S, (if p = 3 then 3 ^ b else 1)) = 3 ^ b := by
    rw [Finset.prod_ite_eq' S 3 (fun _ => 3 ^ b)]
    simp [S]
  have hresult : t = 2 ^ a * 3 ^ b * x ^ 4 := by
    calc
      t = ∏ p ∈ S, p ^ t.factorization p := hfull.symm
      _ = ∏ p ∈ S, ((if p = 2 then 2 ^ a else 1) * (if p = 3 then 3 ^ b else 1) *
          (p ^ (t.factorization p / 4)) ^ 4) := Finset.prod_congr rfl (fun p _ => hterm p)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, htwo, hthree, Finset.prod_pow]
  have hx : 0 < x := by
    by_contra! hz
    have hzero : x = 0 := by omega
    simp [hzero] at hresult
    exact ht hresult
  exact ⟨a, b, x, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), hx, hresult⟩



private theorem sophie_composite (z : ℕ) (hz : 1 < z) :
    ¬ Nat.Prime (4 * z ^ 4 + 1) := by
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, z = v + 2 := ⟨z - 2, by omega⟩
  apply Nat.not_prime_of_mul_eq
    (a := 2 * v ^ 2 + 6 * v + 5) (b := 2 * v ^ 2 + 10 * v + 13)
  · ring
  · omega
  · omega

/-- For r=n+4, the factor with index n mod 4 is composite in both
parameter classes forced by the fourth-power condition. -/
theorem chernick_sophie_factor (n x : ℕ) (hx : 0 < x) :
    ¬ Nat.Prime (18 * 2 ^ (n % 4) *
      (2 ^ n * (if n % 2 = 0 then 18 else 72) * x ^ 4) + 1) := by
  let a : ℕ := if n % 2 = 0 then 1 else 3
  let j := n % 4
  let v := (n + j + a - 1) / 4
  have hs : (if n % 2 = 0 then 18 else 72 : ℕ) = 2 ^ a * 9 := by
    by_cases h : n % 2 = 0 <;> simp [a, h]
  have hE : n + j + a + 1 = v * 4 + 2 := by
    dsimp [v, j, a]
    split <;> omega
  have hfactor : 18 * 2 ^ j * (2 ^ n * (2 ^ a * 9) * x ^ 4) + 1 =
      4 * (3 * 2 ^ v * x) ^ 4 + 1 := by
    calc
      _ = 3 ^ 4 * 2 ^ (n + j + a + 1) * x ^ 4 + 1 := by
        simp only [pow_add, pow_one]
        ring
      _ = _ := by rw [hE, pow_add, pow_mul]; ring
  have hpow : 0 < 2 ^ v := by positivity
  have hlarge : 1 < 3 * 2 ^ v * x := by nlinarith [Nat.mul_pos hpow hx]
  change ¬ Nat.Prime (18 * 2 ^ j * (2 ^ n * (if n % 2 = 0 then 18 else 72) * x ^ 4) + 1)
  rw [hs, hfactor]
  exact sophie_composite _ hlarge

/-- The exponent congruences supplied by reduction at 5 and 13 force a
composite designated factor for every number of bands. -/
theorem chernick_residue_obstruction (n x a b : ℕ) (hx : 0 < x)
    (ha : a < 4) (hb : b < 4) (h5 : (2 * n + 1 + a + 3 * b) % 4 = 0)
    (h13 : (2 * n + 3 + a) % 4 = 0) :
    ¬ Nat.Prime (18 * 2 ^ (n % 4) * (2 ^ n * (2 ^ a * 3 ^ b) * x ^ 4) + 1) := by
  have hb2 : b = 2 := by omega
  have hsa : 2 ^ a * 3 ^ b = (if n % 2 = 0 then 18 else 72 : ℕ) := by
    by_cases h : n % 2 = 0
    · have h1 : a = 1 := by omega
      simp [hb2, h1, h]
    · have h3 : a = 3 := by omega
      simp [hb2, h3, h]
  rw [hsa]
  exact chernick_sophie_factor n x hx


private def bands (a n : ℕ) : List ℕ :=
  (List.range n).map fun j => a * 2 ^ j

private def slopes (n : ℕ) : List ℕ :=
  6 * 2 ^ n :: 12 * 2 ^ n :: bands (18 * 2 ^ n) (n + 2)

private def factors (n t : ℕ) : List ℕ :=
  (slopes n).map fun a => a * t + 1

private theorem band_sum (a n : ℕ) : (bands a n).sum + a = a * 2 ^ n := by
  induction n with
  | zero => simp [bands]
  | succ n ih =>
    have he : bands a (n+1) = bands a n ++ [a * 2^n] := by
      simp [bands, List.range_succ]
    rw [he, List.sum_append, pow_succ]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    nlinarith only [ih]

private theorem slope_sum (n : ℕ) : (slopes n).sum = 72 * 4 ^ n := by
  have hb := band_sum (18 * 2 ^ n) (n+2)
  change (6 * 2^n + (12 * 2^n + (bands (18 * 2^n) (n+2)).sum)) = _
  have hp : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    simpa using (mul_pow (2 : ℕ) 2 n)
  rw [hp]
  rw [pow_add] at hb
  norm_num at hb
  nlinarith only [hb]

private theorem linear_product (l : List ℕ) (t : ℕ) :
    ∃ C : ℕ, (l.map (fun a => a*t+1)).prod = 1+t*(l.sum+t*C) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C + a*l.sum + a*t*C, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, hC]
    ring

private theorem factor_dvd {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with hab | hmem
    · subst b
      exact dvd_mul_of_dvd_left (dvd_refl a) l.prod
    · exact dvd_mul_of_dvd_right (ih hmem) b

private theorem band_mem (n t j : ℕ) (hj : j < n+2) :
    18 * 2 ^ j * (2 ^ n * t) + 1 ∈ factors n t := by
  apply List.mem_map.mpr
  refine ⟨18 * 2^n * 2^j, ?_, by ring⟩
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

private theorem outside_two_three (n t C p : ℕ) (hp : p.Prime) (hpt : p ∣ t)
    (hJ : p ∣ 72*4^n+t*C) : p=2 ∨ p=3 := by
  have hsum : p ∣ 72 * 4^n := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpt C)).mpr hJ
  rcases hp.dvd_mul.mp hsum with h72 | hpow
  · have hle : p ≤ 72 := Nat.le_of_dvd (by decide) h72
    interval_cases p <;> norm_num at *
  · have h4 : p ∣ 4 := hp.dvd_of_dvd_pow hpow
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) h4
    interval_cases p <;> norm_num at *

private theorem cancel_fourth_factor (v k J : ℕ) (hv : 0 < v) (he : k ^ 4 = v ^ 4 * J) :
    ∃ y : ℕ, y ^ 4 = J := by
  have hdiv : v ^ 4 ∣ k ^ 4 := ⟨J, he⟩
  obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hdiv
  refine ⟨y,Nat.mul_left_cancel (show 0 < v ^ 4 by positivity) ?_⟩
  simpa only [hy,mul_pow] using he

private theorem normalized_inputs (n t k : ℕ) (ht : 0 < t) (he : (factors n t).prod = k^4+1) :
    ∃ a b x y C : ℕ, a<4 ∧ b<4 ∧ 0<x ∧ t=2^a*3^b*x^4 ∧
      y^4=(2^a*3^b)*(72*4^n+t*C) := by
  obtain ⟨C,hC⟩ := linear_product (slopes n) t
  change (factors n t).prod = _ at hC
  rw [slope_sum] at hC
  let J := 72*4^n+t*C
  have hJ : 0 < J := by dsimp [J]; positivity
  have hp : t*J=k^4 := by dsimp [J]; omega
  have hc (p : ℕ) (hpp : p.Prime) (hpt : p ∣ t) (hpj : p ∣ J) : p=2 ∨ p=3 :=
    outside_two_three n t C p hpp hpt hpj
  obtain ⟨a,b,x,ha,hb,hx,hparam⟩ := sixteen_fourth_power_classes t J k
    (Nat.ne_of_gt ht) (Nat.ne_of_gt hJ) hp hc
  have hid : k^4=x^4*((2^a*3^b)*J) := by
    calc
      _ = t*J := hp.symm
      _ = _ := by rw [hparam]; ring
  obtain ⟨y,hy⟩ := cancel_fourth_factor x k _ hx hid
  exact ⟨a,b,x,y,C,ha,hb,hx,hparam,hy⟩

private theorem band_nonzero (p n t k : ℕ) [NeZero p]
    (bad : ∀ z : ZMod p, z ^ 4 + 1 ≠ 0) (he : (factors n t).prod = k ^ 4 + 1)
    (j : ℕ) (hj : j < n+2) :
    18 * (2 : ZMod p)^j * (2^n * (t : ZMod p)) + 1 ≠ 0 := by
  intro hzero
  have hcast : ((18 * 2^j * (2^n*t) + 1 : ℕ) : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hzero
  obtain ⟨v, hv⟩ := factor_dvd (band_mem n t j hj)
  have hprod : (((factors n t).prod : ℕ) : ZMod p) = 0 := by
    rw [hv, Nat.cast_mul, hcast, zero_mul]
  apply bad (k : ZMod p)
  simpa only [he, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hprod

private theorem forced_zero (p B n t k a b x : ℕ) [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (bad : ∀ z : ZMod p, z^4+1≠0)
    (cycle : ∀ z : ZMod p, z ≠ 0 → ∃ j : Fin B, 18*2^j.val*z+1=0)
    (hb : B ≤ n+2) (hparam : t=2^a*3^b*x^4)
    (he : (factors n t).prod = k^4+1) : (x : ZMod p) = 0 := by
  by_contra hx
  let z : ZMod p := 2 ^ n * ((2 ^ a * 3 ^ b) * (x : ZMod p) ^ 4)
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ h2)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) (pow_ne_zero _ hx))
  obtain ⟨j, hj⟩ := cycle z hz
  apply band_nonzero p n t k bad he j.val (lt_of_lt_of_le j.isLt hb)
  rw [hparam]
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, z, mul_assoc] using hj

private theorem periodic_six {A : Type} [Monoid A] (c : A) (hc : c^6=1) (n : ℕ) :
    c^n = c^(n%6) := by
  calc
    _ = c^(n%6+6*(n/6)) := by congr 1; omega
    _ = _ := by rw [pow_add, pow_mul, hc, one_pow, mul_one]

private theorem constant_reduction (p a b n x y t C : ℕ) [NeZero p]
    (hx : (x : ZMod p)=0) (ht : t=2^a*3^b*x^4)
    (hy : y^4=(2^a*3^b)*(72*4^n+t*C)) :
    (y : ZMod p)^4=72*4^n*2^a*3^b := by
  have ht0 : (t : ZMod p)=0 := by simp [ht, hx]
  have hc := congrArg (fun v : ℕ => (v : ZMod p)) hy
  change ((y^4 : ℕ) : ZMod p) = (((2^a*3^b)*(72*4^n+t*C) : ℕ) : ZMod p) at hc
  push_cast at hc
  rw [ht0,zero_mul,add_zero] at hc
  calc
    _ = _ := hc
    _ = _ := by ring

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem two_moduli :
    ∀ (i : Fin 6) (a b : Fin 4) (u : ZMod 5) (v : ZMod 13),
    u^4=72*4^i.val*2^a.val*3^b.val → v^4=72*4^i.val*2^a.val*3^b.val →
    b.val=2 ∧ a.val=(if i.val%2=0 then 1 else 3) := by
  decide +kernel

/-- The extended Chernick construction with at least fourteen prime
factors cannot give one more than a fourth power. Here n is the number
of factors minus four, and t is the positive eligible parameter. -/
theorem high_rank_chernick_exclusion (n t k : ℕ) (hn : 10 ≤ n) (ht : 0<t)
    (primes : ∀ p ∈ factors n t, p.Prime) : (factors n t).prod ≠ k^4+1 := by
  intro he
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨a,b,x,y,C,ha,hb,hx,hparam,hy⟩ := normalized_inputs n t k ht he
  have hx5 : (x : ZMod 5)=0 := forced_zero 5 4 n t k a b x (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by omega) hparam he
  have hx13 : (x : ZMod 13)=0 := forced_zero 13 12 n t k a b x (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by omega) hparam he
  have h5 := constant_reduction 5 a b n x y t C hx5 hparam hy
  have h13 := constant_reduction 13 a b n x y t C hx13 hparam hy
  rw [periodic_six (4 : ZMod 5) (by decide) n] at h5
  rw [periodic_six (4 : ZMod 13) (by decide) n] at h13
  obtain ⟨hb2,ha0⟩ := two_moduli ⟨n%6, Nat.mod_lt _ (by decide)⟩
    ⟨a,ha⟩ ⟨b,hb⟩ (y : ZMod 5) (y : ZMod 13) h5 h13
  change b=2 at hb2
  change a=(if (n%6)%2=0 then 1 else 3) at ha0
  have hmod : (n%6)%2=n%2 := by omega
  rw [hmod] at ha0
  have hs : 2^a*3^b=(if n%2=0 then 18 else 72 : ℕ) := by
    by_cases hpar : n%2=0 <;> norm_num [hb2,ha0,hpar]
  have hprime := primes _ (band_mem n t (n%4) (by omega))
  rw [hparam,hs] at hprime
  apply chernick_sophie_factor n x hx
  simpa only [mul_assoc] using hprime

end MathFleet.W864
