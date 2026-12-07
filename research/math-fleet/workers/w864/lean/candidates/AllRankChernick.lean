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

private def polynomial {A : Type} [Semiring A] (cs : List ℕ) (v : A) : A :=
  match cs with
  | [] => 0
  | k :: rest => k + v * polynomial rest v

private theorem polynomial_cast (m : ℕ) (cs : List ℕ) (u : ℕ) :
    ((polynomial cs u : ℕ) : ZMod m) = polynomial cs (u : ZMod m) := by
  induction cs with
  | nil => simp [polynomial]
  | cons k cs ih => simp [polynomial, ih]

private theorem slope_lower (n a : ℕ) (ha : a ∈ slopes n) : 6 ≤ a := by
  have hp : 0 < 2 ^ n := by positivity
  rcases List.mem_cons.mp ha with h | h
  · simp only [h]
    omega
  · rcases List.mem_cons.mp h with hh | hh
    · simp only [hh]
      omega
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
      have hq : 0 < 2 ^ j := by positivity
      have hprod := Nat.mul_pos hp hq
      nlinarith only [hprod]

private def rejects (n s m : ℕ) (cs : List ℕ) : Prop :=
  ∀ x y : ZMod m, y ^ 4 = polynomial cs (x ^ 4) →
    (slopes n).any (fun A => decide ((A : ZMod m) * ((s : ZMod m) * x ^ 4) + 1 = 0)) = true

private theorem use_finite_cell (n s c m : ℕ) [NeZero m] (cs : List ℕ)
    (hc : 0<c) (hm : 2≤m ∧ m≤17)
    (identity : ∀ x : ℕ, (factors n (s*x^4)).prod =
      1+(x*c)^4*polynomial cs (x^4))
    (table : rejects n s m cs)
    (x k : ℕ) (hx : 0<x) (ht : 3≤s*x^4)
    (primes : ∀ p∈factors n (s*x^4), p.Prime)
    (he : (factors n (s*x^4)).prod=k^4+1) : False := by
  have hval : k^4=(x*c)^4*polynomial cs (x^4) := by have hi := identity x; omega
  obtain ⟨y,hy⟩ := cancel_fourth_factor (x*c) k _ (Nat.mul_pos hx hc) hval
  have hyc : (y : ZMod m)^4=polynomial cs ((x : ZMod m)^4) := by
    simpa only [polynomial_cast,Nat.cast_pow] using congrArg (fun v : ℕ => (v : ZMod m)) hy
  obtain ⟨A,hA,hzero⟩ := List.any_eq_true.mp (table (x : ZMod m) (y : ZMod m) hyc)
  have hz : ((A : ZMod m)*((s : ZMod m)*(x : ZMod m)^4)+1)=0 := of_decide_eq_true hzero
  have hd : m ∣ A*(s*x^4)+1 := (ZMod.natCast_eq_zero_iff _ m).mp (by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using hz)
  have hp : Nat.Prime (A*(s*x^4)+1) := primes _ (List.mem_map.mpr ⟨A,hA,rfl⟩)
  have hl : 18 ≤ A * (s*x^4) := Nat.mul_le_mul (slope_lower n A hA) ht
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem use_sophie_cell (n x k : ℕ) (hx : 0<x) (hj : n%4<n+2)
    (primes : ∀ p∈factors n ((if n%2=0 then 18 else 72)*x^4), p.Prime) : False := by
  apply chernick_sophie_factor n x hx
  have hp := primes _ (band_mem n ((if n%2=0 then 18 else 72)*x^4) (n%4) hj)
  simpa only [mul_assoc] using hp

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem initial_parameters :
    ∀ n : Fin 10, ∀ t : Fin 3, t.val=0 ∨
      ((factors n.val t.val).prod-1).sqrt.sqrt ^ 4 ≠ (factors n.val t.val).prod-1 := by
  decide +kernel


private theorem slopes_0 : slopes 0 = [6, 12, 18, 36] := by decide +kernel

private def cs_0_1 : List ℕ := [72, 1692, 15552, 46656]

private theorem identity_0_1 (x : ℕ) : (factors 0 (1*x^4)).prod =
    1+(x*1)^4*polynomial cs_0_1 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_1,polynomial]
  ring

private theorem rejects_0_1 : rejects 0 1 5 cs_0_1 := by
  unfold rejects
  decide +kernel

private def cs_0_3 : List ℕ := [216, 15228, 419904, 3779136]

private theorem identity_0_3 (x : ℕ) : (factors 0 (3*x^4)).prod =
    1+(x*1)^4*polynomial cs_0_3 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_3,polynomial]
  ring

private theorem rejects_0_3 : rejects 0 3 16 cs_0_3 := by
  unfold rejects
  decide +kernel

private def cs_0_9 : List ℕ := [8, 1692, 139968, 3779136]

private theorem identity_0_9 (x : ℕ) : (factors 0 (9*x^4)).prod =
    1+(x*3)^4*polynomial cs_0_9 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_9,polynomial]
  ring

private theorem rejects_0_9 : rejects 0 9 5 cs_0_9 := by
  unfold rejects
  decide +kernel

private def cs_0_27 : List ℕ := [24, 15228, 3779136, 306110016]

private theorem identity_0_27 (x : ℕ) : (factors 0 (27*x^4)).prod =
    1+(x*3)^4*polynomial cs_0_27 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_27,polynomial]
  ring

private theorem rejects_0_27 : rejects 0 27 5 cs_0_27 := by
  unfold rejects
  decide +kernel

private def cs_0_2 : List ℕ := [9, 423, 7776, 46656]

private theorem identity_0_2 (x : ℕ) : (factors 0 (2*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_2 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_2,polynomial]
  ring

private theorem rejects_0_2 : rejects 0 2 5 cs_0_2 := by
  unfold rejects
  decide +kernel

private def cs_0_6 : List ℕ := [27, 3807, 209952, 3779136]

private theorem identity_0_6 (x : ℕ) : (factors 0 (6*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_6 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_6,polynomial]
  ring

private theorem rejects_0_6 : rejects 0 6 4 cs_0_6 := by
  unfold rejects
  decide +kernel

private def cs_0_54 : List ℕ := [3, 3807, 1889568, 306110016]

private theorem identity_0_54 (x : ℕ) : (factors 0 (54*x^4)).prod =
    1+(x*6)^4*polynomial cs_0_54 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_54,polynomial]
  ring

private theorem rejects_0_54 : rejects 0 54 4 cs_0_54 := by
  unfold rejects
  decide +kernel

private def cs_0_4 : List ℕ := [18, 1692, 62208, 746496]

private theorem identity_0_4 (x : ℕ) : (factors 0 (4*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_4 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_4,polynomial]
  ring

private theorem rejects_0_4 : rejects 0 4 4 cs_0_4 := by
  unfold rejects
  decide +kernel

private def cs_0_12 : List ℕ := [54, 15228, 1679616, 60466176]

private theorem identity_0_12 (x : ℕ) : (factors 0 (12*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_12 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_12,polynomial]
  ring

private theorem rejects_0_12 : rejects 0 12 4 cs_0_12 := by
  unfold rejects
  decide +kernel

private def cs_0_36 : List ℕ := [2, 1692, 559872, 60466176]

private theorem identity_0_36 (x : ℕ) : (factors 0 (36*x^4)).prod =
    1+(x*6)^4*polynomial cs_0_36 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_36,polynomial]
  ring

private theorem rejects_0_36 : rejects 0 36 4 cs_0_36 := by
  unfold rejects
  decide +kernel

private def cs_0_108 : List ℕ := [6, 15228, 15116544, 4897760256]

private theorem identity_0_108 (x : ℕ) : (factors 0 (108*x^4)).prod =
    1+(x*6)^4*polynomial cs_0_108 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_108,polynomial]
  ring

private theorem rejects_0_108 : rejects 0 108 4 cs_0_108 := by
  unfold rejects
  decide +kernel

private def cs_0_8 : List ℕ := [36, 6768, 497664, 11943936]

private theorem identity_0_8 (x : ℕ) : (factors 0 (8*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_8 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_8,polynomial]
  ring

private theorem rejects_0_8 : rejects 0 8 8 cs_0_8 := by
  unfold rejects
  decide +kernel

private def cs_0_24 : List ℕ := [108, 60912, 13436928, 967458816]

private theorem identity_0_24 (x : ℕ) : (factors 0 (24*x^4)).prod =
    1+(x*2)^4*polynomial cs_0_24 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_24,polynomial]
  ring

private theorem rejects_0_24 : rejects 0 24 5 cs_0_24 := by
  unfold rejects
  decide +kernel

private def cs_0_72 : List ℕ := [4, 6768, 4478976, 967458816]

private theorem identity_0_72 (x : ℕ) : (factors 0 (72*x^4)).prod =
    1+(x*6)^4*polynomial cs_0_72 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_72,polynomial]
  ring

private theorem rejects_0_72 : rejects 0 72 5 cs_0_72 := by
  unfold rejects
  decide +kernel

private def cs_0_216 : List ℕ := [12, 60912, 120932352, 78364164096]

private theorem identity_0_216 (x : ℕ) : (factors 0 (216*x^4)).prod =
    1+(x*6)^4*polynomial cs_0_216 (x^4) := by
  simp only [factors,slopes_0,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_0_216,polynomial]
  ring

private theorem rejects_0_216 : rejects 0 216 5 cs_0_216 := by
  unfold rejects
  decide +kernel

private theorem rank_0 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 0 t, p.Prime) (he : (factors 0 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 0 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 0 1 1 5 cs_0_1 (by decide) (by decide)
      identity_0_1 rejects_0_1 x k hx ht hp he
  · exact use_finite_cell 0 3 1 16 cs_0_3 (by decide) (by decide)
      identity_0_3 rejects_0_3 x k hx ht hp he
  · exact use_finite_cell 0 9 3 5 cs_0_9 (by decide) (by decide)
      identity_0_9 rejects_0_9 x k hx ht hp he
  · exact use_finite_cell 0 27 3 5 cs_0_27 (by decide) (by decide)
      identity_0_27 rejects_0_27 x k hx ht hp he
  · exact use_finite_cell 0 2 2 5 cs_0_2 (by decide) (by decide)
      identity_0_2 rejects_0_2 x k hx ht hp he
  · exact use_finite_cell 0 6 2 4 cs_0_6 (by decide) (by decide)
      identity_0_6 rejects_0_6 x k hx ht hp he
  · exact use_sophie_cell 0 x k hx (by decide) hp
  · exact use_finite_cell 0 54 6 4 cs_0_54 (by decide) (by decide)
      identity_0_54 rejects_0_54 x k hx ht hp he
  · exact use_finite_cell 0 4 2 4 cs_0_4 (by decide) (by decide)
      identity_0_4 rejects_0_4 x k hx ht hp he
  · exact use_finite_cell 0 12 2 4 cs_0_12 (by decide) (by decide)
      identity_0_12 rejects_0_12 x k hx ht hp he
  · exact use_finite_cell 0 36 6 4 cs_0_36 (by decide) (by decide)
      identity_0_36 rejects_0_36 x k hx ht hp he
  · exact use_finite_cell 0 108 6 4 cs_0_108 (by decide) (by decide)
      identity_0_108 rejects_0_108 x k hx ht hp he
  · exact use_finite_cell 0 8 2 8 cs_0_8 (by decide) (by decide)
      identity_0_8 rejects_0_8 x k hx ht hp he
  · exact use_finite_cell 0 24 2 5 cs_0_24 (by decide) (by decide)
      identity_0_24 rejects_0_24 x k hx ht hp he
  · exact use_finite_cell 0 72 6 5 cs_0_72 (by decide) (by decide)
      identity_0_72 rejects_0_72 x k hx ht hp he
  · exact use_finite_cell 0 216 6 5 cs_0_216 (by decide) (by decide)
      identity_0_216 rejects_0_216 x k hx ht hp he

private theorem slopes_1 : slopes 1 = [12, 24, 36, 72, 144] := by decide +kernel

private def cs_1_1 : List ℕ := [18, 1719, 68688, 1166400, 6718464]

private theorem identity_1_1 (x : ℕ) : (factors 1 (1*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_1 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_1,polynomial]
  ring

private theorem rejects_1_1 : rejects 1 1 5 cs_1_1 := by
  unfold rejects
  decide +kernel

private def cs_1_3 : List ℕ := [54, 15471, 1854576, 94478400, 1632586752]

private theorem identity_1_3 (x : ℕ) : (factors 1 (3*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_3 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_3,polynomial]
  ring

private theorem rejects_1_3 : rejects 1 3 5 cs_1_3 := by
  unfold rejects
  decide +kernel

private def cs_1_9 : List ℕ := [2, 1719, 618192, 94478400, 4897760256]

private theorem identity_1_9 (x : ℕ) : (factors 1 (9*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_9 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_9,polynomial]
  ring

private theorem rejects_1_9 : rejects 1 9 5 cs_1_9 := by
  unfold rejects
  decide +kernel

private def cs_1_27 : List ℕ := [6, 15471, 16691184, 7652750400, 1190155742208]

private theorem identity_1_27 (x : ℕ) : (factors 1 (27*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_27 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_27,polynomial]
  ring

private theorem rejects_1_27 : rejects 1 27 8 cs_1_27 := by
  unfold rejects
  decide +kernel

private def cs_1_2 : List ℕ := [36, 6876, 549504, 18662400, 214990848]

private theorem identity_1_2 (x : ℕ) : (factors 1 (2*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_2 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_2,polynomial]
  ring

private theorem rejects_1_2 : rejects 1 2 17 cs_1_2 := by
  unfold rejects
  decide +kernel

private def cs_1_6 : List ℕ := [108, 61884, 14836608, 1511654400, 52242776064]

private theorem identity_1_6 (x : ℕ) : (factors 1 (6*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_6 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_6,polynomial]
  ring

private theorem rejects_1_6 : rejects 1 6 5 cs_1_6 := by
  unfold rejects
  decide +kernel

private def cs_1_18 : List ℕ := [4, 6876, 4945536, 1511654400, 156728328192]

private theorem identity_1_18 (x : ℕ) : (factors 1 (18*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_18 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_18,polynomial]
  ring

private theorem rejects_1_18 : rejects 1 18 5 cs_1_18 := by
  unfold rejects
  decide +kernel

private def cs_1_54 : List ℕ := [12, 61884, 133529472, 122444006400, 38084983750656]

private theorem identity_1_54 (x : ℕ) : (factors 1 (54*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_54 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_54,polynomial]
  ring

private theorem rejects_1_54 : rejects 1 54 5 cs_1_54 := by
  unfold rejects
  decide +kernel

private def cs_1_4 : List ℕ := [72, 27504, 4396032, 298598400, 6879707136]

private theorem identity_1_4 (x : ℕ) : (factors 1 (4*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_4 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_4,polynomial]
  ring

private theorem rejects_1_4 : rejects 1 4 5 cs_1_4 := by
  unfold rejects
  decide +kernel

private def cs_1_12 : List ℕ := [216, 247536, 118692864, 24186470400, 1671768834048]

private theorem identity_1_12 (x : ℕ) : (factors 1 (12*x^4)).prod =
    1+(x*2)^4*polynomial cs_1_12 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_12,polynomial]
  ring

private theorem rejects_1_12 : rejects 1 12 13 cs_1_12 := by
  unfold rejects
  decide +kernel

private def cs_1_36 : List ℕ := [8, 27504, 39564288, 24186470400, 5015306502144]

private theorem identity_1_36 (x : ℕ) : (factors 1 (36*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_36 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_36,polynomial]
  ring

private theorem rejects_1_36 : rejects 1 36 5 cs_1_36 := by
  unfold rejects
  decide +kernel

private def cs_1_108 : List ℕ := [24, 247536, 1068235776, 1959104102400, 1218719480020992]

private theorem identity_1_108 (x : ℕ) : (factors 1 (108*x^4)).prod =
    1+(x*6)^4*polynomial cs_1_108 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_108,polynomial]
  ring

private theorem rejects_1_108 : rejects 1 108 5 cs_1_108 := by
  unfold rejects
  decide +kernel

private def cs_1_8 : List ℕ := [9, 6876, 2198016, 298598400, 13759414272]

private theorem identity_1_8 (x : ℕ) : (factors 1 (8*x^4)).prod =
    1+(x*4)^4*polynomial cs_1_8 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_8,polynomial]
  ring

private theorem rejects_1_8 : rejects 1 8 5 cs_1_8 := by
  unfold rejects
  decide +kernel

private def cs_1_24 : List ℕ := [27, 61884, 59346432, 24186470400, 3343537668096]

private theorem identity_1_24 (x : ℕ) : (factors 1 (24*x^4)).prod =
    1+(x*4)^4*polynomial cs_1_24 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_24,polynomial]
  ring

private theorem rejects_1_24 : rejects 1 24 4 cs_1_24 := by
  unfold rejects
  decide +kernel

private def cs_1_216 : List ℕ := [3, 61884, 534117888, 1959104102400, 2437438960041984]

private theorem identity_1_216 (x : ℕ) : (factors 1 (216*x^4)).prod =
    1+(x*12)^4*polynomial cs_1_216 (x^4) := by
  simp only [factors,slopes_1,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_1_216,polynomial]
  ring

private theorem rejects_1_216 : rejects 1 216 4 cs_1_216 := by
  unfold rejects
  decide +kernel

private theorem rank_1 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 1 t, p.Prime) (he : (factors 1 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 1 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 1 1 2 5 cs_1_1 (by decide) (by decide)
      identity_1_1 rejects_1_1 x k hx ht hp he
  · exact use_finite_cell 1 3 2 5 cs_1_3 (by decide) (by decide)
      identity_1_3 rejects_1_3 x k hx ht hp he
  · exact use_finite_cell 1 9 6 5 cs_1_9 (by decide) (by decide)
      identity_1_9 rejects_1_9 x k hx ht hp he
  · exact use_finite_cell 1 27 6 8 cs_1_27 (by decide) (by decide)
      identity_1_27 rejects_1_27 x k hx ht hp he
  · exact use_finite_cell 1 2 2 17 cs_1_2 (by decide) (by decide)
      identity_1_2 rejects_1_2 x k hx ht hp he
  · exact use_finite_cell 1 6 2 5 cs_1_6 (by decide) (by decide)
      identity_1_6 rejects_1_6 x k hx ht hp he
  · exact use_finite_cell 1 18 6 5 cs_1_18 (by decide) (by decide)
      identity_1_18 rejects_1_18 x k hx ht hp he
  · exact use_finite_cell 1 54 6 5 cs_1_54 (by decide) (by decide)
      identity_1_54 rejects_1_54 x k hx ht hp he
  · exact use_finite_cell 1 4 2 5 cs_1_4 (by decide) (by decide)
      identity_1_4 rejects_1_4 x k hx ht hp he
  · exact use_finite_cell 1 12 2 13 cs_1_12 (by decide) (by decide)
      identity_1_12 rejects_1_12 x k hx ht hp he
  · exact use_finite_cell 1 36 6 5 cs_1_36 (by decide) (by decide)
      identity_1_36 rejects_1_36 x k hx ht hp he
  · exact use_finite_cell 1 108 6 5 cs_1_108 (by decide) (by decide)
      identity_1_108 rejects_1_108 x k hx ht hp he
  · exact use_finite_cell 1 8 4 5 cs_1_8 (by decide) (by decide)
      identity_1_8 rejects_1_8 x k hx ht hp he
  · exact use_finite_cell 1 24 4 4 cs_1_24 (by decide) (by decide)
      identity_1_24 rejects_1_24 x k hx ht hp he
  · exact use_sophie_cell 1 x k hx (by decide) hp
  · exact use_finite_cell 1 216 12 4 cs_1_216 (by decide) (by decide)
      identity_1_216 rejects_1_216 x k hx ht hp he

private theorem slopes_2 : slopes 2 = [24, 48, 72, 144, 288, 576] := by decide +kernel

private def cs_2_1 : List ℕ := [72, 27612, 4510080, 335176704, 10964533248, 123834728448]

private theorem identity_2_1 (x : ℕ) : (factors 2 (1*x^4)).prod =
    1+(x*2)^4*polynomial cs_2_1 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_1,polynomial]
  ring

private theorem rejects_2_1 : rejects 2 1 5 cs_2_1 := by
  unfold rejects
  decide +kernel

private def cs_2_3 : List ℕ := [216, 248508, 121772160, 27149313024, 2664381579264, 90275517038592]

private theorem identity_2_3 (x : ℕ) : (factors 2 (3*x^4)).prod =
    1+(x*2)^4*polynomial cs_2_3 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_3,polynomial]
  ring

private theorem rejects_2_3 : rejects 2 3 16 cs_2_3 := by
  unfold rejects
  decide +kernel

private def cs_2_9 : List ℕ := [8, 27612, 40590720, 27149313024, 7993144737792, 812479653347328]

private theorem identity_2_9 (x : ℕ) : (factors 2 (9*x^4)).prod =
    1+(x*6)^4*polynomial cs_2_9 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_9,polynomial]
  ring

private theorem rejects_2_9 : rejects 2 9 5 cs_2_9 := by
  unfold rejects
  decide +kernel

private def cs_2_27 : List ℕ := [24, 248508, 1095949440, 2199094354944, 1942334171283456, 592297667290202112]

private theorem identity_2_27 (x : ℕ) : (factors 2 (27*x^4)).prod =
    1+(x*6)^4*polynomial cs_2_27 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_27,polynomial]
  ring

private theorem rejects_2_27 : rejects 2 27 5 cs_2_27 := by
  unfold rejects
  decide +kernel

private def cs_2_2 : List ℕ := [9, 6903, 2255040, 335176704, 21929066496, 495338913792]

private theorem identity_2_2 (x : ℕ) : (factors 2 (2*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_2 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_2,polynomial]
  ring

private theorem rejects_2_2 : rejects 2 2 5 cs_2_2 := by
  unfold rejects
  decide +kernel

private def cs_2_6 : List ℕ := [27, 62127, 60886080, 27149313024, 5328763158528, 361102068154368]

private theorem identity_2_6 (x : ℕ) : (factors 2 (6*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_6 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_6,polynomial]
  ring

private theorem rejects_2_6 : rejects 2 6 4 cs_2_6 := by
  unfold rejects
  decide +kernel

private def cs_2_54 : List ℕ := [3, 62127, 547974720, 2199094354944, 3884668342566912, 2369190669160808448]

private theorem identity_2_54 (x : ℕ) : (factors 2 (54*x^4)).prod =
    1+(x*12)^4*polynomial cs_2_54 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_54,polynomial]
  ring

private theorem rejects_2_54 : rejects 2 54 4 cs_2_54 := by
  unfold rejects
  decide +kernel

private def cs_2_4 : List ℕ := [18, 27612, 18040320, 5362827264, 701730127872, 31701690482688]

private theorem identity_2_4 (x : ℕ) : (factors 2 (4*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_4 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_4,polynomial]
  ring

private theorem rejects_2_4 : rejects 2 4 4 cs_2_4 := by
  unfold rejects
  decide +kernel

private def cs_2_12 : List ℕ := [54, 248508, 487088640, 434389008384, 170520421072896, 23110532361879552]

private theorem identity_2_12 (x : ℕ) : (factors 2 (12*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_12 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_12,polynomial]
  ring

private theorem rejects_2_12 : rejects 2 12 4 cs_2_12 := by
  unfold rejects
  decide +kernel

private def cs_2_36 : List ℕ := [2, 27612, 162362880, 434389008384, 511561263218688, 207994791256915968]

private theorem identity_2_36 (x : ℕ) : (factors 2 (36*x^4)).prod =
    1+(x*12)^4*polynomial cs_2_36 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_36,polynomial]
  ring

private theorem rejects_2_36 : rejects 2 36 4 cs_2_36 := by
  unfold rejects
  decide +kernel

private def cs_2_108 : List ℕ := [6, 248508, 4383797760, 35185509679104, 124309386962141184, 151628202826291740672]

private theorem identity_2_108 (x : ℕ) : (factors 2 (108*x^4)).prod =
    1+(x*12)^4*polynomial cs_2_108 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_108,polynomial]
  ring

private theorem rejects_2_108 : rejects 2 108 4 cs_2_108 := by
  unfold rejects
  decide +kernel

private def cs_2_8 : List ℕ := [36, 110448, 144322560, 85805236224, 22455364091904, 2028908190892032]

private theorem identity_2_8 (x : ℕ) : (factors 2 (8*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_8 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_8,polynomial]
  ring

private theorem rejects_2_8 : rejects 2 8 8 cs_2_8 := by
  unfold rejects
  decide +kernel

private def cs_2_24 : List ℕ := [108, 994032, 3896709120, 6950224134144, 5456653474332672, 1479074071160291328]

private theorem identity_2_24 (x : ℕ) : (factors 2 (24*x^4)).prod =
    1+(x*4)^4*polynomial cs_2_24 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_24,polynomial]
  ring

private theorem rejects_2_24 : rejects 2 24 5 cs_2_24 := by
  unfold rejects
  decide +kernel

private def cs_2_72 : List ℕ := [4, 110448, 1298903040, 6950224134144, 16369960422998016, 13311666640442621952]

private theorem identity_2_72 (x : ℕ) : (factors 2 (72*x^4)).prod =
    1+(x*12)^4*polynomial cs_2_72 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_72,polynomial]
  ring

private theorem rejects_2_72 : rejects 2 72 5 cs_2_72 := by
  unfold rejects
  decide +kernel

private def cs_2_216 : List ℕ := [12, 994032, 35070382080, 562968154865664, 3977900382788517888, 9704204980882671403008]

private theorem identity_2_216 (x : ℕ) : (factors 2 (216*x^4)).prod =
    1+(x*12)^4*polynomial cs_2_216 (x^4) := by
  simp only [factors,slopes_2,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_2_216,polynomial]
  ring

private theorem rejects_2_216 : rejects 2 216 5 cs_2_216 := by
  unfold rejects
  decide +kernel

private theorem rank_2 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 2 t, p.Prime) (he : (factors 2 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 2 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 2 1 2 5 cs_2_1 (by decide) (by decide)
      identity_2_1 rejects_2_1 x k hx ht hp he
  · exact use_finite_cell 2 3 2 16 cs_2_3 (by decide) (by decide)
      identity_2_3 rejects_2_3 x k hx ht hp he
  · exact use_finite_cell 2 9 6 5 cs_2_9 (by decide) (by decide)
      identity_2_9 rejects_2_9 x k hx ht hp he
  · exact use_finite_cell 2 27 6 5 cs_2_27 (by decide) (by decide)
      identity_2_27 rejects_2_27 x k hx ht hp he
  · exact use_finite_cell 2 2 4 5 cs_2_2 (by decide) (by decide)
      identity_2_2 rejects_2_2 x k hx ht hp he
  · exact use_finite_cell 2 6 4 4 cs_2_6 (by decide) (by decide)
      identity_2_6 rejects_2_6 x k hx ht hp he
  · exact use_sophie_cell 2 x k hx (by decide) hp
  · exact use_finite_cell 2 54 12 4 cs_2_54 (by decide) (by decide)
      identity_2_54 rejects_2_54 x k hx ht hp he
  · exact use_finite_cell 2 4 4 4 cs_2_4 (by decide) (by decide)
      identity_2_4 rejects_2_4 x k hx ht hp he
  · exact use_finite_cell 2 12 4 4 cs_2_12 (by decide) (by decide)
      identity_2_12 rejects_2_12 x k hx ht hp he
  · exact use_finite_cell 2 36 12 4 cs_2_36 (by decide) (by decide)
      identity_2_36 rejects_2_36 x k hx ht hp he
  · exact use_finite_cell 2 108 12 4 cs_2_108 (by decide) (by decide)
      identity_2_108 rejects_2_108 x k hx ht hp he
  · exact use_finite_cell 2 8 4 8 cs_2_8 (by decide) (by decide)
      identity_2_8 rejects_2_8 x k hx ht hp he
  · exact use_finite_cell 2 24 4 5 cs_2_24 (by decide) (by decide)
      identity_2_24 rejects_2_24 x k hx ht hp he
  · exact use_finite_cell 2 72 12 5 cs_2_72 (by decide) (by decide)
      identity_2_72 rejects_2_72 x k hx ht hp he
  · exact use_finite_cell 2 216 12 5 cs_2_216 (by decide) (by decide)
      identity_2_216 rejects_2_216 x k hx ht hp he

private theorem slopes_3 : slopes 3 = [48, 96, 144, 288, 576, 1152, 2304] := by decide +kernel

private def cs_3_1 : List ℕ := [18, 27639, 18159552, 5530788864, 794176192512, 51019908120576, 1141260857376768]

private theorem identity_3_1 (x : ℕ) : (factors 3 (1*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_1 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_1,polynomial]
  ring

private theorem rejects_3_1 : rejects 3 1 5 cs_3_1 := by
  unfold rejects
  decide +kernel

private def cs_3_3 : List ℕ := [54, 248751, 490307904, 447993897984, 192984814780416, 37193513019899904, 2495937495082991616]

private theorem identity_3_3 (x : ℕ) : (factors 3 (3*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_3 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_3,polynomial]
  ring

private theorem rejects_3_3 : rejects 3 3 5 cs_3_3 := by
  unfold rejects
  decide +kernel

private def cs_3_9 : List ℕ := [2, 27639, 163435968, 447993897984, 578954444341248, 334741617179099136, 67390312367240773632]

private theorem identity_3_9 (x : ℕ) : (factors 3 (9*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_9 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_9,polynomial]
  ring

private theorem rejects_3_9 : rejects 3 9 5 cs_3_9 := by
  unfold rejects
  decide +kernel

private def cs_3_27 : List ℕ := [6, 248751, 4412771136, 36287505736704, 140685929974923264, 244026638923563270144, 147382613147155571933184]

private theorem identity_3_27 (x : ℕ) : (factors 3 (27*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_27 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_27,polynomial]
  ring

private theorem rejects_3_27 : rejects 3 27 8 cs_3_27 := by
  unfold rejects
  decide +kernel

private def cs_3_2 : List ℕ := [36, 110556, 145276416, 88492621824, 25413638160384, 3265274119716864, 146081389744226304]

private theorem identity_3_2 (x : ℕ) : (factors 3 (2*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_2 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_2,polynomial]
  ring

private theorem rejects_3_2 : rejects 3 2 17 cs_3_2 := by
  unfold rejects
  decide +kernel

private def cs_3_6 : List ℕ := [108, 995004, 3922463232, 7167902367744, 6175514072973312, 2380384833273593856, 319479999370622926848]

private theorem identity_3_6 (x : ℕ) : (factors 3 (6*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_6 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_6,polynomial]
  ring

private theorem rejects_3_6 : rejects 3 6 5 cs_3_6 := by
  unfold rejects
  decide +kernel

private def cs_3_18 : List ℕ := [4, 110556, 1307487744, 7167902367744, 18526542218919936, 21423463499462344704, 8625959983006819024896]

private theorem identity_3_18 (x : ℕ) : (factors 3 (18*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_18 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_18,polynomial]
  ring

private theorem rejects_3_18 : rejects 3 18 5 cs_3_18 := by
  unfold rejects
  decide +kernel

private def cs_3_54 : List ℕ := [12, 995004, 35302169088, 580600091787264, 4501949759197544448, 15617704891108049289216, 18864974482835913207447552]

private theorem identity_3_54 (x : ℕ) : (factors 3 (54*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_54 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_54,polynomial]
  ring

private theorem rejects_3_54 : rejects 3 54 5 cs_3_54 := by
  unfold rejects
  decide +kernel

private def cs_3_4 : List ℕ := [72, 442224, 1162211328, 1415881949184, 813236421132288, 208977543661879296, 18698417887260966912]

private theorem identity_3_4 (x : ℕ) : (factors 3 (4*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_4 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_4,polynomial]
  ring

private theorem rejects_3_4 : rejects 3 4 5 cs_3_4 := by
  unfold rejects
  decide +kernel

private def cs_3_12 : List ℕ := [216, 3980016, 31379705856, 114686437883904, 197616450335145984, 152344629329510006784, 40893439919439734636544]

private theorem identity_3_12 (x : ℕ) : (factors 3 (12*x^4)).prod =
    1+(x*4)^4*polynomial cs_3_12 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_12,polynomial]
  ring

private theorem rejects_3_12 : rejects 3 12 13 cs_3_12 := by
  unfold rejects
  decide +kernel

private def cs_3_36 : List ℕ := [8, 442224, 10459901952, 114686437883904, 592849351005437952, 1371101663965590061056, 1104122877824872835186688]

private theorem identity_3_36 (x : ℕ) : (factors 3 (36*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_36 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_36,polynomial]
  ring

private theorem rejects_3_36 : rejects 3 36 5 cs_3_36 := by
  unfold rejects
  decide +kernel

private def cs_3_108 : List ℕ := [24, 3980016, 282417352704, 9289601468596224, 144062392294321422336, 999533113030915154509824, 2414716733802996890553286656]

private theorem identity_3_108 (x : ℕ) : (factors 3 (108*x^4)).prod =
    1+(x*12)^4*polynomial cs_3_108 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_108,polynomial]
  ring

private theorem rejects_3_108 : rejects 3 108 5 cs_3_108 := by
  unfold rejects
  decide +kernel

private def cs_3_8 : List ℕ := [9, 110556, 581105664, 1415881949184, 1626472842264576, 835910174647517184, 149587343098087735296]

private theorem identity_3_8 (x : ℕ) : (factors 3 (8*x^4)).prod =
    1+(x*8)^4*polynomial cs_3_8 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_8,polynomial]
  ring

private theorem rejects_3_8 : rejects 3 8 5 cs_3_8 := by
  unfold rejects
  decide +kernel

private def cs_3_24 : List ℕ := [27, 995004, 15689852928, 114686437883904, 395232900670291968, 609378517318040027136, 327147519355517877092352]

private theorem identity_3_24 (x : ℕ) : (factors 3 (24*x^4)).prod =
    1+(x*8)^4*polynomial cs_3_24 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_24,polynomial]
  ring

private theorem rejects_3_24 : rejects 3 24 4 cs_3_24 := by
  unfold rejects
  decide +kernel

private def cs_3_216 : List ℕ := [3, 995004, 141208676352, 9289601468596224, 288124784588642844672, 3998132452123660618039296, 19317733870423975124426293248]

private theorem identity_3_216 (x : ℕ) : (factors 3 (216*x^4)).prod =
    1+(x*24)^4*polynomial cs_3_216 (x^4) := by
  simp only [factors,slopes_3,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_3_216,polynomial]
  ring

private theorem rejects_3_216 : rejects 3 216 4 cs_3_216 := by
  unfold rejects
  decide +kernel

private theorem rank_3 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 3 t, p.Prime) (he : (factors 3 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 3 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 3 1 4 5 cs_3_1 (by decide) (by decide)
      identity_3_1 rejects_3_1 x k hx ht hp he
  · exact use_finite_cell 3 3 4 5 cs_3_3 (by decide) (by decide)
      identity_3_3 rejects_3_3 x k hx ht hp he
  · exact use_finite_cell 3 9 12 5 cs_3_9 (by decide) (by decide)
      identity_3_9 rejects_3_9 x k hx ht hp he
  · exact use_finite_cell 3 27 12 8 cs_3_27 (by decide) (by decide)
      identity_3_27 rejects_3_27 x k hx ht hp he
  · exact use_finite_cell 3 2 4 17 cs_3_2 (by decide) (by decide)
      identity_3_2 rejects_3_2 x k hx ht hp he
  · exact use_finite_cell 3 6 4 5 cs_3_6 (by decide) (by decide)
      identity_3_6 rejects_3_6 x k hx ht hp he
  · exact use_finite_cell 3 18 12 5 cs_3_18 (by decide) (by decide)
      identity_3_18 rejects_3_18 x k hx ht hp he
  · exact use_finite_cell 3 54 12 5 cs_3_54 (by decide) (by decide)
      identity_3_54 rejects_3_54 x k hx ht hp he
  · exact use_finite_cell 3 4 4 5 cs_3_4 (by decide) (by decide)
      identity_3_4 rejects_3_4 x k hx ht hp he
  · exact use_finite_cell 3 12 4 13 cs_3_12 (by decide) (by decide)
      identity_3_12 rejects_3_12 x k hx ht hp he
  · exact use_finite_cell 3 36 12 5 cs_3_36 (by decide) (by decide)
      identity_3_36 rejects_3_36 x k hx ht hp he
  · exact use_finite_cell 3 108 12 5 cs_3_108 (by decide) (by decide)
      identity_3_108 rejects_3_108 x k hx ht hp he
  · exact use_finite_cell 3 8 8 5 cs_3_8 (by decide) (by decide)
      identity_3_8 rejects_3_8 x k hx ht hp he
  · exact use_finite_cell 3 24 8 4 cs_3_24 (by decide) (by decide)
      identity_3_24 rejects_3_24 x k hx ht hp he
  · exact use_sophie_cell 3 x k hx (by decide) hp
  · exact use_finite_cell 3 216 24 4 cs_3_216 (by decide) (by decide)
      identity_3_216 rejects_3_216 x k hx ht hp he

private theorem slopes_4 : slopes 4 = [96, 192, 288, 576, 1152, 2304, 4608, 9216] := by decide +kernel

private def cs_4_1 : List ℕ := [72, 442332, 1164160512, 1427360071680, 840961640890368, 237477363405815808, 30238847677054844928, 1346286087882789617664]

private theorem identity_4_1 (x : ℕ) : (factors 4 (1*x^4)).prod =
    1+(x*4)^4*polynomial cs_4_1 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_1,polynomial]
  ring

private theorem rejects_4_1 : rejects 4 1 5 cs_4_1 := by
  unfold rejects
  decide +kernel

private def cs_4_3 : List ℕ := [216, 3980988, 31432333824, 115616165806080, 204353678736359424, 173120997922839724032, 66132359869718945857536, 8832983022598982681493504]

private theorem identity_4_3 (x : ℕ) : (factors 4 (3*x^4)).prod =
    1+(x*4)^4*polynomial cs_4_3 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_3,polynomial]
  ring

private theorem rejects_4_3 : rejects 4 3 13 cs_4_3 := by
  unfold rejects
  decide +kernel

private def cs_4_9 : List ℕ := [8, 442332, 10477444608, 115616165806080, 613061036209078272, 1558088981305557516288, 1785573716482411538153472, 715471624830517597200973824]

private theorem identity_4_9 (x : ℕ) : (factors 4 (9*x^4)).prod =
    1+(x*12)^4*polynomial cs_4_9 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_9,polynomial]
  ring

private theorem rejects_4_9 : rejects 4 9 5 cs_4_9 := by
  unfold rejects
  decide +kernel

private def cs_4_27 : List ℕ := [24, 3980988, 282891004416, 9364909430292480, 148973831798806020096, 1135846867371751429373952, 3905049717947034033941643264, 4694209330513025955235589259264]

private theorem identity_4_27 (x : ℕ) : (factors 4 (27*x^4)).prod =
    1+(x*12)^4*polynomial cs_4_27 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_27,polynomial]
  ring

private theorem rejects_4_27 : rejects 4 27 5 cs_4_27 := by
  unfold rejects
  decide +kernel

private def cs_4_2 : List ℕ := [9, 110583, 582080256, 1427360071680, 1681923281780736, 949909453623263232, 241910781416438759424, 21540577406124633882624]

private theorem identity_4_2 (x : ℕ) : (factors 4 (2*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_2 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_2,polynomial]
  ring

private theorem rejects_4_2 : rejects 4 2 5 cs_4_2 := by
  unfold rejects
  decide +kernel

private def cs_4_6 : List ℕ := [27, 995247, 15716166912, 115616165806080, 408707357472718848, 692483991691358896128, 529058878957751566860288, 141327728361583722903896064]

private theorem identity_4_6 (x : ℕ) : (factors 4 (6*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_6 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_6,polynomial]
  ring

private theorem rejects_4_6 : rejects 4 6 4 cs_4_6 := by
  unfold rejects
  decide +kernel

private def cs_4_54 : List ℕ := [3, 995247, 141445502208, 9364909430292480, 297947663597612040192, 4543387469487005717495808, 31240397743576272271533146112, 75107349288208415283769428148224]

private theorem identity_4_54 (x : ℕ) : (factors 4 (54*x^4)).prod =
    1+(x*24)^4*polynomial cs_4_54 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_54,polynomial]
  ring

private theorem rejects_4_54 : rejects 4 54 4 cs_4_54 := by
  unfold rejects
  decide +kernel

private def cs_4_4 : List ℕ := [18, 442332, 4656642048, 22837761146880, 53821545016983552, 60794205031888846848, 30964580021304161206272, 5514387815967906273951744]

private theorem identity_4_4 (x : ℕ) : (factors 4 (4*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_4 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_4,polynomial]
  ring

private theorem rejects_4_4 : rejects 4 4 4 cs_4_4 := by
  unfold rejects
  decide +kernel

private def cs_4_12 : List ℕ := [54, 3980988, 125729335296, 1849858652897280, 13078635439127003136, 44318975468246969352192, 67719536506592200558116864, 36179898460565433063397392384]

private theorem identity_4_12 (x : ℕ) : (factors 4 (12*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_12 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_12,polynomial]
  ring

private theorem rejects_4_12 : rejects 4 12 4 cs_4_12 := by
  unfold rejects
  decide +kernel

private def cs_4_36 : List ℕ := [2, 442332, 41909778432, 1849858652897280, 39235906317381009408, 398870779214222724169728, 1828427485677989415069155328, 2930571775305800078135188783104]

private theorem identity_4_36 (x : ℕ) : (factors 4 (36*x^4)).prod =
    1+(x*24)^4*polynomial cs_4_36 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_36,polynomial]
  ring

private theorem rejects_4_36 : rejects 4 36 4 cs_4_36 := by
  unfold rejects
  decide +kernel

private def cs_4_108 : List ℕ := [6, 3980988, 1131564017664, 149838550884679680, 9534325235123585286144, 290776798047168365919731712, 3998770911177762850756242702336, 19227481417781354312644973605945344]

private theorem identity_4_108 (x : ℕ) : (factors 4 (108*x^4)).prod =
    1+(x*24)^4*polynomial cs_4_108 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_108,polynomial]
  ring

private theorem rejects_4_108 : rejects 4 108 4 cs_4_108 := by
  unfold rejects
  decide +kernel

private def cs_4_8 : List ℕ := [36, 1769328, 37253136384, 365404178350080, 1722289440543473664, 3890829122040886198272, 3963466242726932634402816, 1411683280887784006131646464]

private theorem identity_4_8 (x : ℕ) : (factors 4 (8*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_8 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_8,polynomial]
  ring

private theorem rejects_4_8 : rejects 4 8 8 cs_4_8 := by
  unfold rejects
  decide +kernel

private def cs_4_24 : List ℕ := [108, 15923952, 1005834682368, 29597738446356480, 418516334052064100352, 2836414429967806038540288, 8668100672843801671438958592, 9262054005904750864229732450304]

private theorem identity_4_24 (x : ℕ) : (factors 4 (24*x^4)).prod =
    1+(x*8)^4*polynomial cs_4_24 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_24,polynomial]
  ring

private theorem rejects_4_24 : rejects 4 24 5 cs_4_24 := by
  unfold rejects
  decide +kernel

private def cs_4_72 : List ℕ := [4, 1769328, 335278227456, 29597738446356480, 1255549002156192301056, 25527729869710254346862592, 234038718166782645128851881984, 750226374478284820002608328474624]

private theorem identity_4_72 (x : ℕ) : (factors 4 (72*x^4)).prod =
    1+(x*24)^4*polynomial cs_4_72 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_72,polynomial]
  ring

private theorem rejects_4_72 : rejects 4 72 5 cs_4_72 := by
  unfold rejects
  decide +kernel

private def cs_4_216 : List ℕ := [12, 15923952, 9052512141312, 2397416814154874880, 305098407523954729156608, 18609715075018775418862829568, 511842676630753644896799065899008, 4922235242952026704037113243122008064]

private theorem identity_4_216 (x : ℕ) : (factors 4 (216*x^4)).prod =
    1+(x*24)^4*polynomial cs_4_216 (x^4) := by
  simp only [factors,slopes_4,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_4_216,polynomial]
  ring

private theorem rejects_4_216 : rejects 4 216 5 cs_4_216 := by
  unfold rejects
  decide +kernel

private theorem rank_4 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 4 t, p.Prime) (he : (factors 4 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 4 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 4 1 4 5 cs_4_1 (by decide) (by decide)
      identity_4_1 rejects_4_1 x k hx ht hp he
  · exact use_finite_cell 4 3 4 13 cs_4_3 (by decide) (by decide)
      identity_4_3 rejects_4_3 x k hx ht hp he
  · exact use_finite_cell 4 9 12 5 cs_4_9 (by decide) (by decide)
      identity_4_9 rejects_4_9 x k hx ht hp he
  · exact use_finite_cell 4 27 12 5 cs_4_27 (by decide) (by decide)
      identity_4_27 rejects_4_27 x k hx ht hp he
  · exact use_finite_cell 4 2 8 5 cs_4_2 (by decide) (by decide)
      identity_4_2 rejects_4_2 x k hx ht hp he
  · exact use_finite_cell 4 6 8 4 cs_4_6 (by decide) (by decide)
      identity_4_6 rejects_4_6 x k hx ht hp he
  · exact use_sophie_cell 4 x k hx (by decide) hp
  · exact use_finite_cell 4 54 24 4 cs_4_54 (by decide) (by decide)
      identity_4_54 rejects_4_54 x k hx ht hp he
  · exact use_finite_cell 4 4 8 4 cs_4_4 (by decide) (by decide)
      identity_4_4 rejects_4_4 x k hx ht hp he
  · exact use_finite_cell 4 12 8 4 cs_4_12 (by decide) (by decide)
      identity_4_12 rejects_4_12 x k hx ht hp he
  · exact use_finite_cell 4 36 24 4 cs_4_36 (by decide) (by decide)
      identity_4_36 rejects_4_36 x k hx ht hp he
  · exact use_finite_cell 4 108 24 4 cs_4_108 (by decide) (by decide)
      identity_4_108 rejects_4_108 x k hx ht hp he
  · exact use_finite_cell 4 8 8 8 cs_4_8 (by decide) (by decide)
      identity_4_8 rejects_4_8 x k hx ht hp he
  · exact use_finite_cell 4 24 8 5 cs_4_24 (by decide) (by decide)
      identity_4_24 rejects_4_24 x k hx ht hp he
  · exact use_finite_cell 4 72 24 5 cs_4_72 (by decide) (by decide)
      identity_4_72 rejects_4_72 x k hx ht hp he
  · exact use_finite_cell 4 216 24 5 cs_4_216 (by decide) (by decide)
      identity_4_216 rejects_4_216 x k hx ht hp he

private theorem slopes_5 : slopes 5 = [192, 384, 576, 1152, 2304, 4608, 9216, 18432, 36864] := by decide +kernel

private def cs_5_1 : List ℕ := [18, 442359, 4658611968, 22885166628864, 54300124964192256, 62952329313188315136, 35259372879784414543872, 8939339623541723061288960, 794071845499378503449051136]

private theorem identity_5_1 (x : ℕ) : (factors 5 (1*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_1 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_1,polynomial]
  ring

private theorem rejects_5_1 : rejects 5 1 5 cs_5_1 := by
  unfold rejects
  decide +kernel

private def cs_5_3 : List ℕ := [54, 3981231, 125782523136, 1853698496937984, 13194930366298718208, 45892248069314281734144, 77112248488088514607448064, 58651007270057245005116866560, 15629716134964267083387673509888]

private theorem identity_5_3 (x : ℕ) : (factors 5 (3*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_3 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_3,polynomial]
  ring

private theorem rejects_5_3 : rejects 5 3 5 cs_5_3 := by
  unfold rejects
  decide +kernel

private def cs_5_9 : List ℕ := [2, 442359, 41927507712, 1853698496937984, 39584791098896154624, 413030232623828535607296, 2082030709178389894401097728, 4750731588874636845414466191360, 3798021020796316901263204662902784]

private theorem identity_5_9 (x : ℕ) : (factors 5 (9*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_9 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_9,polynomial]
  ring

private theorem rejects_5_9 : rejects 5 9 5 cs_5_9 := by
  unfold rejects
  decide +kernel

private def cs_5_27 : List ℕ := [6, 3981231, 1132042708224, 150149578251976704, 9619104237031765573632, 301099039582771002457718784, 4553401160973138699055200731136, 31169549954606492342764312681512960, 74756447752333905567563657379915497472]

private theorem identity_5_27 (x : ℕ) : (factors 5 (27*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_27 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_27,polynomial]
  ring

private theorem rejects_5_27 : rejects 5 27 8 cs_5_27 := by
  unfold rejects
  decide +kernel

private def cs_5_2 : List ℕ := [36, 1769436, 37268895744, 366162666061824, 1737603998854152192, 4028949076044052168704, 4513199728612405061615616, 2288470943626681103689973760, 406564784895681793765914181632]

private theorem identity_5_2 (x : ℕ) : (factors 5 (2*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_2 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_2,polynomial]
  ring

private theorem rejects_5_2 : rejects 5 2 17 cs_5_2 := by
  unfold rejects
  decide +kernel

private def cs_5_6 : List ℕ := [108, 15924924, 1006260185088, 29659175951007744, 422237771721558982656, 2937103876436114030985216, 9870367806475329869753352192, 15014657861134654721309917839360, 8002414661101704746694488837062656]

private theorem identity_5_6 (x : ℕ) : (factors 5 (6*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_6 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_6,polynomial]
  ring

private theorem rejects_5_6 : rejects 5 6 5 cs_5_6 := by
  unfold rejects
  decide +kernel

private def cs_5_18 : List ℕ := [4, 1769436, 335420061696, 29659175951007744, 1266713315164676947968, 26433934887925026278866944, 266499930774833906483340509184, 1216187286751907032426103344988160, 1944586762647714253446760787406225408]

private theorem identity_5_18 (x : ℕ) : (factors 5 (18*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_18 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_18,polynomial]
  ring

private theorem rejects_5_18 : rejects 5 18 5 cs_5_18 := by
  unfold rejects
  decide +kernel

private def cs_5_54 : List ℕ := [12, 15924924, 9056341665792, 2402393252031627264, 307811335585016498356224, 19270338533297344157294002176, 582835348604561753479065693585408, 7979404788379262039747664046467317760, 38275301249194959650592592578516734705664]

private theorem identity_5_54 (x : ℕ) : (factors 5 (54*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_54 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_54,polynomial]
  ring

private theorem rejects_5_54 : rejects 5 54 5 cs_5_54 := by
  unfold rejects
  decide +kernel

private def cs_5_4 : List ℕ := [72, 7077744, 298151165952, 5858602656989184, 55603327963332870144, 257852740866819338797056, 577689565262387847886798848, 585848561568430362544633282560, 208161169866589078408148060995584]

private theorem identity_5_4 (x : ℕ) : (factors 5 (4*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_4 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_4,polynomial]
  ring

private theorem rejects_5_4 : rejects 5 4 5 cs_5_4 := by
  unfold rejects
  decide +kernel

private def cs_5_12 : List ℕ := [216, 63699696, 8050081480704, 474546815216123904, 13511608695089887444992, 187974648091911297983053824, 1263407079228842223328429080576, 3843752412450471608655338966876160, 4097236306484072830307578284576079872]

private theorem identity_5_12 (x : ℕ) : (factors 5 (12*x^4)).prod =
    1+(x*8)^4*polynomial cs_5_12 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_12,polynomial]
  ring

private theorem rejects_5_12 : rejects 5 12 13 cs_5_12 := by
  unfold rejects
  decide +kernel

private def cs_5_36 : List ℕ := [8, 7077744, 2683360493568, 474546815216123904, 40534826085269662334976, 1691771832827201681847484416, 34111991139178740029867585175552, 311343945408488200301082456316968960, 995628422475629697764741523151987408896]

private theorem identity_5_36 (x : ℕ) : (factors 5 (36*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_36 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_36,polynomial]
  ring

private theorem rejects_5_36 : rejects 5 36 5 cs_5_36 := by
  unfold rejects
  decide +kernel

private def cs_5_108 : List ℕ := [24, 63699696, 72450733326336, 38438292032506036224, 9849962738720527947399168, 1233301666131030026066816139264, 74602924621383904445320408778932224, 2042727625825091082175401995895633346560, 19596954239587819341103407400200568169299968]

private theorem identity_5_108 (x : ℕ) : (factors 5 (108*x^4)).prod =
    1+(x*24)^4*polynomial cs_5_108 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_108,polynomial]
  ring

private theorem rejects_5_108 : rejects 5 108 5 cs_5_108 := by
  unfold rejects
  decide +kernel

private def cs_5_8 : List ℕ := [9, 1769436, 149075582976, 5858602656989184, 111206655926665740288, 1031410963467277355188224, 4621516522099102783094390784, 9373576985094885800714132520960, 6661157435730850509060737951858688]

private theorem identity_5_8 (x : ℕ) : (factors 5 (8*x^4)).prod =
    1+(x*16)^4*polynomial cs_5_8 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_8,polynomial]
  ring

private theorem rejects_5_8 : rejects 5 8 5 cs_5_8 := by
  unfold rejects
  decide +kernel

private def cs_5_24 : List ℕ := [27, 15924924, 4025040740352, 474546815216123904, 27023217390179774889984, 751898592367645191932215296, 10107256633830737786627432644608, 61500038599207545738485423470018560, 131111561807490330569842505106434555904]

private theorem identity_5_24 (x : ℕ) : (factors 5 (24*x^4)).prod =
    1+(x*16)^4*polynomial cs_5_24 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_24,polynomial]
  ring

private theorem rejects_5_24 : rejects 5 24 4 cs_5_24 := by
  unfold rejects
  decide +kernel

private def cs_5_216 : List ℕ := [3, 15924924, 36225366663168, 38438292032506036224, 19699925477441055894798336, 4933206664524120104267264557056, 596823396971071235562563270231457792, 32683642013201457314806431934330133544960, 627102535666810218915309036806418181417598976]

private theorem identity_5_216 (x : ℕ) : (factors 5 (216*x^4)).prod =
    1+(x*48)^4*polynomial cs_5_216 (x^4) := by
  simp only [factors,slopes_5,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_5_216,polynomial]
  ring

private theorem rejects_5_216 : rejects 5 216 4 cs_5_216 := by
  unfold rejects
  decide +kernel

private theorem rank_5 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 5 t, p.Prime) (he : (factors 5 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 5 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 5 1 8 5 cs_5_1 (by decide) (by decide)
      identity_5_1 rejects_5_1 x k hx ht hp he
  · exact use_finite_cell 5 3 8 5 cs_5_3 (by decide) (by decide)
      identity_5_3 rejects_5_3 x k hx ht hp he
  · exact use_finite_cell 5 9 24 5 cs_5_9 (by decide) (by decide)
      identity_5_9 rejects_5_9 x k hx ht hp he
  · exact use_finite_cell 5 27 24 8 cs_5_27 (by decide) (by decide)
      identity_5_27 rejects_5_27 x k hx ht hp he
  · exact use_finite_cell 5 2 8 17 cs_5_2 (by decide) (by decide)
      identity_5_2 rejects_5_2 x k hx ht hp he
  · exact use_finite_cell 5 6 8 5 cs_5_6 (by decide) (by decide)
      identity_5_6 rejects_5_6 x k hx ht hp he
  · exact use_finite_cell 5 18 24 5 cs_5_18 (by decide) (by decide)
      identity_5_18 rejects_5_18 x k hx ht hp he
  · exact use_finite_cell 5 54 24 5 cs_5_54 (by decide) (by decide)
      identity_5_54 rejects_5_54 x k hx ht hp he
  · exact use_finite_cell 5 4 8 5 cs_5_4 (by decide) (by decide)
      identity_5_4 rejects_5_4 x k hx ht hp he
  · exact use_finite_cell 5 12 8 13 cs_5_12 (by decide) (by decide)
      identity_5_12 rejects_5_12 x k hx ht hp he
  · exact use_finite_cell 5 36 24 5 cs_5_36 (by decide) (by decide)
      identity_5_36 rejects_5_36 x k hx ht hp he
  · exact use_finite_cell 5 108 24 5 cs_5_108 (by decide) (by decide)
      identity_5_108 rejects_5_108 x k hx ht hp he
  · exact use_finite_cell 5 8 16 5 cs_5_8 (by decide) (by decide)
      identity_5_8 rejects_5_8 x k hx ht hp he
  · exact use_finite_cell 5 24 16 4 cs_5_24 (by decide) (by decide)
      identity_5_24 rejects_5_24 x k hx ht hp he
  · exact use_sophie_cell 5 x k hx (by decide) hp
  · exact use_finite_cell 5 216 48 4 cs_5_216 (by decide) (by decide)
      identity_5_216 rejects_5_216 x k hx ht hp he

private theorem slopes_6 : slopes 6 = [384, 768, 1152, 2304, 4608, 9216, 18432, 36864, 73728, 147456] := by decide +kernel

private def cs_6_1 : List ℕ := [72, 7077852, 298182850560, 5861684956889088, 55730486085666471936, 260249084331081917792256, 598605914685764161650032640, 667786850125897481869282246656, 337855336248311570619474684936192, 59950416921577654581546641566728192]

private theorem identity_6_1 (x : ℕ) : (factors 6 (1*x^4)).prod =
    1+(x*8)^4*polynomial cs_6_1 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_1,polynomial]
  ring

private theorem rejects_6_1 : rejects 6 1 5 cs_6_1 := by
  unfold rejects
  decide +kernel

private def cs_6_3 : List ℕ := [216, 63700668, 8050936965120, 474796481508016128, 13542508118816952680448, 189721582477358718070554624, 1309151135417766221528621383680, 4381349523676013378544360820310016, 6650006583375516644503120223599067136, 3540012168802238925385747637873733009408]

private theorem identity_6_3 (x : ℕ) : (factors 6 (3*x^4)).prod =
    1+(x*8)^4*polynomial cs_6_3 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_3,polynomial]
  ring

private theorem rejects_6_3 : rejects 6 3 13 cs_6_3 := by
  unfold rejects
  decide +kernel

private def cs_6_9 : List ℕ := [8, 7077852, 2683645655040, 474796481508016128, 40627524356450858041344, 1707494242296228462634991616, 35347080656279687981272777359360, 354889311417757083662093226445111296, 1615951599760250544614258214334573314048, 2580668871056832176606210028009951363858432]

private theorem identity_6_9 (x : ℕ) : (factors 6 (9*x^4)).prod =
    1+(x*24)^4*polynomial cs_6_9 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_9,polynomial]
  ring

private theorem rejects_6_9 : rejects 6 9 5 cs_6_9 := by
  unfold rejects
  decide +kernel

private def cs_6_27 : List ℕ := [24, 63700668, 72458432686080, 38458515002149306368, 9872488418617558504046592, 1244763302633950549260908888064, 77304065395283677615043564084920320, 2328428772211904225906993658706375213056, 31806775338081011469642444432747406540406784, 152385916167034883196420095943959618084476551168]

private theorem identity_6_27 (x : ℕ) : (factors 6 (27*x^4)).prod =
    1+(x*24)^4*polynomial cs_6_27 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_27,polynomial]
  ring

private theorem rejects_6_27 : rejects 6 27 5 cs_6_27 := by
  unfold rejects
  decide +kernel

private def cs_6_2 : List ℕ := [9, 1769463, 149091425280, 5861684956889088, 111460972171332943872, 1040996337324327671169024, 4788847317486113293200261120, 10684589602014359709908515946496, 10811370759945970259823189917958144, 3836826682980969893218985060270604288]

private theorem identity_6_2 (x : ℕ) : (factors 6 (2*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_2 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_2,polynomial]
  ring

private theorem rejects_6_2 : rejects 6 2 5 cs_6_2 := by
  unfold rejects
  decide +kernel

private def cs_6_6 : List ℕ := [27, 15925167, 4025468482560, 474796481508016128, 27085016237633905360896, 758886329909434872282218496, 10473209083342129772228971069440, 70101592378816214056709773124960256, 212800210668016532624099847155170148352, 226560778803343291224687848823918912602112]

private theorem identity_6_6 (x : ℕ) : (factors 6 (6*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_6 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_6,polynomial]
  ring

private theorem rejects_6_6 : rejects 6 6 4 cs_6_6 := by
  unfold rejects
  decide +kernel

private def cs_6_54 : List ℕ := [3, 15925167, 36229216343040, 38458515002149306368, 19744976837235117008093184, 4979053210535802197043635552256, 618432523162269420920348512679362560, 37254860355390467614511898539302003408896, 1017816810818592367028558221847917009293017088, 9752698634690232524570886140413415557406499274752]

private theorem identity_6_54 (x : ℕ) : (factors 6 (54*x^4)).prod =
    1+(x*48)^4*polynomial cs_6_54 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_54,polynomial]
  ring

private theorem rejects_6_54 : rejects 6 54 4 cs_6_54 := by
  unfold rejects
  decide +kernel

private def cs_6_4 : List ℕ := [18, 7077852, 1192731402240, 93786959310225408, 3566751109482654203904, 66623765588756970954817536, 612972456638222501529633423360, 2735254938115676085736580082302976, 5535421829092336773029473237994569728, 3928910523372513170656240701717098790912]

private theorem identity_6_4 (x : ℕ) : (factors 6 (4*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_4 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_4,polynomial]
  ring

private theorem rejects_6_4 : rejects 6 4 4 cs_6_4 := by
  unfold rejects
  decide +kernel

private def cs_6_12 : List ℕ := [54, 63700668, 32203747860480, 7596743704128258048, 866720519604284971548672, 48568725114203831826061983744, 1340570762667792610845308296888320, 17946007648976950798517701919989825536, 108953707862024464703539121743447115956224, 231998237494623530214080357195692966504562688]

private theorem identity_6_12 (x : ℕ) : (factors 6 (12*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_12 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_12,polynomial]
  ring

private theorem rejects_6_12 : rejects 6 12 4 cs_6_12 := by
  unfold rejects
  decide +kernel

private def cs_6_36 : List ℕ := [2, 7077852, 10734582620160, 7596743704128258048, 2600161558812854914646016, 437118526027834486434557853696, 36195410592030400492823324015984640, 1453626619567133014679933855519175868416, 26475751010471944922960006583657649177362432, 169126715133580553526064580395660172581826199552]

private theorem identity_6_36 (x : ℕ) : (factors 6 (36*x^4)).prod =
    1+(x*48)^4*polynomial cs_6_36 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_36,polynomial]
  ring

private theorem rejects_6_36 : rejects 6 36 4 cs_6_36 := by
  unfold rejects
  decide +kernel

private def cs_6_108 : List ℕ := [6, 63700668, 289833730744320, 615336240034388901888, 631839258791523744258981888, 318659405474291340610792675344384, 79159362964770485877804609622958407680, 9537244250979959709315046026061312872677376, 521122207139119291918621809586133508758024749056, 9986763401922798105160587407783337530784255257346048]

private theorem identity_6_108 (x : ℕ) : (factors 6 (108*x^4)).prod =
    1+(x*48)^4*polynomial cs_6_108 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_108,polynomial]
  ring

private theorem rejects_6_108 : rejects 6 108 4 cs_6_108 := by
  unfold rejects
  decide +kernel

private def cs_6_8 : List ℕ := [36, 28311408, 9541851217920, 1500591348963606528, 114136035503444934524928, 4263920997680446141108322304, 78460474449692480195793078190080, 700225264157613077948564501069561856, 2834135976495276427791090297853219700736, 4023204375933453486751990478558309161893888]

private theorem identity_6_8 (x : ℕ) : (factors 6 (8*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_8 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_8,polynomial]
  ring

private theorem rejects_6_8 : rejects 6 8 8 cs_6_8 := by
  unfold rejects
  decide +kernel

private def cs_6_24 : List ℕ := [108, 254802672, 257629982883840, 121547899266052128768, 27735056627337119089557504, 3108398407309045236867966959616, 171593057621477454188199462001704960, 4594177958138099404420531691517395337216, 55784298425356525928212030332644923369586688, 237566195194494494939218285768389597700672192512]

private theorem identity_6_24 (x : ℕ) : (factors 6 (24*x^4)).prod =
    1+(x*16)^4*polynomial cs_6_24 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_24,polynomial]
  ring

private theorem rejects_6_24 : rejects 6 24 5 cs_6_24 := by
  unfold rejects
  decide +kernel

private def cs_6_72 : List ℕ := [4, 28311408, 85876660961280, 121547899266052128768, 83205169882011357268672512, 27975585665781407131811702636544, 4633012555779891263081385474046033920, 372128414609186051758063067012909022314496, 13555584517361635800555523370832716378809565184, 173185756296786486810690130325156016723790028341248]

private theorem identity_6_72 (x : ℕ) : (factors 6 (72*x^4)).prod =
    1+(x*48)^4*polynomial cs_6_72 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_72,polynomial]
  ring

private theorem rejects_6_72 : rejects 6 72 5 cs_6_72 := by
  unfold rejects
  decide +kernel

private def cs_6_216 : List ℕ := [12, 254802672, 2318669845954560, 9845379840550222430208, 20218856281328759816287420416, 20394201950354645799090731222040576, 10132398459490622192358990031738676183040, 2441534528250869685584651782671696095405408256, 266814570055229077462334366508100356484108671516672, 10226445723568945259684441505570137631523077383522353152]

private theorem identity_6_216 (x : ℕ) : (factors 6 (216*x^4)).prod =
    1+(x*48)^4*polynomial cs_6_216 (x^4) := by
  simp only [factors,slopes_6,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_6_216,polynomial]
  ring

private theorem rejects_6_216 : rejects 6 216 5 cs_6_216 := by
  unfold rejects
  decide +kernel

private theorem rank_6 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 6 t, p.Prime) (he : (factors 6 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 6 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 6 1 8 5 cs_6_1 (by decide) (by decide)
      identity_6_1 rejects_6_1 x k hx ht hp he
  · exact use_finite_cell 6 3 8 13 cs_6_3 (by decide) (by decide)
      identity_6_3 rejects_6_3 x k hx ht hp he
  · exact use_finite_cell 6 9 24 5 cs_6_9 (by decide) (by decide)
      identity_6_9 rejects_6_9 x k hx ht hp he
  · exact use_finite_cell 6 27 24 5 cs_6_27 (by decide) (by decide)
      identity_6_27 rejects_6_27 x k hx ht hp he
  · exact use_finite_cell 6 2 16 5 cs_6_2 (by decide) (by decide)
      identity_6_2 rejects_6_2 x k hx ht hp he
  · exact use_finite_cell 6 6 16 4 cs_6_6 (by decide) (by decide)
      identity_6_6 rejects_6_6 x k hx ht hp he
  · exact use_sophie_cell 6 x k hx (by decide) hp
  · exact use_finite_cell 6 54 48 4 cs_6_54 (by decide) (by decide)
      identity_6_54 rejects_6_54 x k hx ht hp he
  · exact use_finite_cell 6 4 16 4 cs_6_4 (by decide) (by decide)
      identity_6_4 rejects_6_4 x k hx ht hp he
  · exact use_finite_cell 6 12 16 4 cs_6_12 (by decide) (by decide)
      identity_6_12 rejects_6_12 x k hx ht hp he
  · exact use_finite_cell 6 36 48 4 cs_6_36 (by decide) (by decide)
      identity_6_36 rejects_6_36 x k hx ht hp he
  · exact use_finite_cell 6 108 48 4 cs_6_108 (by decide) (by decide)
      identity_6_108 rejects_6_108 x k hx ht hp he
  · exact use_finite_cell 6 8 16 8 cs_6_8 (by decide) (by decide)
      identity_6_8 rejects_6_8 x k hx ht hp he
  · exact use_finite_cell 6 24 16 5 cs_6_24 (by decide) (by decide)
      identity_6_24 rejects_6_24 x k hx ht hp he
  · exact use_finite_cell 6 72 48 5 cs_6_72 (by decide) (by decide)
      identity_6_72 rejects_6_72 x k hx ht hp he
  · exact use_finite_cell 6 216 48 5 cs_6_216 (by decide) (by decide)
      identity_6_216 rejects_6_216 x k hx ht hp he

private theorem slopes_7 : slopes 7 = [768, 1536, 2304, 4608, 9216, 18432, 36864, 73728, 147456, 294912, 589824] := by decide +kernel

private def cs_7_1 : List ℕ := [18, 7077879, 1192763169792, 93799385781239808, 3568823440183482384384, 66783352787308609957527552, 618793470983470357612798672896, 2835261669790943646758459330789376, 6312838748178463671796903699544014848, 6380642773797352932423172155230014930944, 2263052461462567586297994644189048903565312]

private theorem identity_7_1 (x : ℕ) : (factors 7 (1*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_1 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_1,polynomial]
  ring

private theorem rejects_7_1 : rejects 7 1 5 cs_7_1 := by
  unfold rejects
  decide +kernel

private def cs_7_3 : List ℕ := [54, 63700911, 32204605584384, 7597750248280424448, 867224095964586219405312, 48685064181947976659037585408, 1353301321040849672099190697623552, 18602151815498381266382251669309095936, 124255605080396700451978455518124844253184, 376770575149959893306655892594177151657312256, 400892954390709460209930857234157446119884324864]

private theorem identity_7_3 (x : ℕ) : (factors 7 (3*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_3 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_3,polynomial]
  ring

private theorem rejects_7_3 : rejects 7 3 5 cs_7_3 := by
  unfold rejects
  decide +kernel

private def cs_7_9 : List ℕ := [2, 7077879, 10734868528128, 7597750248280424448, 2601672287893758658215936, 438165577637531789931338268672, 36539135668102941146678148835835904, 1506774297055368882576962385214036770816, 30194112034536398209830764690904337153523712, 274665749284320762220552145701155143558180634624, 876752891252481589479118784771102334664187018477568]

private theorem identity_7_9 (x : ℕ) : (factors 7 (9*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_9 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_9,polynomial]
  ring

private theorem rejects_7_9 : rejects 7 9 5 cs_7_9 := by
  unfold rejects
  decide +kernel

private def cs_7_27 : List ℕ := [6, 63700911, 289841450259456, 615417770110714380288, 632206365958183353946472448, 319422706097760674859945597861888, 79911089706141132287785111503973122048, 9885946162980275238587450209389295253323776, 594310707175779925964098941411070068192807223296, 16218737829489856688361383651507510071967008293912576, 155314144426703356131457455365846465278756737762245738496]

private theorem identity_7_27 (x : ℕ) : (factors 7 (27*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_27 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_27,polynomial]
  ring

private theorem rejects_7_27 : rejects 7 27 8 cs_7_27 := by
  unfold rejects
  decide +kernel

private def cs_7_2 : List ℕ := [36, 28311516, 9542105358336, 1500790172499836928, 114202350085871436300288, 4274134578387751037281763328, 79205564285884205774438230130688, 725826987466481573570165588682080256, 3232173439067373399960014694166535602176, 6533778200368489402801328286955535289286656, 4634731441075338416738293031299172154501758976]

private theorem identity_7_2 (x : ℕ) : (factors 7 (2*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_2 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_2,polynomial]
  ring

private theorem rejects_7_2 : rejects 7 2 13 cs_7_2 := by
  unfold rejects
  decide +kernel

private def cs_7_6 : List ℕ := [108, 254803644, 257636844675072, 121564003972486791168, 27751171070866759020969984, 3115844107644670506178405466112, 173222569093228758028696409295814656, 4762150864767585604193856427343128559616, 63618869801163110631412969225279920257630208, 385813068953558930746015634016437403297087750144, 821028770592172974509938395615554449653523097321472]

private theorem identity_7_6 (x : ℕ) : (factors 7 (6*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_6 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_6,polynomial]
  ring

private theorem rejects_7_6 : rejects 7 6 5 cs_7_6 := by
  unfold rejects
  decide +kernel

private def cs_7_18 : List ℕ := [4, 28311516, 85878948225024, 121564003972486791168, 83253513212600277062909952, 28042596968802034555605649195008, 4677009365517176466774803050986995712, 385734220046174433939702370614793413328896, 15459385361682635883433351521743020622604140544, 281257727267144460513845397197982867003576969854976, 1795589921285082295253235271211217581392255013842059264]

private theorem identity_7_18 (x : ℕ) : (factors 7 (18*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_18 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_18,polynomial]
  ring

private theorem rejects_7_18 : rejects 7 18 5 cs_7_18 := by
  unfold rejects
  decide +kernel

private def cs_7_54 : List ℕ := [12, 254803644, 2318731602075648, 9846684321771430084608, 20230603710661867326287118336, 20443053190256683191036518263160832, 10228619482386064932836494272508559622144, 2530802217722950461078387253603659584850886656, 304287082073999322093618658002467874914717298327552, 16607987537397613248882056859143690313694216492966477824, 318083367785888473357224868589253560890893798937079272439808]

private theorem identity_7_54 (x : ℕ) : (factors 7 (54*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_54 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_54,polynomial]
  ring

private theorem rejects_7_54 : rejects 7 54 5 cs_7_54 := by
  unfold rejects
  decide +kernel

private def cs_7_4 : List ℕ := [72, 113246064, 76336842866688, 24012642759997390848, 3654475202747885961609216, 273544613016816066386032852992, 10138312228593178339128093456728064, 185811708791419282833962390702612545536, 1654872800802495180779527523413266228314112, 6690588877177333148468560165842468136229535744, 9491929991322293077480024128100704572419602382848]

private theorem identity_7_4 (x : ℕ) : (factors 7 (4*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_4 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_4,polynomial]
  ring

private theorem rejects_7_4 : rejects 7 4 5 cs_7_4 := by
  unfold rejects
  decide +kernel

private def cs_7_12 : List ℕ := [216, 1019214576, 2061094757400576, 1945024063559788658688, 888037474267736288671039488, 199414022889258912395417949831168, 22172488843933281027673140389864275968, 1219110621380501914673627245399840911261696, 32572861338195512643283440243343319171906666496, 395072582608444345083920009232831900976217856147456, 1681466922172770251796353834220655512890415303314374656]

private theorem identity_7_12 (x : ℕ) : (factors 7 (12*x^4)).prod =
    1+(x*16)^4*polynomial cs_7_12 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_12,polynomial]
  ring

private theorem rejects_7_12 : rejects 7 12 13 cs_7_12 := by
  unfold rejects
  decide +kernel

private def cs_7_36 : List ℕ := [8, 113246064, 687031585800192, 1945024063559788658688, 2664112422803208866013118464, 1794726206003330211558761548480512, 598657198786198587747174790526335451136, 98747960331820655088563806877387113812197376, 7915205305181509572317875979132426558773319958528, 288007912721555927566177686730734455811662817131495424, 3677368158791848540678625835440573606691338268348537372672]

private theorem identity_7_36 (x : ℕ) : (factors 7 (36*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_36 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_36,polynomial]
  ring

private theorem rejects_7_36 : rejects 7 36 5 cs_7_36 := by
  unfold rejects
  decide +kernel

private def cs_7_108 : List ℕ := [24, 1019214576, 18549852816605184, 157546949148342881353728, 647379318741179754441187786752, 1308355404176427724226337168842293248, 1309263293745416311403071266881095631634432, 647885367737075318036067136922536853721826983936, 155794986021887652911932752897263551956335256743706624, 17006579238295155966855226223763138881222877688797673291776, 651434737225499593435596530870791292704550500223138349956726784]

private theorem identity_7_108 (x : ℕ) : (factors 7 (108*x^4)).prod =
    1+(x*48)^4*polynomial cs_7_108 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_108,polynomial]
  ring

private theorem rejects_7_108 : rejects 7 108 5 cs_7_108 := by
  unfold rejects
  decide +kernel

private def cs_7_8 : List ℕ := [9, 28311516, 38168421433344, 24012642759997390848, 7308950405495771923218432, 1094178452067264265544131411968, 81106497828745426713024747653824512, 2972987340662708525343398251241800728576, 52955929625679845784944880749224519306051584, 428197688139349321501987850613917960718690287616, 1214967038889253513917443088396890185269709105004544]

private theorem identity_7_8 (x : ℕ) : (factors 7 (8*x^4)).prod =
    1+(x*32)^4*polynomial cs_7_8 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_8,polynomial]
  ring

private theorem rejects_7_8 : rejects 7 8 5 cs_7_8 := by
  unfold rejects
  decide +kernel

private def cs_7_24 : List ℕ := [27, 254803644, 1030547378700288, 1945024063559788658688, 1776074948535472577342078976, 797656091557035649581671799324672, 177379910751466248221385123118914207744, 19505769942088030634778035926397454580187136, 1042331562822256404585070087786986213501013327872, 25284645286940438085370880590901241662477942793437184, 215227766038114592229933290780243905649973158824239955968]

private theorem identity_7_24 (x : ℕ) : (factors 7 (24*x^4)).prod =
    1+(x*32)^4*polynomial cs_7_24 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_24,polynomial]
  ring

private theorem rejects_7_24 : rejects 7 24 4 cs_7_24 := by
  unfold rejects
  decide +kernel

private def cs_7_216 : List ℕ := [3, 254803644, 9274926408302592, 157546949148342881353728, 1294758637482359508882375573504, 5233421616705710896905348675369172992, 10474106349963330491224570135048765053075456, 10366165883793205088577074190760589659549231742976, 4985439552700404893181848092712433662602728215798611968, 1088421071250889981878734478320840888398264172083051090673664, 83383646364863947959756355951461285466182464028561708794461028352]

private theorem identity_7_216 (x : ℕ) : (factors 7 (216*x^4)).prod =
    1+(x*96)^4*polynomial cs_7_216 (x^4) := by
  simp only [factors,slopes_7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_7_216,polynomial]
  ring

private theorem rejects_7_216 : rejects 7 216 4 cs_7_216 := by
  unfold rejects
  decide +kernel

private theorem rank_7 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 7 t, p.Prime) (he : (factors 7 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 7 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 7 1 16 5 cs_7_1 (by decide) (by decide)
      identity_7_1 rejects_7_1 x k hx ht hp he
  · exact use_finite_cell 7 3 16 5 cs_7_3 (by decide) (by decide)
      identity_7_3 rejects_7_3 x k hx ht hp he
  · exact use_finite_cell 7 9 48 5 cs_7_9 (by decide) (by decide)
      identity_7_9 rejects_7_9 x k hx ht hp he
  · exact use_finite_cell 7 27 48 8 cs_7_27 (by decide) (by decide)
      identity_7_27 rejects_7_27 x k hx ht hp he
  · exact use_finite_cell 7 2 16 13 cs_7_2 (by decide) (by decide)
      identity_7_2 rejects_7_2 x k hx ht hp he
  · exact use_finite_cell 7 6 16 5 cs_7_6 (by decide) (by decide)
      identity_7_6 rejects_7_6 x k hx ht hp he
  · exact use_finite_cell 7 18 48 5 cs_7_18 (by decide) (by decide)
      identity_7_18 rejects_7_18 x k hx ht hp he
  · exact use_finite_cell 7 54 48 5 cs_7_54 (by decide) (by decide)
      identity_7_54 rejects_7_54 x k hx ht hp he
  · exact use_finite_cell 7 4 16 5 cs_7_4 (by decide) (by decide)
      identity_7_4 rejects_7_4 x k hx ht hp he
  · exact use_finite_cell 7 12 16 13 cs_7_12 (by decide) (by decide)
      identity_7_12 rejects_7_12 x k hx ht hp he
  · exact use_finite_cell 7 36 48 5 cs_7_36 (by decide) (by decide)
      identity_7_36 rejects_7_36 x k hx ht hp he
  · exact use_finite_cell 7 108 48 5 cs_7_108 (by decide) (by decide)
      identity_7_108 rejects_7_108 x k hx ht hp he
  · exact use_finite_cell 7 8 32 5 cs_7_8 (by decide) (by decide)
      identity_7_8 rejects_7_8 x k hx ht hp he
  · exact use_finite_cell 7 24 32 4 cs_7_24 (by decide) (by decide)
      identity_7_24 rejects_7_24 x k hx ht hp he
  · exact use_sophie_cell 7 x k hx (by decide) hp
  · exact use_finite_cell 7 216 96 4 cs_7_216 (by decide) (by decide)
      identity_7_216 rejects_7_216 x k hx ht hp he

private theorem slopes_8 : slopes 8 = [1536, 3072, 4608, 9216, 18432, 36864, 73728, 147456, 294912, 589824, 1179648, 2359296] := by decide +kernel

private def cs_8_1 : List ℕ := [72, 113246172, 76337351811072, 24013441176000528384, 3655010600904046701182976, 273711282326583887214806040576, 10163154178537791677029153322827776, 187595197984895944720379184183093755904, 1715672881660787483997757407409443755261952, 7632187644298266282434864156175286315360714752, 15419751504457650912488300915132345758027352113152, 10934703350003281625256987795572011667427381945040896]

private theorem identity_8_1 (x : ℕ) : (factors 8 (1*x^4)).prod =
    1+(x*16)^4*polynomial cs_8_1 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_1,polynomial]
  ring

private theorem rejects_8_1 : rejects 8 1 5 cs_8_1 := by
  unfold rejects
  decide +kernel

private def cs_8_3 : List ℕ := [216, 1019215548, 2061108498898944, 1945088735256042799104, 888167576019683348387463168, 199535524816079653779593603579904, 22226818188462150397662758317024346112, 1230812093978902293310407827425278132486144, 33769589329729280047527859050040081434821001216, 450673048208168325711496293557994481635734845390848, 2731562719760159486194565042212949653997271344788537344, 5811149683029093990208198851066585452549275288254478811136]

private theorem identity_8_3 (x : ℕ) : (factors 8 (3*x^4)).prod =
    1+(x*16)^4*polynomial cs_8_3 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_3,polynomial]
  ring

private theorem rejects_8_3 : rejects 8 3 13 cs_8_3 := by
  unfold rejects
  decide +kernel

private def cs_8_9 : List ℕ := [8, 113246172, 687036166299648, 1945088735256042799104, 2664502728059050045162389504, 1795819723344716884016342432219136, 600124091088478060736894474559657345024, 99695779612291085758143034021447528731377664, 8206010207124215051549269749159739788661503295488, 328540652143754709443680798003777977112450702289928192, 5973927668115468796307513747319720893292032431052531171328, 38126953070353885669755992661847867154175795166237635479863296]

private theorem identity_8_9 (x : ℕ) : (factors 8 (9*x^4)).prod =
    1+(x*48)^4*polynomial cs_8_9 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_9,polynomial]
  ring

private theorem rejects_8_9 : rejects 8 9 5 cs_8_9 := by
  unfold rejects
  decide +kernel

private def cs_8_27 : List ℕ := [24, 1019215548, 18549976490090496, 157552187555739466727424, 647474162918349160974460649472, 1309152578318298608447913633087750144, 1312471387210501518831588215861970613567488, 654104010036241813659176446214717236006568853504, 161518898906825924859644276472711158260224369365090304, 19399996968436571837939907441325085770513101519517969809408, 1058263364623650950859487137796446597084003669063662739407241216, 20262226066661939354220794496205092368282338758940495237054029889536]

private theorem identity_8_27 (x : ℕ) : (factors 8 (27*x^4)).prod =
    1+(x*48)^4*polynomial cs_8_27 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_27,polynomial]
  ring

private theorem rejects_8_27 : rejects 8 27 5 cs_8_27 := by
  unfold rejects
  decide +kernel

private def cs_8_2 : List ℕ := [9, 28311543, 38168675905536, 24013441176000528384, 7310021201808093402365952, 1094845129306335548859224162304, 81305233428302333416233226582622208, 3001523167758335115526066946929500094464, 54901532213145199487928237037102200168382464, 488460009235089042075831305995218324183085744128, 1973728192570579316798502517136940257027501070483456, 2799284057600840096065788875666434986861409777930469376]

private theorem identity_8_2 (x : ℕ) : (factors 8 (2*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_2 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_2,polynomial]
  ring

private theorem rejects_8_2 : rejects 8 2 5 cs_8_2 := by
  unfold rejects
  decide +kernel

private def cs_8_6 : List ℕ := [27, 254803887, 1030554249449472, 1945088735256042799104, 1776335152039366696774926336, 798142099264318615118374414319616, 177814545507697203181302066536194768896, 19692993503662436692966525238804450119778304, 1080626858551336961520891489601282605914272038912, 28843075085322772845535762787711646824687030105014272, 349640028129300414232904325403257555711650732132932780032, 1487654318855448061493298905873045875852614473793146575650816]

private theorem identity_8_6 (x : ℕ) : (factors 8 (6*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_6 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_6,polynomial]
  ring

private theorem rejects_8_6 : rejects 8 6 4 cs_8_6 := by
  unfold rejects
  decide +kernel

private def cs_8_54 : List ℕ := [3, 254803887, 9274988245045248, 157552187555739466727424, 1294948325836698321948921298944, 5236610313273194433791654532351000576, 10499771097684012150652705726895764908539904, 10465664160579869018546823139435475776105101656064, 5168604765018429595508616847126757064327179819682889728, 1241599805979940597628154076244805489312838497249150067802112, 135457710671827321710014353637945164426752469640148830644126875648, 5187129873065456474680523391028503646280278722288766780685831651721216]

private theorem identity_8_54 (x : ℕ) : (factors 8 (54*x^4)).prod =
    1+(x*96)^4*polynomial cs_8_54 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_54,polynomial]
  ring

private theorem rejects_8_54 : rejects 8 54 4 cs_8_54 := by
  unfold rejects
  decide +kernel

private def cs_8_4 : List ℕ := [18, 113246172, 305349407244288, 384215058816008454144, 233920678457858988875710464, 70070088275605475126990346387456, 10407069878822698677277853002575642624, 768389930946133789574673138413952024182784, 28109584493130342137819257362996326486211821568, 500183049456731179085651257339103563963479801987072, 4042195338384546440803333155096453646392322192350117888, 11465867499933041033485471234729717706184334450403202564096]

private theorem identity_8_4 (x : ℕ) : (factors 8 (4*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_4 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_4,polynomial]
  ring

private theorem rejects_8_4 : rejects 8 4 4 cs_8_4 := by
  unfold rejects
  decide +kernel

private def cs_8_12 : List ℕ := [54, 1019215548, 8244433995595776, 31121419764096684785664, 56842724865259734296797642752, 51081094352916391367575962516455424, 22760261824985242007206664516632930418688, 5041406336937583793399430461133939230663245824, 553280951578284524298696442675856694228107283922944, 29535308887370519393828621094616726348479518827534614528, 716062777608807248348988058425871474097460699408246333505536, 6093432090031915259876552318455995907492308884656728373865742336]

private theorem identity_8_12 (x : ℕ) : (factors 8 (12*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_12 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_12,polynomial]
  ring

private theorem rejects_8_12 : rejects 8 12 4 cs_8_12 := by
  unfold rejects
  decide +kernel

private def cs_8_36 : List ℕ := [2, 113246172, 2748144665198592, 31121419764096684785664, 170528174595779202890392928256, 459729849176247522308183662648098816, 614527069274601534194579941949089121304576, 408353913291944287265353867351849077683722911744, 134447271233523139404583235570233176697430069993275392, 21531240178893108638101064777975593508041569225272733990912, 1566029294630461452139236883777380913851146549605834731376607232, 39979007942699396020050059761389789149057038592232794860933135466496]

private theorem identity_8_36 (x : ℕ) : (factors 8 (36*x^4)).prod =
    1+(x*96)^4*polynomial cs_8_36 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_36,polynomial]
  ring

private theorem rejects_8_36 : rejects 8 36 4 cs_8_36 := by
  unfold rejects
  decide +kernel

private def cs_8_108 : List ℕ := [6, 1019215548, 74199905960361984, 2520835000891831467638784, 41438346426774346302365481566208, 335143060049484443762665890070464036864, 1343970700503553555283546333042657908293107712, 2679210025108446468747986723695481798682906023952384, 2646325639689435952900411825728899616935516067677639540736, 1271398201323459171971229774074680821056346621183129669429362688, 277417391455902354862109396250511696745989057823024805159171841327104, 21246483960076109720291423809652750935164021646494788733689166445450100736]

private theorem identity_8_108 (x : ℕ) : (factors 8 (108*x^4)).prod =
    1+(x*96)^4*polynomial cs_8_108 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_108,polynomial]
  ring

private theorem rejects_8_108 : rejects 8 108 4 cs_8_108 := by
  unfold rejects
  decide +kernel

private def cs_8_8 : List ℕ := [36, 452984688, 2442795257954304, 6147440941056135266304, 7485461710651487644022734848, 4484485649638750408127382168797184, 1332104944489305430691565184329682255872, 196707822322210250131116323433971718190792704, 14392107260482735174563459769854119160940452642816, 512187442643692727383706887515242049498603317234761728, 8278416053011551110765226301637537067811475849933041434624, 46964193279725736073156490177452923724531033908851517702537216]

private theorem identity_8_8 (x : ℕ) : (factors 8 (8*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_8 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_8,polynomial]
  ring

private theorem rejects_8_8 : rejects 8 8 8 cs_8_8 := by
  unfold rejects
  decide +kernel

private def cs_8_24 : List ℕ := [108, 4076862192, 65955471964766208, 497942716225546956570624, 1818967195688311497497524568064, 3269190038586649047524861601053147136, 2913313513598110976922453058129015093592064, 1290600022256021451110254198050288443049790930944, 283279847208081676440932578650038627444790929368547328, 30244156300667411859280508000887527780843027279395445276672, 1466496568542837244618727543656184778951599512388088491019337728, 24958697840770724904454358296395759237088497191553959419354080608256]

private theorem identity_8_24 (x : ℕ) : (factors 8 (24*x^4)).prod =
    1+(x*32)^4*polynomial cs_8_24 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_24,polynomial]
  ring

private theorem rejects_8_24 : rejects 8 24 5 cs_8_24 := by
  unfold rejects
  decide +kernel

private def cs_8_72 : List ℕ := [4, 452984688, 21985157321588736, 497942716225546956570624, 5456901587064934492492573704192, 29422710347279841427723754409478324224, 78659464867148996376906232569483407526985728, 104538601802737737539930590042073363887033065406464, 68837002871563847375146616611959386469084195836557000704, 22047989943186543245415490332647007752234566886679279606693888, 3207227995403185053981157137976076111567148133592749529859291611136, 163754016533296726098125044782652576354537630073785527750382122870767616]

private theorem identity_8_72 (x : ℕ) : (factors 8 (72*x^4)).prod =
    1+(x*96)^4*polynomial cs_8_72 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_72,polynomial]
  ring

private theorem rejects_8_72 : rejects 8 72 5 cs_8_72 := by
  unfold rejects
  decide +kernel

private def cs_8_216 : List ℕ := [12, 4076862192, 593599247682895872, 40333360014269303482220544, 1326027085656779081675695410118656, 21449155843167004400810616964509698359296, 172028249664454855076293930629460212261517787136, 685877766427762295999484601266043340462823942131810304, 1354918727520991207885010854773196603870984226650951444856832, 1301911758155222192098539288652473160761698940091524781495667392512, 568150817701688022757600043521047954935785590421554800965983931037908992, 87025598300471745414313671924337667830431832664042654653190825760563612614656]

private theorem identity_8_216 (x : ℕ) : (factors 8 (216*x^4)).prod =
    1+(x*96)^4*polynomial cs_8_216 (x^4) := by
  simp only [factors,slopes_8,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_8_216,polynomial]
  ring

private theorem rejects_8_216 : rejects 8 216 5 cs_8_216 := by
  unfold rejects
  decide +kernel

private theorem rank_8 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 8 t, p.Prime) (he : (factors 8 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 8 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 8 1 16 5 cs_8_1 (by decide) (by decide)
      identity_8_1 rejects_8_1 x k hx ht hp he
  · exact use_finite_cell 8 3 16 13 cs_8_3 (by decide) (by decide)
      identity_8_3 rejects_8_3 x k hx ht hp he
  · exact use_finite_cell 8 9 48 5 cs_8_9 (by decide) (by decide)
      identity_8_9 rejects_8_9 x k hx ht hp he
  · exact use_finite_cell 8 27 48 5 cs_8_27 (by decide) (by decide)
      identity_8_27 rejects_8_27 x k hx ht hp he
  · exact use_finite_cell 8 2 32 5 cs_8_2 (by decide) (by decide)
      identity_8_2 rejects_8_2 x k hx ht hp he
  · exact use_finite_cell 8 6 32 4 cs_8_6 (by decide) (by decide)
      identity_8_6 rejects_8_6 x k hx ht hp he
  · exact use_sophie_cell 8 x k hx (by decide) hp
  · exact use_finite_cell 8 54 96 4 cs_8_54 (by decide) (by decide)
      identity_8_54 rejects_8_54 x k hx ht hp he
  · exact use_finite_cell 8 4 32 4 cs_8_4 (by decide) (by decide)
      identity_8_4 rejects_8_4 x k hx ht hp he
  · exact use_finite_cell 8 12 32 4 cs_8_12 (by decide) (by decide)
      identity_8_12 rejects_8_12 x k hx ht hp he
  · exact use_finite_cell 8 36 96 4 cs_8_36 (by decide) (by decide)
      identity_8_36 rejects_8_36 x k hx ht hp he
  · exact use_finite_cell 8 108 96 4 cs_8_108 (by decide) (by decide)
      identity_8_108 rejects_8_108 x k hx ht hp he
  · exact use_finite_cell 8 8 32 8 cs_8_8 (by decide) (by decide)
      identity_8_8 rejects_8_8 x k hx ht hp he
  · exact use_finite_cell 8 24 32 5 cs_8_24 (by decide) (by decide)
      identity_8_24 rejects_8_24 x k hx ht hp he
  · exact use_finite_cell 8 72 96 5 cs_8_72 (by decide) (by decide)
      identity_8_72 rejects_8_72 x k hx ht hp he
  · exact use_finite_cell 8 216 96 5 cs_8_216 (by decide) (by decide)
      identity_8_216 rejects_8_216 x k hx ht hp he

private theorem slopes_9 : slopes 9 = [3072, 6144, 9216, 18432, 36864, 73728, 147456, 294912, 589824, 1179648, 2359296, 4718592, 9437184] := by decide +kernel

private def cs_9_1 : List ℕ := [18, 113246199, 305349916520448, 384218258732910379008, 233929284052901463859396608, 70080860254670445676172748521472, 10413560170195983273741721743491334144, 770293971193598263193867613120826479476736, 28380827946611421218368678811529029619642531840, 518604321386613555326360383020743508118039380885504, 4611660711985805125770160490154315385744457356183339008, 18629235403333590839317824967560124837562682072127273697280, 26417358719845726541150525724817269595048706573728978707677184]

private theorem identity_9_1 (x : ℕ) : (factors 9 (1*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_1 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_1,polynomial]
  ring

private theorem rejects_9_1 : rejects 9 1 5 cs_9_1 := by
  unfold rejects
  decide +kernel

private def cs_9_3 : List ℕ := [54, 1019215791, 8244447746052096, 31121678957365740699648, 56844816024855055717833375744, 51088947125654754897929933672153088, 22774456092218615419673145453015547772928, 5053898745001198204814965409685742531846864896, 558619836473152603841150705047325890003423954206720, 30623066573558143828466254256991883410862107401908125696, 816941860146149420614806620349366507638473387275809955250176, 9900339491983006849237904218585120303799149323093390460956180480, 42117802606300598276266729625167843712586839010747306520160011026432]

private theorem identity_9_3 (x : ℕ) : (factors 9 (3*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_3 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_3,polynomial]
  ring

private theorem rejects_9_3 : rejects 9 3 5 cs_9_3 := by
  unfold rejects
  decide +kernel

private def cs_9_9 : List ℕ := [2, 113246199, 2748149248684032, 31121678957365740699648, 170534448074565167153500127232, 459800524130892794081369403049377792, 614910314489902616331174927231419789869056, 409365798345097054590012198184545145079596056576, 135744620262976082733399621326500191270832020872232960, 22324215532123886850951899353347083006518476295991023632384, 1786651848139628782884582078704064552205341297972196372132134912, 64956127406900507937849889578136974313226218708815734814333500129280, 829004708699814675871758039212178667794846752248539234236309497033261056]

private theorem identity_9_9 (x : ℕ) : (factors 9 (9*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_9 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_9,polynomial]
  ring

private theorem rejects_9_9 : rejects 9 9 5 cs_9_9 := by
  unfold rejects
  decide +kernel

private def cs_9_27 : List ℕ := [6, 1019215791, 74200029714468864, 2520855995546624996671488, 41439870882119335618300530917376, 335194582091420846885318294822996410368, 1344808857789417021916279565855115080443625472, 2685849002942181775165070032288800696867229727195136, 2671861360636158236441504746569503264783786666828161351680, 1318222602956383394661858704915791904451909506801973954468642816, 316500014942390820001655061496188923229519594911880670734091303256064, 34520349305250612838998883167294691765995254896831742925464209642204692480, 1321701274188414633479888892350878330174683458585147817545335666238559866585088]

private theorem identity_9_27 (x : ℕ) : (factors 9 (27*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_27 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_27,polynomial]
  ring

private theorem rejects_9_27 : rejects 9 27 8 cs_9_27 := by
  unfold rejects
  decide +kernel

private def cs_9_2 : List ℕ := [36, 452984796, 2442799332163584, 6147492139726566064128, 7485737089692846843500691456, 4485175056298908523275055905374208, 1332935701785085859038940383166890770432, 197195256625561155377630108958931578746044416, 14530983908665047663804763551502863165256976302080, 531050825099892280654193032213241352312872326026756096, 9444681138146928897577288683836037910004648665463478288384, 76305348212054388077845811067126271334656745767433313064058880, 216411002632976191825105106737703072522639004251987793573291491328]

private theorem identity_9_2 (x : ℕ) : (factors 9 (2*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_2 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_2,polynomial]
  ring

private theorem rejects_9_2 : rejects 9 2 13 cs_9_2 := by
  unfold rejects
  decide +kernel

private def cs_9_6 : List ℕ := [108, 4076863164, 65955581968416768, 497946863317851851194368, 1819034112795361782970668023808, 3269692616041904313467515755017797632, 2915130379803982773718162617985990114934784, 1293798078720306740432631144879550088152797413376, 286013356274254133166669160984230855681753064553840640, 31358020171323539280349444359159688612722797979553920712704, 1673096929579314013419123958475502607643593497140858788352360448, 40551790559162396054478455679324652764361315627390527328076515246080, 345029038950814501079177049089374975693511385176041935013150810328530944]

private theorem identity_9_6 (x : ℕ) : (factors 9 (6*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_6 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_6,polynomial]
  ring

private theorem rejects_9_6 : rejects 9 6 5 cs_9_6 := by
  unfold rejects
  decide +kernel

private def cs_9_18 : List ℕ := [4, 452984796, 21985193989472256, 497946863317851851194368, 5457102338386085348912004071424, 29427233544377138821207641795160178688, 78708520254707534890390390685621733103239168, 104797644376344845975043122735243557140376590483456, 69501245574643754359500606119168097930665994686583275520, 22859996704894860135374744937827412998674919727094808199561216, 3659062984989959747347624097185924202916538978247058170126612299776, 266060297858664480513433147712049046786974591831309249799510016529530880, 6791206573668881824741441857226167646575384594420033406863847399696474570752]

private theorem identity_9_18 (x : ℕ) : (factors 9 (18*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_18 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_18,polynomial]
  ring

private theorem rejects_9_18 : rejects 9 18 5 cs_9_18 := by
  unfold rejects
  decide +kernel

private def cs_9_54 : List ℕ := [12, 4076863164, 593600237715750912, 40333695928745999946743808, 1326075868227818739785616989356032, 21452453253850934200660370868671770263552, 172135533797045378805283784429454730296784060416, 687577344753198534442257928265932978398010810161954816, 1367993016645713017058050430243585671569298773416018612060160, 1349859945427336596133743313833770910158755334965221329375890243584, 648192030602016399363389565944194914774056130379531613663418989068419072, 141395350754306510188539425453239057473516564057422819022701402694470420398080, 10827376838151492677467249806138395280791006892729530921331389777826282427065040896]

private theorem identity_9_54 (x : ℕ) : (factors 9 (54*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_54 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_54,polynomial]
  ring

private theorem rejects_9_54 : rejects 9 54 5 cs_9_54 := by
  unfold rejects
  decide +kernel

private def cs_9_4 : List ℕ := [72, 1811939184, 19542394657308672, 98359874235625057026048, 239543586870171098992022126592, 287051203603130145489603577943949312, 170615769828490989956984369045362018615296, 50481985696143655776673307893486484158987370496, 7439863761236504403868038938369465940611571866664960, 543796044902289695389893664986359144768381261851398242304, 19342706970924910382238287224496205639689520466869203534610432, 312546706276574773566856442130949207386754030663406850310385172480, 1772838933569340963431261034395263570105458722832284004952403896958976]

private theorem identity_9_4 (x : ℕ) : (factors 9 (4*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_4 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_4,polynomial]
  ring

private theorem rejects_9_4 : rejects 9 4 5 cs_9_4 := by
  unfold rejects
  decide +kernel

private def cs_9_12 : List ℕ := [216, 16307452656, 527644655747334144, 7967149813085629619109888, 58209091609451577055061376761856, 209260327426681876061921008321139048448, 373136688614909795035924815102206734711652352, 331212308152398525550753573089164822567116137824256, 146438838412418116181334610423926198109057569051566407680, 32110612655435304223077831023779521139428145131063214809808896, 3426502511778435099482365866957829340454079482144478798545634197504, 166100134130329174239143754462513777722823948809791599935801406447943680, 2826477887085072392840618386140159800881245267362135531627731438211325493248]

private theorem identity_9_12 (x : ℕ) : (factors 9 (12*x^4)).prod =
    1+(x*32)^4*polynomial cs_9_12 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_12,polynomial]
  ring

private theorem rejects_9_12 : rejects 9 12 13 cs_9_12 := by
  unfold rejects
  decide +kernel

private def cs_9_36 : List ℕ := [8, 1811939184, 175881551915778048, 7967149813085629619109888, 174627274828354731165184130285568, 1883342946840136884557289074890251436032, 10074690592602564465969970007759581837214613504, 26828196960344280569611039420222350627936407163764736, 35584637734217602232064310333014066140500989279530637066240, 23408636625812336778623738816335270910643117800545083596350685184, 7493760993259437562567934151036772767573071827449975132419301989941248, 1089782980029089712183022173028552895639447928141042687178793027704958484480, 55633564251495479908281891694396765360745550597488913669028637898313519683600384]

private theorem identity_9_36 (x : ℕ) : (factors 9 (36*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_36 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_36,polynomial]
  ring

private theorem rejects_9_36 : rejects 9 36 5 cs_9_36 := by
  unfold rejects
  decide +kernel

private def cs_9_108 : List ℕ := [24, 16307452656, 4748801901726007296, 645339134859935999147900928, 42434427783290199673139743659393024, 1372957008246459788842263735594993296867328, 22033348326021808487076324406970205477988359733248, 176019800256818824817218029636078842469890767401460432896, 700412424522605064733721820284715863843480971989001529374801920, 1382256584117592674440953153365781412002565463004386641280911609430016, 1327497278672929585896221831053711185457266955017280744782682089612122259456, 579155356689639465732257486656467179411523846379203866716984945436550841950535680, 88697871058137028013811710411885734140239928465240317307546745059952905642516815020032]

private theorem identity_9_108 (x : ℕ) : (factors 9 (108*x^4)).prod =
    1+(x*96)^4*polynomial cs_9_108 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_108,polynomial]
  ring

private theorem rejects_9_108 : rejects 9 108 5 cs_9_108 := by
  unfold rejects
  decide +kernel

private def cs_9_8 : List ℕ := [9, 452984796, 9771197328654336, 98359874235625057026048, 479087173740342197984044253184, 1148204814412520581958414311775797248, 1364926158627927919655874952362896148922368, 807711771138298492426772926295783746543797927936, 238075640359568140923777246027822910099570299733278720, 34802946873746540504953194559126985265176400758489487507456, 2475866492278388528926500764735514321880258619759258052430135296, 80011956806803142033115249185522997091009031849832153679458604154880, 907693533987502573276805649610374947893994866090129410535630795242995712]

private theorem identity_9_8 (x : ℕ) : (factors 9 (8*x^4)).prod =
    1+(x*64)^4*polynomial cs_9_8 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_8,polynomial]
  ring

private theorem rejects_9_8 : rejects 9 8 5 cs_9_8 := by
  unfold rejects
  decide +kernel

private def cs_9_24 : List ℕ := [27, 4076863164, 263822327873667072, 7967149813085629619109888, 116418183218903154110122753523712, 837041309706727504247684033284556193792, 2985093508919278360287398520817653877693218816, 5299396930438376408812057169426637161073858205188096, 4686042829197379717802707533565638339489842209650125045760, 2055079209947859470276981185521889352923401288388045747827769344, 438592321507639692733742830970602155578122173714493286213841177280512, 42521634337364268605220801142403527097042930895306649583565160050673582080, 1447156678187557065134396613703761818051197576889413392193398496364198652542976]

private theorem identity_9_24 (x : ℕ) : (factors 9 (24*x^4)).prod =
    1+(x*64)^4*polynomial cs_9_24 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_24,polynomial]
  ring

private theorem rejects_9_24 : rejects 9 24 4 cs_9_24 := by
  unfold rejects
  decide +kernel

private def cs_9_216 : List ℕ := [3, 4076863164, 2374400950863003648, 645339134859935999147900928, 84868855566580399346279487318786048, 5491828032985839155369054942379973187469312, 176266786608174467896610595255761643823906877865984, 2816316804109101197075488474177261479518252278423366926336, 22413197584723362071479098249110907642991391103648048939993661440, 88464421383525931164221001815410010368164189632280745041978343003521024, 169919651670134986994716394374875031738530170242211935332183307470351649210368, 148263771312547703227457916584055597929350104673076189879548146031757015539337134080, 45413309981766158343071595730885495879802843374203042461463933470695887688968609290256384]

private theorem identity_9_216 (x : ℕ) : (factors 9 (216*x^4)).prod =
    1+(x*192)^4*polynomial cs_9_216 (x^4) := by
  simp only [factors,slopes_9,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,cs_9_216,polynomial]
  ring

private theorem rejects_9_216 : rejects 9 216 4 cs_9_216 := by
  unfold rejects
  decide +kernel

private theorem rank_9 (t k : ℕ) (ht : 3≤t)
    (hp : ∀ p∈factors 9 t, p.Prime) (he : (factors 9 t).prod=k^4+1) : False := by
  obtain ⟨a,b,x,_,_,ha,hb,hx,hparam,_⟩ := normalized_inputs 9 t k (by omega) he
  subst t
  interval_cases a <;> interval_cases b
  · exact use_finite_cell 9 1 32 5 cs_9_1 (by decide) (by decide)
      identity_9_1 rejects_9_1 x k hx ht hp he
  · exact use_finite_cell 9 3 32 5 cs_9_3 (by decide) (by decide)
      identity_9_3 rejects_9_3 x k hx ht hp he
  · exact use_finite_cell 9 9 96 5 cs_9_9 (by decide) (by decide)
      identity_9_9 rejects_9_9 x k hx ht hp he
  · exact use_finite_cell 9 27 96 8 cs_9_27 (by decide) (by decide)
      identity_9_27 rejects_9_27 x k hx ht hp he
  · exact use_finite_cell 9 2 32 13 cs_9_2 (by decide) (by decide)
      identity_9_2 rejects_9_2 x k hx ht hp he
  · exact use_finite_cell 9 6 32 5 cs_9_6 (by decide) (by decide)
      identity_9_6 rejects_9_6 x k hx ht hp he
  · exact use_finite_cell 9 18 96 5 cs_9_18 (by decide) (by decide)
      identity_9_18 rejects_9_18 x k hx ht hp he
  · exact use_finite_cell 9 54 96 5 cs_9_54 (by decide) (by decide)
      identity_9_54 rejects_9_54 x k hx ht hp he
  · exact use_finite_cell 9 4 32 5 cs_9_4 (by decide) (by decide)
      identity_9_4 rejects_9_4 x k hx ht hp he
  · exact use_finite_cell 9 12 32 13 cs_9_12 (by decide) (by decide)
      identity_9_12 rejects_9_12 x k hx ht hp he
  · exact use_finite_cell 9 36 96 5 cs_9_36 (by decide) (by decide)
      identity_9_36 rejects_9_36 x k hx ht hp he
  · exact use_finite_cell 9 108 96 5 cs_9_108 (by decide) (by decide)
      identity_9_108 rejects_9_108 x k hx ht hp he
  · exact use_finite_cell 9 8 64 5 cs_9_8 (by decide) (by decide)
      identity_9_8 rejects_9_8 x k hx ht hp he
  · exact use_finite_cell 9 24 64 4 cs_9_24 (by decide) (by decide)
      identity_9_24 rejects_9_24 x k hx ht hp he
  · exact use_sophie_cell 9 x k hx (by decide) hp
  · exact use_finite_cell 9 216 192 4 cs_9_216 (by decide) (by decide)
      identity_9_216 rejects_9_216 x k hx ht hp he

/-- All eligible parameters in ranks four through thirteen, including the
small parameters and all sixteen possible fourth-power parameter classes. -/
theorem finite_rank_chernick_exclusion (n t k : ℕ) (hn : n<10) (ht : 0<t)
    (primes : ∀ p∈factors n t, p.Prime) : (factors n t).prod ≠ k^4+1 := by
  intro he
  by_cases hsmall : t<3
  · rcases initial_parameters ⟨n,hn⟩ ⟨t,hsmall⟩ with hz | hno
    · exact (Nat.ne_of_gt ht) hz
    · change ((factors n t).prod-1).sqrt.sqrt^4 ≠ (factors n t).prod-1 at hno
      have hsub : (factors n t).prod-1=k^4 := by omega
      apply hno
      rw [hsub]
      have hpow : k^4=(k^2)^2 := by ring
      rw [hpow,Nat.sqrt_eq',Nat.sqrt_eq'] <;> ring
  · have hlarge : 3≤t := by omega
    interval_cases n
    · exact rank_0 t k hlarge primes he
    · exact rank_1 t k hlarge primes he
    · exact rank_2 t k hlarge primes he
    · exact rank_3 t k hlarge primes he
    · exact rank_4 t k hlarge primes he
    · exact rank_5 t k hlarge primes he
    · exact rank_6 t k hlarge primes he
    · exact rank_7 t k hlarge primes he
    · exact rank_8 t k hlarge primes he
    · exact rank_9 t k hlarge primes he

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

private theorem cancel_fourth (c y v : ℕ) (hc : 0 < c) (h : y ^ 4 = c ^ 4 * v) :
    ∃ w : ℕ, w ^ 4 = v := by
  have hd : c ^ 4 ∣ y ^ 4 := ⟨v, h⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hd
  refine ⟨w, Nat.mul_left_cancel (show 0 < c ^ 4 by positivity) ?_⟩
  simpa only [hw, mul_pow] using h

private theorem consecutive_square_gap (z w : ℕ) (h1 : z ^ 2 < w ^ 4)
    (h2 : w ^ 4 < (z + 1) ^ 2) : False := by
  have hid : (w ^ 2) ^ 2 = w ^ 4 := by ring
  by_cases h : w ^ 2 ≤ z
  · have hl : (w ^ 2) ^ 2 ≤ z ^ 2 := by gcongr
    omega
  · have hs : z + 1 ≤ w ^ 2 := by omega
    have hu : (z + 1) ^ 2 ≤ (w ^ 2) ^ 2 := by gcongr
    omega

set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem class_1 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 36 + 396 * x ^ 4 + 1296 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (36 + 396 * x ^ 4 + 1296 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  have hu : 0 < x ^ 4 := by positivity
  apply consecutive_square_gap (36 * x ^ 4 + 5) w
  · nlinarith only [hw, hu]
  · nlinarith only [hw, hu]

private theorem bad_3 : ∀ x w : ZMod 16, w ^ 4 ≠ 108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_3 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (108 + 3564 * x ^ 4 + 34992 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_3 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_9 : ∀ x w : ZMod 64, w ^ 4 ≠ 4 + 396 * x ^ 4 + 11664 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_9 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 324 + 32076 * x ^ 4 + 944784 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (4 + 396 * x ^ 4 + 11664 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_9 (x : ZMod 64) (w : ZMod 64)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 64)) hw

private theorem bad_27 : ∀ x w : ZMod 16, w ^ 4 ≠ 12 + 3564 * x ^ 4 + 314928 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_27 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 972 + 288684 * x ^ 4 + 25509168 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (12 + 3564 * x ^ 4 + 314928 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_27 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_2 : ∀ x w : ZMod 16, w ^ 4 ≠ 72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_2 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (72 + 1584 * x ^ 4 + 10368 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_2 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_6 : ∀ x w : ZMod 16, w ^ 4 ≠ 216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_6 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 1 ^ 4 * (216 + 14256 * x ^ 4 + 279936 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 1 y _ (by decide) he
  apply bad_6 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_18 : ∀ x w : ZMod 16, w ^ 4 ≠ 8 + 1584 * x ^ 4 + 93312 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_18 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 648 + 128304 * x ^ 4 + 7558272 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (8 + 1584 * x ^ 4 + 93312 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_18 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_54 : ∀ x w : ZMod 16, w ^ 4 ≠ 24 + 14256 * x ^ 4 + 2519424 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_54 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 1944 + 1154736 * x ^ 4 + 204073344 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 3 ^ 4 * (24 + 14256 * x ^ 4 + 2519424 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 3 y _ (by decide) he
  apply bad_54 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_4 : ∀ x w : ZMod 16, w ^ 4 ≠ 9 + 396 * x ^ 4 + 5184 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_4 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 144 + 6336 * x ^ 4 + 82944 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (9 + 396 * x ^ 4 + 5184 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_4 (x : ZMod 16) (w : ZMod 16)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 16)) hw

private theorem bad_12 : ∀ x w : ZMod 4, w ^ 4 ≠ 27 + 3564 * x ^ 4 + 139968 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_12 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 432 + 57024 * x ^ 4 + 2239488 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (27 + 3564 * x ^ 4 + 139968 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_12 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem class_36 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 1296 + 513216 * x ^ 4 + 60466176 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (1 + 396 * x ^ 4 + 46656 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  have hu : 0 < x ^ 4 := by positivity
  apply consecutive_square_gap (216 * x ^ 4) w
  · nlinarith only [hw, hu]
  · nlinarith only [hw, hu]

private theorem bad_108 : ∀ x w : ZMod 4, w ^ 4 ≠ 3 + 3564 * x ^ 4 + 1259712 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_108 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 3888 + 4618944 * x ^ 4 + 1632586752 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (3 + 3564 * x ^ 4 + 1259712 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_108 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_8 : ∀ x w : ZMod 4, w ^ 4 ≠ 18 + 1584 * x ^ 4 + 41472 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_8 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 288 + 25344 * x ^ 4 + 663552 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (18 + 1584 * x ^ 4 + 41472 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_8 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_24 : ∀ x w : ZMod 4, w ^ 4 ≠ 54 + 14256 * x ^ 4 + 1119744 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_24 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 864 + 228096 * x ^ 4 + 17915904 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 2 ^ 4 * (54 + 14256 * x ^ 4 + 1119744 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 2 y _ (by decide) he
  apply bad_24 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_72 : ∀ x w : ZMod 4, w ^ 4 ≠ 2 + 1584 * x ^ 4 + 373248 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_72 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 2592 + 2052864 * x ^ 4 + 483729408 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (2 + 1584 * x ^ 4 + 373248 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_72 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

private theorem bad_216 : ∀ x w : ZMod 4, w ^ 4 ≠ 6 + 14256 * x ^ 4 + 10077696 * (x ^ 4) ^ 2 := by
  decide +kernel

private theorem class_216 (x y : ℕ) (hx : 0 < x)
    (h : y ^ 4 = 7776 + 18475776 * x ^ 4 + 13060694016 * (x ^ 4) ^ 2) : False := by
  have he : y ^ 4 = 6 ^ 4 * (6 + 14256 * x ^ 4 + 10077696 * (x ^ 4) ^ 2) := by rw [h]; ring
  obtain ⟨w, hw⟩ := cancel_fourth 6 y _ (by decide) he
  apply bad_216 (x : ZMod 4) (w : ZMod 4)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 4)) hw

/-- No member of the original three-factor Chernick family is one more
than a fourth power, even when the displayed factors may be composite. -/
theorem three_factor_chernick_exclusion (t k : ℕ) (ht : 0 < t) :
    (6 * t + 1) * (12 * t + 1) * (18 * t + 1) ≠ k ^ 4 + 1 := by
  intro he
  let J := 36 + t * (396 + 1296 * t)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hprod : t * J = k ^ 4 := by
    have hpoly : (6*t+1)*(12*t+1)*(18*t+1) = t * J + 1 := by dsimp [J]; ring
    omega
  have hcommon (p : ℕ) (hp : p.Prime) (hpt : p ∣ t) (hpJ : p ∣ J) : p = 2 ∨ p = 3 := by
    have hterm : p ∣ t * (396 + 1296*t) := dvd_mul_of_dvd_left hpt _
    have h36 : p ∣ 36 := (Nat.dvd_add_iff_left hterm).mpr hpJ
    have hup : p ≤ 36 := Nat.le_of_dvd (by decide) h36
    interval_cases p <;> norm_num at *
  obtain ⟨a,b,x,ha,hb,hx,hparam⟩ := sixteen_fourth_power_classes t J k
    (Nat.ne_of_gt ht) (Nat.ne_of_gt hJ) hprod hcommon
  let s := 2 ^ a * 3 ^ b
  have hdiv : x ^ 4 ∣ t := ⟨s, by rw [hparam]; dsimp [s]; ring⟩
  have hd : x ^ 4 ∣ k ^ 4 := hprod ▸ dvd_mul_of_dvd_left hdiv J
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp hd
  have hY : y ^ 4 = 36*s + 396*s^2*x^4 + 1296*s^3*(x^4)^2 := by
    apply Nat.mul_left_cancel (show 0 < x ^ 4 by positivity)
    calc
      x ^ 4 * y ^ 4 = (x*y)^4 := (mul_pow x y 4).symm
      _ = t * J := by rw [←hy, hprod]
      _ = _ := by dsimp [J,s]; rw [hparam]; ring
  interval_cases a <;> interval_cases b
  · apply class_1 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_3 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_9 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_27 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_2 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_6 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_18 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_54 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_4 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_12 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_36 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_108 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_8 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_24 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_72 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring
  · apply class_216 x y hx
    convert hY using 1 <;> norm_num [s] <;> ring

/-- No eligible prime-factor extended Chernick construction is one more than
    a fourth power. The three-factor assertion also allows composite factors. -/
theorem all_rank_chernick_exclusion :
    (∀ t k : ℕ, 0 < t → (6*t+1)*(12*t+1)*(18*t+1) ≠ k^4+1) ∧
    (∀ n t k : ℕ, 0 < t → (∀ p ∈ factors n t, p.Prime) →
      (factors n t).prod ≠ k^4+1) := by
  refine ⟨three_factor_chernick_exclusion, ?_⟩
  intro n t k ht hp
  by_cases hn : n < 10
  · exact finite_rank_chernick_exclusion n t k hn ht hp
  · exact high_rank_chernick_exclusion n t k (by omega) ht hp

end MathFleet.W864
