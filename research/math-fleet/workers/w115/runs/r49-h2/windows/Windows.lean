import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib

set_option maxRecDepth 8000

namespace OMA.W115.Windows

/-- A lower rational cut transfers along the exact unitary-divisor balance. -/
theorem lower_cut {A Z N D l s : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : l*((A+1)*(Z+1)) ≤ s*(2*A*Z)) :
    l*D ≤ s*N := by
  by_contra! bad
  have hp : 0 < (A+1)*(Z+1) := by positivity
  have hmul : l*D*((A+1)*(Z+1)) ≤ s*N*((A+1)*(Z+1)) := calc
    _ = (l*((A+1)*(Z+1)))*D := by ring
    _ ≤ (s*(2*A*Z))*D := Nat.mul_le_mul_right D h
    _ = s*((A+1)*(Z+1)*N) := by rw [balance]; ring
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)

/-- The cut is inclusive, so it also covers two fixed powers without losing equality. -/
theorem upper_cut {A Z N D u s : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : s*(2*A*Z) ≤ u*((A+1)*(Z+1))) :
    s*N ≤ u*D := by
  by_contra! bad
  have hp : 0 < (A+1)*(Z+1) := by positivity
  have hmul : s*N*((A+1)*(Z+1)) ≤ u*D*((A+1)*(Z+1)) := calc
    _ = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ ≤ (u*((A+1)*(Z+1)))*D := Nat.mul_le_mul_right D h
    _ = _ := by ring
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_right bad hp)

theorem strict_upper_cut {A Z N D u s : ℕ} (hD : 0 < D)
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (h : s*(2*A*Z) < u*((A+1)*(Z+1))) :
    s*N < u*D := by
  apply Nat.lt_of_mul_lt_mul_right (a := (A+1)*(Z+1))
  calc
    s*N*((A+1)*(Z+1)) = s*((A+1)*(Z+1)*N) := by ring
    _ = (s*(2*A*Z))*D := by rw [balance]; ring
    _ < (u*((A+1)*(Z+1)))*D := Nat.mul_lt_mul_of_pos_right h hD
    _ = _ := by ring

/-- A finite cap bounds a power, and an absent cap uses the limiting factor one. -/
def below (x : ℕ) : Option ℕ → Prop
  | none => True
  | some b => x ≤ b

def capNum : Option ℕ → ℕ
  | none => 1
  | some b => b

def capDen : Option ℕ → ℕ
  | none => 1
  | some b => b+1

private theorem axis_upper {x : ℕ} {b : Option ℕ} (hb : below x b) :
    x * capDen b ≤ capNum b * (x+1) := by
  cases b with
  | none => simp [capDen, capNum]
  | some b =>
    change x ≤ b at hb
    change x*(b+1) ≤ b*(x+1)
    nlinarith only [hb]

private theorem capDen_pos (b : Option ℕ) : 0 < capDen b := by
  cases b <;> simp [capDen]

/-- Natural cross-multiplication of the interval for the two powers A and Z.
Use a finite upper cap equal to the lower endpoint to fix either power. -/
theorem window {A Z N D a z : ℕ} {aCap zCap : Option ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D)
    (ha : a ≤ A) (hz : z ≤ Z) (hA : below A aCap) (hZ : below Z zCap) :
    (2*a*z)*D ≤ ((a+1)*(z+1))*N ∧
    (capDen aCap * capDen zCap)*N ≤ (2*capNum aCap*capNum zCap)*D := by
  constructor
  · apply lower_cut balance
    have h1 : a*(A+1) ≤ (a+1)*A := by nlinarith only [ha]
    have h2 : z*(Z+1) ≤ (z+1)*Z := by nlinarith only [hz]
    calc
      _ = 2*((a*(A+1))*(z*(Z+1))) := by ring
      _ ≤ 2*(((a+1)*A)*((z+1)*Z)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  · apply upper_cut balance
    calc
      _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
      _ ≤ 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (axis_upper hA) (axis_upper hZ))
      _ = _ := by ring

theorem strict_top {A Z N D : ℕ} {aCap zCap : Option ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D) (hD : 0 < D) (ha : 0 < A) (hz : 0 < Z)
    (hA : below A aCap) (hZ : below Z zCap) (openCap : aCap = none ∨ zCap = none) :
    (capDen aCap * capDen zCap)*N < (2*capNum aCap*capNum zCap)*D := by
  apply strict_upper_cut hD balance
  have h : (A*capDen aCap)*(Z*capDen zCap) <
      (capNum aCap*(A+1))*(capNum zCap*(Z+1)) := by
    rcases openCap with rfl | rfl
    · have hs : A * capDen none < capNum none * (A+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right hs (Nat.mul_pos hz (capDen_pos zCap)))
        (Nat.mul_le_mul_left _ (axis_upper hZ))
    · have hs : Z * capDen none < capNum none * (Z+1) := by simp [capDen, capNum]
      exact lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hs (Nat.mul_pos ha (capDen_pos aCap)))
        (Nat.mul_le_mul_right _ (axis_upper hA))
  calc
    _ = 2*((A*capDen aCap)*(Z*capDen zCap)) := by ring
    _ < 2*((capNum aCap*(A+1))*(capNum zCap*(Z+1))) :=
      Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ring

theorem exact_at_fixed {A Z N D : ℕ}
    (balance : (A+1)*(Z+1)*N = 2*A*Z*D) :
    ((A+1)*(Z+1))*N = (2*A*Z)*D := balance

/-- v₂(a)=4 means a is exactly 16 modulo 32. -/
theorem residue_of_valuation {a : ℕ} (ht : padicValNat 2 a = 4) : a % 32 = 16 := by
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, padicValNat_zero_right] at ht
    contradiction
  have hd : (2:ℕ)^4 ∣ a := by
    rw [← ht]
    exact pow_padicValNat_dvd
  have hnd : ¬ (2:ℕ)^5 ∣ a := by
    intro hh
    have hh' := (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp hh
    rw [Nat.factorization_def a Nat.prime_two, ht] at hh'
    omega
  change 16 ∣ a at hd
  change ¬ 32 ∣ a at hnd
  omega

theorem exponent_split {a : ℕ} (ht : padicValNat 2 a = 4) : a = 16 ∨ 48 ≤ a := by
  have := residue_of_valuation ht
  omega

/-- Recover both exponent constraints directly from the canonical H2 hypotheses. -/
theorem canonical_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 65537)
    (ht : padicValNat 2 (padicValNat 2 n) = 4) :
    (padicValNat 2 n = 16 ∨ 48 ≤ padicValNat 2 n) ∧ 2 ≤ n.factorization 65537 := by
  obtain ⟨hp, -, hs⟩ := (unique 65537).mpr rfl
  exact ⟨exponent_split ht, (hp.pow_dvd_iff_le_factorization h.2.ne').mp hs⟩

/-- 9 divides the exceptional kernel factor at every odd exponent. -/
theorem nine_dvd_odd (k : ℕ) : 9 ∣ 65537^(2*k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 65537^(2*(k+1)+1)+1 = (65537^(2*k+1)+1) +
        9*(477233152*65537^(2*k+1)) := by
      rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
      ring
    rw [h]
    exact dvd_add ih (dvd_mul_right _ _)

/-- The squarefreeness conclusion for ordinary prime 3 rules out every odd e.
Instantiate the hypothesis with the product form of the bridge's no_square at 3. -/
theorem exceptional_even {e : ℕ} (no9 : ¬ 9 ∣ 65537^e+1) : e % 2 = 0 := by
  by_contra bad
  have he : e = 2*(e/2)+1 := by omega
  exact no9 (he ▸ nine_dvd_odd (e/2))

theorem exceptional_split {e : ℕ} (he : 2 ≤ e) (no9 : ¬ 9 ∣ 65537^e+1) :
    e = 2 ∨ 4 ≤ e := by
  have := exceptional_even no9
  omega

theorem square_factors : 65537^2+1 = 2*5*8681*49477 := by decide

/-- An odd multiple of an exponent retains the whole plus-one factor. -/
theorem odd_power_factor (base b j : ℕ) :
    base^b+1 ∣ base^(b*(2*j+1))+1 := by
  have hodd : Odd (2*j+1) := ⟨j, rfl⟩
  simpa only [pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (base^b) 1

theorem exceptional_fermat_dvd {a : ℕ} (h : a % 32 = 16) : 65537 ∣ 2^a+1 := by
  have e : a = 16*(2*(a/32)+1) := by omega
  rw [e]
  exact odd_power_factor 2 16 (a/32)

/-- The exceptional exponent has at least four factors of two. The hypotheses are
the simple-prime closure, the no-square statement at 3, and unique parenthood at 3. -/
theorem exponent_multiple_sixteen (P : Finset ℕ) (e : ℕ)
    (force : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 65537 → p ∣ 65537^e+1 → p ∈ P)
    (no9 : ¬ 9 ∣ (65537^e+1) * ∏ p ∈ P, (p+1))
    (unique3 : ∀ p ∈ P, ∀ q ∈ P, 3 ∣ p+1 → 3 ∣ q+1 → p=q) :
    16 ∣ e := by
  have propagate (b j p : ℕ) (he : e = b*(2*j+1)) (hd : p ∣ 65537^b+1) :
      p ∣ 65537^e+1 := by
    rw [he]
    exact hd.trans (odd_power_factor 65537 b j)
  have cases : e%2=1 ∨ e%4=2 ∨ e%8=4 ∨ e%16=8 ∨ 16 ∣ e := by omega
  rcases cases with h | h | h | h | h
  · have d := propagate 1 (e/2) 9 (by omega) (by decide)
    exact (no9 (d.mul_right _)).elim
  · have he : e = 2*(2*(e/4)+1) := by omega
    have h5 := force 5 (by decide) (by decide) (by decide)
      (propagate 2 (e/4) 5 he (by decide))
    have h8681 := force 8681 (by norm_num) (by decide) (by decide)
      (propagate 2 (e/4) 8681 he (by decide))
    have hn := unique3 5 h5 8681 h8681 (by decide) (by decide)
    omega
  · have h17 := force 17 (by decide) (by decide) (by decide)
      (propagate 4 (e/8) 17 (by omega) (by decide))
    have hd : 9 ∣ 17+1 := by decide
    have dp : 17+1 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem _ h17
    exact (no9 ((hd.trans dp).mul_left _)).elim
  · have he : e = 8*(2*(e/16)+1) := by omega
    have h257 := force 257 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 257 he (by decide))
    have h311537 := force 311537 (by norm_num) (by decide) (by decide)
      (propagate 8 (e/16) 311537 he (by decide))
    have hn := unique3 257 h257 311537 h311537 (by decide) (by decide)
    omega
  · exact h

/-- One factor p beyond the prefix charges an additional unit to its valuation. -/
theorem prime_budget {p n m D : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hD : D ≠ 0) (hnD : ¬ p ∣ D) (hd : p*n ∣ p^m*D) :
    padicValNat p n + 1 ≤ m := by
  have h := (Nat.factorization_le_iff_dvd
    (mul_ne_zero hp.ne_zero hn) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hD)).mpr hd
  have hp' := h p
  rw [Nat.factorization_mul hp.ne_zero hn,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hD] at hp'
  simp only [Finsupp.add_apply, hp.factorization_self, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnD, add_zero,
    Nat.factorization_def n hp] at hp'
  omega

/-- A prefix of the ordinary numerator consumes at most a two-adic factors, and
at most e-1 exceptional factors. The first factor of 65537 comes from 2^a+1. -/
theorem prefix_exponents {a e n F D : ℕ} (ht : a % 32 = 16)
    (balance : (2^a+1)*(1+65537^e)*F = 2^(a+1)*65537^e*D)
    (hn : n ≠ 0) (hD : D ≠ 0) (h2 : ¬ 2 ∣ D) (hz : ¬ 65537 ∣ D)
    (hprefix : n ∣ F) :
    padicValNat 2 n ≤ a ∧ padicValNat 65537 n+1 ≤ e := by
  have prime : Nat.Prime 65537 := by norm_num
  have hz2 : ¬ 2 ∣ 65537^e := by
    intro dvd
    exact (by decide : ¬ 2 ∣ 65537) (Nat.prime_two.dvd_of_dvd_pow dvd)
  have h2z : ¬ 65537 ∣ 2^(a+1) := by
    intro dvd
    exact (by decide : ¬ 65537 ∣ 2) (prime.dvd_of_dvd_pow dvd)
  have heven : 2 ∣ 1+65537^e := by
    have ho : Odd ((65537:ℕ)^e) := (show Odd (65537:ℕ) from ⟨32768, rfl⟩).pow
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+1, by omega⟩
  have d2 : 2*n ∣ 2^(a+1)*(65537^e*D) := by
    rw [← mul_assoc, ← balance, mul_assoc]
    exact (mul_dvd_mul heven hprefix).mul_left _
  have dz : 65537*n ∣ 65537^e*(2^(a+1)*D) := by
    have hm := (mul_dvd_mul (exceptional_fermat_dvd ht) hprefix).mul_left (1+65537^e)
    calc
      _ ∣ (1+65537^e)*((2^a+1)*F) := hm
      _ = (2^a+1)*(1+65537^e)*F := by ring
      _ = 2^(a+1)*65537^e*D := balance
      _ = _ := by ring
  have nd2 : ¬ 2 ∣ 65537^e*D := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim hz2 h2
  have ndz : ¬ 65537 ∣ 2^(a+1)*D := fun hd => (prime.dvd_mul.mp hd).elim h2z hz
  have ia := prime_budget Nat.prime_two hn (mul_ne_zero (by positivity) hD) nd2 d2
  have ie := prime_budget prime hn (mul_ne_zero (by positivity) hD) ndz dz
  exact ⟨by omega, ie⟩

/-- Least permitted a at or above x. -/
def roundA (x : ℕ) : ℕ := 16 + 32*((x+15)/32)

/-- Least multiple of sixteen at or above x. -/
def roundE16 (x : ℕ) : ℕ := 16*((x+15)/16)

theorem rounded_lower {x y a e : ℕ} (hx : x ≤ a) (hy : y ≤ e)
    (ha : a % 32 = 16) (he : 16 ∣ e) : roundA x ≤ a ∧ roundE16 y ≤ e := by
  unfold roundA roundE16
  constructor <;> omega

end OMA.W115.Windows

