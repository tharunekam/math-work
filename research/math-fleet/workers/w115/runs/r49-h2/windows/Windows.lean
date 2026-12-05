import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib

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

end OMA.W115.Windows
