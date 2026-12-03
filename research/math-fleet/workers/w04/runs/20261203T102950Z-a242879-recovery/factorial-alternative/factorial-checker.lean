import OMAReductions.R_oeis_a242879_R1

namespace A9F242879

private def fact165 : ℕ := 54239106661315887749844950142128418438215720379413698342567269131165730172604765680403290849565015553604650354393935095487058155225915554489271207416431263907819225703574088519286376487014046409943976621391856730220500349076942933314077895545443758280540160000000000000000000000000000000000000000

private theorem factorial165_value : Nat.factorial 165 = fact165 := by decide +kernel

private theorem factorialTest (p b : ℕ) (hb : b < p) (h2 : 2 ≤ p)
    (hcap : p < (b + 1) ^ 2) :
    Nat.gcd p (Nat.factorial b) = 1 ↔ Nat.Prime p := by
  constructor
  · intro hc
    have hmin : b < p.minFac :=
      (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hmono := Nat.pow_le_pow_left (show b + 1 ≤ p.minFac by omega) 2
    exact (not_le_of_gt hcap) (hmono.trans hsq)
  · intro hp
    exact (hp.coprime_factorial_of_lt hb).gcd_eq_one

private def primeCore (p : ℕ) : Bool :=
  if p < 4 then decide p.Prime
  else if p < 16 then Nat.gcd p 6 == 1
  else if p < 169 then Nat.gcd p 479001600 == 1
  else Nat.gcd p fact165 == 1

private theorem primeCore_iff (p : ℕ) (hcp : p < 27556) :
    primeCore p = true ↔ Nat.Prime p := by
  by_cases h4 : p < 4
  · simp only [primeCore, if_pos h4, decide_eq_true_eq]
  by_cases h16 : p < 16
  · simp only [primeCore, if_neg h4, if_pos h16, beq_iff_eq]
    exact factorialTest p 3 (by omega) (by omega) h16
  by_cases h169 : p < 169
  · simp only [primeCore, if_neg h4, if_neg h16, if_pos h169, beq_iff_eq]
    exact factorialTest p 12 (by omega) (by omega) h169
  · simp only [primeCore, if_neg h4, if_neg h16, if_neg h169, beq_iff_eq]
    rw [← factorial165_value]
    exact factorialTest p 165 (by omega) (by omega) hcp

def pB (p : ℕ) : Bool := decide (p < 27556) && primeCore p

def cB (m : ℕ) : Bool := decide (m < 27556) && !(primeCore m)

def gapB (a b : ℕ) : Bool := (List.range' (a + 1) (b - a - 1)).all cB

lemma pB_sound (p : ℕ) (h : pB p = true) : Nat.Prime p := by
  simp only [pB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (primeCore_iff p h.1).mp h.2

lemma cB_sound (m : ℕ) (h : cB m = true) : ¬ Nat.Prime m := by
  simp only [cB, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hp
  have hcore := (primeCore_iff m h.1).mpr hp
  simpa [hcore] using h.2

end A9F242879
