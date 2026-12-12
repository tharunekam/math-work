import Mathlib

namespace Erdos552

theorem adjusted_balance_not_coprime (a b x y : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hbal : a*x = b*y) :
    ¬ Nat.Coprime (a+b) (x+y) := by
  intro hcop
  have hdiv : x+y ∣ (a+b)*x := by
    refine ⟨b, ?_⟩
    nlinarith only [hbal]
  have hdx : x+y ∣ x := hcop.symm.dvd_of_dvd_mul_left hdiv
  have hb := Nat.le_of_dvd hx hdx
  omega

theorem adjusted_divisor_one (q s : ℤ)
    (hq : 2 ≤ q) (hs : q ∣ s)
    (hn : q ∣ 4*s^4+s^2+1) : False := by
  have hd : q ∣ s*(s*(4*s^2+1)) := dvd_mul_of_dvd_left hs _
  have h1 := dvd_sub hn hd
  have hp : 4*s^4+s^2+1-s*(s*(4*s^2+1)) = 1 := by ring
  rw [hp] at h1
  rcases h1 with ⟨t, ht⟩
  by_cases hpos : 1 ≤ t
  · have hmul := mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ t-1 by omega)
    nlinarith only [ht,hmul,hq]
  · have hmul := mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ -t by omega)
    nlinarith only [ht,hmul]

theorem adjusted_resultant_minus (s r q : ℤ)
    (hq : 2 ≤ q)
    (hs : (2*r^4+2*r^3+5*r^2+6*r+3) ∣ s)
    (hn : q ∣ 4*s^4+s^2+1)
    (hz : q ∣ 2*s^2-s-r) : False := by
  let z := 2*s^2-s-r
  let t := 2*s^2+s+r+1
  let a := 2*r+1
  let b := r^2+r+1
  let c := a*s+b
  change q ∣ z at hz
  have hd := dvd_sub hn (show q ∣ z*t from dvd_mul_of_dvd_left hz _)
  have he : 4*s^4+s^2+1-z*t = c := by dsimp [z,t,c,a,b]; ring
  rw [he] at hd
  have hdiv : q ∣ a^2*z-c*(2*c-4*b-a) :=
    dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left hd _)
  have hC : a^2*z-c*(2*c-4*b-a) = 2*r^4+2*r^3+5*r^2+6*r+3 := by
    dsimp [z,c,a,b]
    ring
  rw [hC] at hdiv
  exact adjusted_divisor_one q s hq (dvd_trans hdiv hs) hn

theorem adjusted_resultant_plus (s r q : ℤ)
    (hq : 2 ≤ q)
    (hs : (2*r^4+6*r^3+11*r^2+6*r+2) ∣ s)
    (hn : q ∣ 4*s^4+s^2+1)
    (hz : q ∣ 2*s^2+s+r+1) : False := by
  let z := 2*s^2+s+r+1
  let t := 2*s^2-s-r
  let a := 2*r+1
  let b := r^2+r+1
  let c := a*s+b
  change q ∣ z at hz
  have hd := dvd_sub hn (show q ∣ z*t from dvd_mul_of_dvd_left hz _)
  have he : 4*s^4+s^2+1-z*t = c := by dsimp [z,t,c,a,b]; ring
  rw [he] at hd
  have hdiv : q ∣ a^2*z-c*(2*c-4*b+a) :=
    dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left hd _)
  have hC : a^2*z-c*(2*c-4*b+a) = 2*r^4+6*r^3+11*r^2+6*r+2 := by
    dsimp [z,c,a,b]
    ring
  rw [hC] at hdiv
  exact adjusted_divisor_one q s hq (dvd_trans hdiv hs) hn

theorem adjusted_triangular_profile (s w c : ℤ)
    (hs : 2 ≤ s) (hc : 0 ≤ c)
    (h : w*(w-1)=s*s+c-1) :
    ∃ r : ℤ, 0 ≤ r ∧ (w=s+r+1 ∨ w= -s-r) ∧
      c=(2*r+1)*s+r*(r+1)+1 := by
  have hlarge : s+1 ≤ w ∨ w ≤ -s := by
    by_contra! hn
    have hp := mul_nonneg (show 0 ≤ s-w by omega) (show 0 ≤ s+w-1 by omega)
    nlinarith only [hp,h,hs,hc]
  rcases hlarge with hw | hw
  · refine ⟨w-s-1, by omega, Or.inl (by ring), ?_⟩
    nlinarith only [h]
  · refine ⟨-w-s, by omega, Or.inr (by ring), ?_⟩
    nlinarith only [h]

end Erdos552

#print axioms Erdos552.adjusted_balance_not_coprime
#print axioms Erdos552.adjusted_divisor_one
#print axioms Erdos552.adjusted_resultant_minus
#print axioms Erdos552.adjusted_resultant_plus
#print axioms Erdos552.adjusted_triangular_profile
