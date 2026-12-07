import Mathlib

namespace A226014

theorem odd_geometric_plus_factor (a k : ℕ) :
    ∃ h, (2*a+1)^(2*k+1)+1 = (2*a+2)*(2*h+1) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨(2*a+1)^2*h + (2*a+1)*a, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    have he := congrArg (fun z : ℕ => z*(2*a+1)^2) hh
    nlinarith only [he]

theorem not_mersenne_odd_proper_power (p e x : ℕ) (hp : 1 < p)
    (ho : Odd p) (he : 2 ≤ e) : p^e + 1 ≠ 2^x := by
  intro eq
  have hbig : p < p^e := by
    have hs : p < p^2 := by nlinarith [Nat.mul_le_mul_left p (show 2 ≤ p by omega)]
    exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) he)
  have hx : 2 ≤ x := by
    by_contra hh
    have hsmall : x=0 ∨ x=1 := by omega
    rcases hsmall with rfl|rfl <;> simp at eq <;> omega
  have cases : e = 2*(e/2) ∨ e = 2*(e/2)+1 := by omega
  rcases cases with hev|hod
  · let u := e/2
    have hy : Odd (p^u) := ho.pow
    obtain ⟨a,ha⟩ := hy
    have hh : p^e+1=4*(a*a+a)+2 := by
      have h : e = u*2 := by omega
      rw [h,pow_mul,ha]
      ring
    have div : 4 ∣ 2^x := Nat.pow_dvd_pow 2 hx
    rw [←eq,hh] at div
    omega
  · obtain ⟨a,ha⟩ := ho
    obtain ⟨h,hh⟩ := odd_geometric_plus_factor a (e/2)
    have hplus : p^e+1=(p+1)*(2*h+1) := by
      calc
        p^e+1 = (2*a+1)^(2*(e/2)+1)+1 := congrArg₂ (fun b j : ℕ => b^j+1) (by omega) hod
        _ = (2*a+2)*(2*h+1) := hh
        _ = (p+1)*(2*h+1) := by rw [show p+1=2*a+2 by omega]
    have hd : 2*h+1 ∣ 2^x := by
      rw [←eq,hplus]
      exact dvd_mul_left _ _
    have hco : (2*h+1).Coprime (2^x) :=
      (Nat.coprime_two_right.mpr (show Odd (2*h+1) from ⟨h, by omega⟩)).pow_right x
    have h1 := Nat.gcd_eq_left hd
    rw [hco.gcd_eq_one] at h1
    have hu : 2*h+1=1 := by omega
    rw [hu,Nat.mul_one] at hplus
    omega

end A226014

#print axioms A226014.not_mersenne_odd_proper_power
