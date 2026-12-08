import Mathlib

namespace W13Gap8FullChain

-- New isolated support draft; not an official or kernel-checked root proof.
theorem cofactor_residues {n c : ℕ} (hn : n = 8*c+16)
    (h5 : n%5=0) (h7 : n%7=0) : c%5=3 ∧ c%7=5 := by omega

theorem cofactor_not_square_cube {c : ℕ} (h5 : c%5=3) (h7 : c%7=5) :
    (∀ x : ℕ, x*x ≠ c) ∧ (∀ x : ℕ, x*x*x ≠ c) := by
  constructor
  · intro x hx
    have hm : (x*x)%5=3 := by rw [hx]; exact h5
    rw [Nat.mul_mod x x 5] at hm
    have hlt := Nat.mod_lt x (by decide : 0<5)
    interval_cases hr : x%5 <;> simp_all
  · intro x hx
    have hm : (x*x*x)%7=5 := by rw [hx]; exact h7
    rw [Nat.mul_mod (x*x) x 7, Nat.mul_mod x x 7] at hm
    have hlt := Nat.mod_lt x (by decide : 0<7)
    interval_cases hr : x%7 <;> simp_all

-- A repeated factor of a nonsquare, noncube gives six distinct divisors.
theorem six_divisors_of_square_dvd {c p : ℕ} (hc : 0<c) (hp : 1<p)
    (hd : p*p ∣ c) (hs : ∀ x : ℕ, x*x ≠ c)
    (ht : ∀ x : ℕ, x*x*x ≠ c) : 6 ≤ c.divisors.card := by
  classical
  obtain ⟨b,hb⟩ := hd
  have hb0 : 0<b := by
    by_contra! h
    have : b=0 := by omega
    simp [this] at hb
    omega
  have hb1 : b ≠ 1 := by intro h; subst b; exact hs p (by simpa using hb.symm)
  have hbp : b ≠ p := by intro h; subst b; exact ht p hb.symm
  have hbp2 : b ≠ p*p := by intro h; subst b; exact hs (p*p) hb.symm
  have hb2 : 2 ≤ b := by omega
  have hpp : p < p*p := by nlinarith
  have hpb : p < p*b := by nlinarith [Nat.mul_le_mul_left p hb2]
  have hbpb : b < p*b := by nlinarith [Nat.mul_le_mul_right b (show 2 ≤ p by omega)]
  have hppc : p*p < c := by nlinarith [Nat.mul_le_mul_left (p*p) hb2]
  have hpbc : p*b < c := by
    have h := Nat.mul_le_mul_right (p*b) (show 2 ≤ p by omega)
    nlinarith [show p*(p*b)=c by rw [hb]; ring]
  have hpppb : p*p ≠ p*b := by
    intro h
    exact hbp (Nat.eq_of_mul_eq_mul_left (by omega : 0<p) h).symm
  have hsub : ({1,p,p*p,b,p*b,c} : Finset ℕ) ⊆ c.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hc.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p*b,by rw [hb]; ring⟩,hc.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨b,hb⟩,hc.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p*p,by rw [hb]; ring⟩,hc.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p,by rw [hb]; ring⟩,hc.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hc.ne'⟩
  have hcard := Finset.card_le_card hsub
  have h1p : (1:ℕ) ≠ p := by omega
  have h1pp : (1:ℕ) ≠ p*p := by omega
  have h1b : (1:ℕ) ≠ b := by omega
  have h1pb : (1:ℕ) ≠ p*b := by omega
  have h1c : (1:ℕ) ≠ c := by omega
  have hpc : p ≠ c := by omega
  have hbc : b ≠ c := by omega
  simpa [h1p,h1pp,h1b,h1pb,h1c,hpp.ne,hbp.symm,hpb.ne,hpc,
    hbp2.symm,hpppb,hppc.ne,hbpb.ne,hbc,hpbc.ne] using hcard

theorem shift16_repeated_factor {n c p : ℕ} (hn : n=8*c+16)
    (hc : 0<c) (hcop : Nat.Coprime 8 c) (h5 : n%5=0) (h7 : n%7=0)
    (hp : 1<p) (hd : p*p ∣ c) : 24 ≤ (n-16).divisors.card := by
  obtain ⟨r5,r7⟩ := cofactor_residues hn h5 h7
  obtain ⟨hs,ht⟩ := cofactor_not_square_cube r5 r7
  have h := six_divisors_of_square_dvd hc hp hd hs ht
  have he : n-16=8*c := by omega
  rw [he,hcop.card_divisors_mul]
  have h8 : (8:ℕ).divisors.card=4 := by decide
  rw [h8]
  omega

-- General positive offset: an attaining-support prime outside the smooth
-- core cannot divide a nonzero offset smaller than the residual prime.
theorem support_prime_offset_impossible {r m D P q delta : ℕ}
    (hP : P.Prime) (hq : q.Prime) (hm : m=D*P) (hgap : m=r+delta)
    (hr : q ∣ r) (hd : q ∣ delta) (hD : ¬ q ∣ D)
    (hdelta : 0<delta) (hsmall : delta<P) : False := by
  have hqm : q ∣ m := hgap ▸ dvd_add hr hd
  rw [hm] at hqm
  rcases hq.dvd_mul.mp hqm with h | h
  · exact hD h
  · have he := (Nat.prime_dvd_prime_iff_eq hq hP).mp h
    have hle := Nat.le_of_dvd hdelta hd
    omega

-- The negative offset variant has the same divisor argument.
theorem support_prime_negative_offset_impossible {r m D P q delta : ℕ}
    (hP : P.Prime) (hq : q.Prime) (hm : m=D*P) (hgap : r=m+delta)
    (hr : q ∣ r) (hd : q ∣ delta) (hD : ¬ q ∣ D)
    (hdelta : 0<delta) (hsmall : delta<P) : False := by
  have hsub : r-delta=m := by omega
  have hqm : q ∣ m := hsub ▸ Nat.dvd_sub hr hd
  rw [hm] at hqm
  rcases hq.dvd_mul.mp hqm with h | h
  · exact hD h
  · have he := (Nat.prime_dvd_prime_iff_eq hq hP).mp h
    have hle := Nat.le_of_dvd hdelta hd
    omega

#print axioms cofactor_not_square_cube
#print axioms six_divisors_of_square_dvd
#print axioms shift16_repeated_factor
#print axioms support_prime_offset_impossible
#print axioms support_prime_negative_offset_impossible
end W13Gap8FullChain
