import SingleDivisor

/-! The two prime factors previously built into the search modulus can be removed.
Given the least denominator x, only divisors of x² up to x have to be tested. -/

namespace SierpinskiSingleDivisor

private theorem remove_prime_square {p x u : ℕ} (hp : p.Prime) (hpu : ¬p ∣ u)
    (hu : u ∣ (p*x)^2) : u ∣ x^2 := by
  have hc : u.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right 2
  apply hc.dvd_of_dvd_mul_left
  simpa only [mul_pow] using hu

/-- The one-prime and two-prime cases are obtained by separating the two copies of p
in a complementary divisor pair of (p*x)². -/
theorem square_of_first_denominator {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    Solution p ↔ ∃ x d : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ d ∣ x^2 ∧
      ((5*x-p) ∣ x+d ∨ (5*x-p) ∣ p*x+d) := by
  rw [criterion hp hp5]
  constructor
  · rintro ⟨x,u,lo,hi,hu,hcu⟩
    obtain ⟨v,hprod,hcv⟩ := both_congruences hp hp5 lo hi u hu hcu
    by_cases hpu : p ∣ u
    · by_cases hpv : p ∣ v
      · obtain ⟨d,rfl⟩ := hpu
        obtain ⟨e,rfl⟩ := hpv
        have de : d*e = x^2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos : 0 < p*p)
          calc
            (p*p)*(d*e) = (p*d)*(p*e) := by ring
            _ = (p*x)^2 := hprod
            _ = (p*p)*x^2 := by ring
        have hc : (5*x-p).Coprime p :=
          Nat.Coprime.of_dvd_right (show p ∣ p*x from ⟨x,rfl⟩) (coprime_remainder hp hp5 lo hi)
        refine ⟨x,d,lo,hi,⟨e,de.symm⟩,Or.inl (hc.dvd_of_dvd_mul_left ?_)⟩
        simpa only [Nat.mul_add] using hcu
      · have hv : v ∣ (p*x)^2 := ⟨u,by rw [← hprod, Nat.mul_comm]⟩
        exact ⟨x,v,lo,hi,remove_prime_square hp hpv hv,Or.inr hcv⟩
    · exact ⟨x,u,lo,hi,remove_prime_square hp hpu hu,Or.inr hcu⟩
  · rintro ⟨x,d,lo,hi,⟨e,he⟩,hr | hr⟩
    · refine ⟨x,p*d,lo,hi,⟨p*e,?_⟩,?_⟩
      · calc
          (p*x)^2 = p^2*x^2 := by ring
          _ = p^2*(d*e) := by rw [he]
          _ = (p*d)*(p*e) := by ring
      · simpa only [Nat.mul_add] using (dvd_mul_of_dvd_right hr p)
    · refine ⟨x,d,lo,hi,⟨p^2*e,?_⟩,hr⟩
      calc
        (p*x)^2 = p^2*x^2 := by ring
        _ = p^2*(d*e) := by rw [he]
        _ = d*(p^2*e) := by ring

/-- Passing to the complementary divisor interchanges the two weighted congruences. -/
theorem weighted_complement {r x d e : ℕ} (hc : r.Coprime x) (p : ℕ) (de : d*e = x^2) :
    r ∣ p*x+d ↔ r ∣ x+p*e := by
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_left
    have he : x*(x+p*e) = e*(p*x+d) := by
      calc
        x*(x+p*e) = p*x*e+x^2 := by ring
        _ = e*(p*x+d) := by rw [← de]; ring
    rw [he]
    exact dvd_mul_of_dvd_right h e
  · intro h
    apply hc.dvd_of_dvd_mul_left
    have he : x*(p*x+d) = d*(x+p*e) := by
      calc
        x*(p*x+d) = p*x^2+x*d := by ring
        _ = d*(x+p*e) := by rw [← de]; ring
    rw [he]
    exact dvd_mul_of_dvd_right h d

/-- For a fixed first denominator the complete test uses only positive divisors of x²
no larger than x. The three residual tests use the same modulus 5*x-p. -/
theorem small_square_of_first_denominator {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    Solution p ↔ ∃ x d : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧
      0 < d ∧ d ≤ x ∧ d ∣ x^2 ∧
      ((5*x-p) ∣ x+d ∨ (5*x-p) ∣ p*x+d ∨ (5*x-p) ∣ x+p*d) := by
  rw [square_of_first_denominator hp hp5]
  constructor
  · rintro ⟨x,d,lo,hi,hd,hr⟩
    have hx : 0 < x := by omega
    have hsq : 0 < x^2 := pow_pos hx _
    by_cases hsmall : d ≤ x
    · exact ⟨x,d,lo,hi,Nat.pos_of_dvd_of_pos hd hsq,hsmall,hd,
        hr.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · obtain ⟨e,he⟩ := hd
      have hx2 : x*x = d*e := by simpa only [pow_two] using he
      have hed : e ∣ x^2 := ⟨d,by rw [he,Nat.mul_comm]⟩
      have hel : e ≤ x := by
        by_contra! hbig
        have hh := Nat.mul_lt_mul_of_pos_right (show x<d by omega) hx
        have hk := Nat.mul_le_mul_left d hbig.le
        omega
      have hc : (5*x-p).Coprime x :=
        Nat.Coprime.of_dvd_right (show x ∣ p*x from ⟨p,Nat.mul_comm p x⟩)
          (coprime_remainder hp hp5 lo hi)
      refine ⟨x,e,lo,hi,Nat.pos_of_dvd_of_pos hed hsq,hel,hed,?_⟩
      rcases hr with hu | hu
      · exact Or.inl (complement hc he.symm hu)
      · exact Or.inr (Or.inr ((weighted_complement hc p he.symm).mp hu))
  · rintro ⟨x,d,lo,hi,_,_,hd,ha | hb | hc⟩
    · exact ⟨x,d,lo,hi,hd,Or.inl ha⟩
    · exact ⟨x,d,lo,hi,hd,Or.inr hb⟩
    · obtain ⟨e,he⟩ := hd
      have hedge : e*d = x^2 := by rw [Nat.mul_comm,← he]
      have co : (5*x-p).Coprime x :=
        Nat.Coprime.of_dvd_right (show x ∣ p*x from ⟨p,Nat.mul_comm p x⟩)
          (coprime_remainder hp hp5 lo hi)
      exact ⟨x,e,lo,hi,⟨d,hedge.symm⟩,Or.inr ((weighted_complement co p hedge).mpr hc)⟩

end SierpinskiSingleDivisor
