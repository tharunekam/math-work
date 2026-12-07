module
public import Mathlib
@[expose] public section
namespace W13PolynomialSuccessor

/-- A product with both factors greater than the exact denominator cannot
have a prime quotient. This is the arithmetic core, not the canonical root. -/
theorem prime_quotient_impossible {D u v c : ℕ}
    (hu : D < u) (hv : D < v) (he : u*v = D*c) : ¬ c.Prime := by
  intro hp
  have hdiv : c ∣ u*v := by
    exact ⟨D, by simpa [Nat.mul_comm] using he⟩
  rcases hp.dvd_mul.mp hdiv with hd | hd
  · have hc : c ≤ u := Nat.le_of_dvd (by omega) hd
    have h1 := Nat.mul_le_mul_right v hc
    have h2 := Nat.mul_le_mul_left c (show D+1 ≤ v by omega)
    have hpos := hp.pos
    nlinarith
  · have hc : c ≤ v := Nat.le_of_dvd (by omega) hd
    have h1 := Nat.mul_le_mul_left u hc
    have h2 := Nat.mul_le_mul_right c (show D+1 ≤ u by omega)
    have hpos := hp.pos
    nlinarith

theorem three_le_card_of_nonprime {c : ℕ}
    (hc : 2 ≤ c) (hn : ¬ c.Prime) : 3 ≤ c.divisors.card := by
  classical
  by_contra! h
  apply hn
  refine Nat.prime_def_lt'.mpr ⟨hc, ?_⟩
  intro a ha hlt hd
  have hc0 : c ≠ 0 := by omega
  have hs : ({1,a,c} : Finset ℕ) ⊆ c.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨hd,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hc0⟩
  have hcount := Finset.card_le_card hs
  have h1 : (1:ℕ) ≠ a := by omega
  have h2 : (1:ℕ) ≠ c := by omega
  have h3 : a ≠ c := by omega
  have hthree : 3 ≤ c.divisors.card := by simpa [h1,h2,h3] using hcount
  omega

theorem factored_branch_divisor_lower {A D u v c : ℕ}
    (hc : 2 ≤ c) (hcop : A.Coprime c)
    (hu : D < u) (hv : D < v) (he : u*v = D*c) :
    3*A.divisors.card ≤ (A*c).divisors.card := by
  have hn := prime_quotient_impossible hu hv he
  have hthree := three_le_card_of_nonprime hc hn
  rw [hcop.card_divisors_mul]
  have hmul := Nat.mul_le_mul_left A.divisors.card hthree
  simpa [Nat.mul_comm] using hmul

theorem factored_branch_score_excess {n j A D u v c : ℕ}
    (hj : j < n) (hm : n-j = A*c)
    (hc : 2 ≤ c) (hcop : A.Coprime c)
    (hu : D < u) (hv : D < v) (he : u*v = D*c)
    (hbudget : j+2 < 3*A.divisors.card) :
    n+2 < (n-j)+(n-j).divisors.card := by
  have h := factored_branch_divisor_lower hc hcop hu hv he
  rw [← hm] at h
  omega

-- Positive-polynomial sum-of-odd-powers identities (x=y+z).
theorem sum3_factor (y z : ℕ) :
    (y+z)^3+y^3 = (y+z+y)*((y+z)*z+y^2) := by ring

theorem sum7_factor (y z : ℕ) :
    (y+z)^7+y^7 =
      (y+z+y)*((y+z)^5*z+(y+z)^3*y^2*z+(y+z)*y^4*z+y^6) := by ring

theorem sum11_factor (y z : ℕ) :
    (y+z)^11+y^11 =
      (y+z+y)*((y+z)^9*z+(y+z)^7*y^2*z+(y+z)^5*y^4*z+
        (y+z)^3*y^6*z+(y+z)*y^8*z+y^10) := by ring

#print axioms prime_quotient_impossible
#print axioms three_le_card_of_nonprime
#print axioms factored_branch_divisor_lower
#print axioms factored_branch_score_excess
#print axioms sum3_factor
#print axioms sum7_factor
#print axioms sum11_factor
end W13PolynomialSuccessor
