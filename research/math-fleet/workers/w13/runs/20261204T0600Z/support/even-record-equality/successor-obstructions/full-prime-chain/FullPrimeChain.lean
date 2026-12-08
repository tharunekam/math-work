import Mathlib

namespace W13FullPrimeChain

private theorem nontrivial_factor {c : ℕ} (hc : 2 ≤ c) (hn : ¬ c.Prime) :
    ∃ a : ℕ, 2 ≤ a ∧ a < c ∧ a ∣ c := by
  by_contra! h
  apply hn
  exact Nat.prime_def_lt'.mpr ⟨hc, by
    intro a ha hlt hd
    exact h a ha hlt hd⟩

private theorem four_divisors {c : ℕ} (hc : 2 ≤ c) (hn : ¬ c.Prime)
    (hs : ∀ a : ℕ, a*a ≠ c) : 4 ≤ c.divisors.card := by
  classical
  obtain ⟨a,ha,hal,b,hb⟩ := nontrivial_factor hc hn
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hbl : b < c := by nlinarith
  have hab : a ≠ b := by intro he; subst b; exact hs a hb.symm
  have hc0 : c ≠ 0 := by omega
  have hsub : ({1,a,b,c} : Finset ℕ) ⊆ c.divisors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨b,hb⟩,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨a,by simpa [Nat.mul_comm] using hb⟩,hc0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hc0⟩
  have h := Finset.card_le_card hsub
  have h1 : (1:ℕ) ≠ a := by omega
  have h2 : (1:ℕ) ≠ b := by omega
  have h3 : (1:ℕ) ≠ c := by omega
  have h4 : a ≠ c := by omega
  have h5 : b ≠ c := by omega
  simpa [h1,h2,h3,hab,h4,h5] using h

-- Abstract arithmetic bridge: exact smooth-core classification is supplied
-- by the ordinary proof and the finite table, not assumed as a root axiom.
theorem cofactor_prime_of_budget {m j D c : ℕ}
    (hm : m = D*c) (hc : 2 ≤ c) (hcop : Nat.Coprime D c)
    (hs : ∀ a : ℕ, a*a ≠ c) (hmargin : j+2 < 4*D.divisors.card)
    (hbudget : m.divisors.card ≤ j+2) : c.Prime := by
  by_contra hn
  have ht := four_divisors hc hn hs
  rw [hm,hcop.card_divisors_mul] at hbudget
  have hmul := Nat.mul_le_mul_left D.divisors.card ht
  omega

-- Every candidate core and a nonsquare witness modulus, including rows
-- where the budget alone already excludes composite cofactors.
def coreRows : List (ℕ × ℕ × ℕ) :=
  [(1,1,3),(2,2,3),(3,3,7),(4,4,3),(5,5,3),(5,25,11),
   (6,6,7),(8,8,3),(9,9,7),(9,27,5),(9,81,7),(10,10,3),
   (10,50,11),(12,12,7),(16,16,3),(16,32,5),(16,64,3),
   (16,128,5),(16,256,3),(18,18,7),(18,54,5),(18,162,7),
   (20,20,3),(20,100,11),(24,24,7)]

theorem core_rows_budget : coreRows.all (fun row =>
    decide (2*row.2.1.divisors.card ≤ row.1+2 ∧
      row.1+2 < 4*row.2.1.divisors.card ∧ row.2.1 ≤ 256)) = true := by decide

-- The congruence D*c = -j mod p has no solution with c a square.
theorem core_rows_nonsquare : coreRows.all (fun row =>
    (List.range row.2.2).all (fun a =>
      decide ((row.2.1*(a*a)+row.1)%row.2.2 ≠ 0))) = true := by decide

theorem prime_quotient_impossible {D u v c : ℕ}
    (hu : D < u) (hv : D < v) (he : u*v = D*c) : ¬ c.Prime := by
  intro hp
  have hdiv : c ∣ u*v := ⟨D, by simpa [Nat.mul_comm] using he⟩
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

theorem large_factorization_excludes_budget {m j D c u v : ℕ}
    (hm : m = D*c) (hf : u*v = m) (hc : 2 ≤ c)
    (hu : D < u) (hv : D < v) (hcop : Nat.Coprime D c)
    (hs : ∀ a : ℕ, a*a ≠ c) (hmargin : j+2 < 4*D.divisors.card) :
    j+2 < m.divisors.card := by
  by_contra! h
  exact prime_quotient_impossible hu hv (hf.trans hm)
    (cofactor_prime_of_budget hm hc hcop hs hmargin h)

theorem sum7_factor (y z : ℕ) :
    (y+z)^7+y^7 =
      (y+z+y)*((y+z)^5*z+(y+z)^3*y^2*z+(y+z)*y^4*z+y^6) := by ring

theorem actual_score {n j : ℕ} (hj : j<n)
    (h : j+2<(n-j).divisors.card) : n+2<n-j+(n-j).divisors.card := by omega

#print axioms cofactor_prime_of_budget
#print axioms core_rows_budget
#print axioms core_rows_nonsquare
#print axioms large_factorization_excludes_budget
#print axioms sum7_factor
#print axioms actual_score
end W13FullPrimeChain
