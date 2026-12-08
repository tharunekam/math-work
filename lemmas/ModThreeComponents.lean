import OMAReductions.R_Erdos1052_erdos_1052_R1
import ModThreeRigidity

/-! Modulo-three constraints for the unitary-perfect branch with repeated odd prime 53. -/

namespace ModThreeComponents

-- These three local consequences of the registered root product formula follow the
-- catalogue's 53-kernel reduction R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.
-- Keeping the proof at the root avoids importing its unrelated finite certificates.
theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at this

theorem fac_one {n p : ℕ} (hn : n ≠ 0) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p :=
    (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have h2le : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr h2le
  exact hz ((hS p).mp ⟨hpr, h2, hsq⟩)

/-- The successor of an ordinary prime divides twice the unitary-perfect number. -/
theorem ordinary_component {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp53 : p ≠ 53) : p+1 ∣ 2*n := by
  have pmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  simpa only [fac_one h.2.ne' unique pmem hp2 hp53, pow_one, Nat.add_comm 1] using
    single_dvd h pmem

/-- The product of successors of distinct ordinary primes divides twice the number. -/
theorem ordinary_pair {n p s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp53 : p ≠ 53)
    (hs : s.Prime) (hsn : s ∣ n) (hs2 : s ≠ 2) (hs53 : s ≠ 53) (hps : p ≠ s) :
    (p+1)*(s+1) ∣ 2*n := by
  have pmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have smem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs, hsn, h.2.ne'⟩
  simpa only [fac_one h.2.ne' unique pmem hp2 hp53, fac_one h.2.ne' unique smem hs2 hs53,
    pow_one, Nat.add_comm 1] using pair_dvd h pmem smem hps

/-- No ordinary prime can divide the successors of two distinct ordinary prime divisors. -/
theorem ordinary_collision {n p s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 53)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp53 : p ≠ 53)
    (hs : s.Prime) (hsn : s ∣ n) (hs2 : s ≠ 2) (hs53 : s ≠ 53) (hps : p ≠ s)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (drp : r ∣ p+1) (drs : r ∣ s+1) :
    False := by
  have pair := ordinary_pair h unique hp hpn hp2 hp53 hs hsn hs2 hs53 hps
  have sqdiv : r^2 ∣ 2*n := by simpa only [sq] using (mul_dvd_mul drp drs).trans pair
  have cop := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left 2
  exact hr53 ((unique r).mp ⟨hr, hr2, cop.dvd_of_dvd_mul_left sqdiv⟩)

/-- Two ordinary primes congruent to 2 modulo 3 both supply 3, so they coincide. -/
theorem ordinary_eq {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p.Prime) (hpn : p ∣ n) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hp3 : p % 3 = 2)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : q ≠ 2) (hq53 : q ≠ 53) (hq3 : q % 3 = 2) :
    p = q := by
  by_contra hne
  exact ordinary_collision h unique hp hpn hp2 hp53 hq hqn hq2 hq53 hne
    (by decide : Nat.Prime 3) (by decide) (by decide) (by omega) (by omega)

/-- If the exponent of 53 is even, every prime of its odd successor component is 1 modulo 3. -/
theorem even_component {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (evenExponent : Even (n.factorization 53)) (hp : p.Prime)
    (hd : p ∣ (1 + 53 ^ n.factorization 53) / 2) : p % 3 = 1 := by
  let e := n.factorization 53
  let M := (1 + 53 ^ e) / 2
  have residue4 : 53^e % 4 = 1 := by
    simpa [Nat.ModEq] using (show (53 : ℕ) ≡ 1 [MOD 4] by decide).pow e
  obtain ⟨k, hk⟩ := evenExponent
  have even_form : e = 2*k := by change n.factorization 53 = 2*k; omega
  have residue3 : 53^e % 3 = 1 := by
    rw [even_form, pow_mul]
    simpa [Nat.ModEq] using (show (53^2 : ℕ) ≡ 1 [MOD 3] by decide).pow k
  have twice : 2*M = 1 + 53^e := by dsimp [M]; omega
  have oddM : ¬ 2 ∣ M := by omega
  have modM : M % 3 = 1 := by omega
  have root : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have successor := single_dvd h (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 53), root, h.2.ne'⟩)
  have half_dvd : M ∣ n := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [twice]
    exact successor
  have no53 (t : ℕ) : ¬ 53 ∣ 1 + 53^t := by
    cases t with
    | zero => decide
    | succ i => rw [pow_succ]; omega
  have not_root {r : ℕ} (dr : r ∣ M) : r ≠ 53 := by
    rintro rfl
    apply no53 e
    rw [← twice]
    exact dr.trans (dvd_mul_left M 2)
  have not_two {r : ℕ} (dr : r ∣ M) : r ≠ 2 := by
    rintro rfl
    exact oddM dr
  refine ModThreeRigidity.rigid_of_one modM ?_ ?_ hp hd
  · intro r hr ds
    have dr : r ∣ M := (dvd_mul_right r r).trans ds
    exact not_root dr ((unique r).mp ⟨hr, not_two dr, by simpa only [sq] using ds.trans half_dvd⟩)
  · intro a b ha da ra hb db rb
    exact ordinary_eq h unique ha (da.trans half_dvd) (not_two da) (not_root da) ra
      hb (db.trans half_dvd) (not_two db) (not_root db) rb

/-- The exponent of 53 is even: otherwise its successor component supplies a square of 3. -/
private theorem exponent_even {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53) : Even (n.factorization 53) := by
  rcases Nat.even_or_odd (n.factorization 53) with he | ho
  · exact he
  · have root : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
    have successor := single_dvd h (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 53), root, h.2.ne'⟩)
    have supply : 54 ∣ 1 + 53 ^ n.factorization 53 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow 1 53
    have s : (3:ℕ)^2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left
      ((by decide : 9 ∣ 54).trans (supply.trans successor))
    have impossible := (unique 3).mp ⟨by decide, by decide, s⟩
    omega

/-- Every prime divisor of the odd part of the 53-successor is 1 modulo 3. -/
theorem component {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)
    (hp : p.Prime) (hd : p ∣ (1 + 53 ^ n.factorization 53) / 2) : p % 3 = 1 :=
  even_component h unique (exponent_even h unique) hp hd

#print axioms ordinary_component
#print axioms ordinary_pair
#print axioms ordinary_collision
#print axioms ordinary_eq
#print axioms even_component
#print axioms component

end ModThreeComponents
