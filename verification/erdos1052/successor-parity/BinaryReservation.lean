import ModThreeComponents

/-! Reservations of the residue-two prime by the binary successor. -/

namespace BinaryReservation

open ModThreeComponents

private theorem even_successor {u : ℕ} (k : ℕ) (hu : u % 2 = 1) : 2 ∣ 1+u^k := by
  have z : u^k % 2 = 1 := by
    simpa [Nat.ModEq] using (show u ≡ 1 [MOD 2] from hu).pow k
  omega

/-- Two odd primes dividing the unitary-perfect number force it to be even. -/
private theorem has_two {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (pn : p ∣ n) (p2 : p ≠ 2) (p53 : p ≠ 53)
    (root : 53 ∣ n) : 2 ∣ n := by
  have both := pair_dvd h (hp.mem_primeFactors pn h.2.ne')
    ((by decide : Nat.Prime 53).mem_primeFactors root h.2.ne') p53
  have evenp := even_successor (n.factorization p) (hp.eq_two_or_odd.resolve_left p2)
  have even53 := even_successor (n.factorization 53) (by decide : 53 % 2 = 1)
  have four : 2*2 ∣ 2*n := (mul_dvd_mul evenp even53).trans both
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp four

/-- A fourth power modulo 53 never equals minus one. -/
private theorem fourth {x : ℕ} : ¬ 53 ∣ 1+x^4 := by
  have table : ∀ j : Fin 53, (1 + (j : ℕ)^4) % 53 ≠ 0 := by decide +kernel
  intro h
  apply table ⟨x%53, Nat.mod_lt _ (by decide)⟩
  exact (((Nat.mod_modEq x 53).pow 4).add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr h)

private theorem binary_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 1 + 2^a := by
  have hk : a = 4 * (a / 4) + 2 := by omega
  have pow4 : 2 ^ (4 * (a/4)) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show (2 : ℕ)^4 ≡ 1 [MOD 5] by decide).pow (a/4)
  have ht : 2 ^ a ≡ 4 [MOD 5] := by
    calc 2 ^ a = 2 ^ (4 * (a / 4)) * 2 ^ 2 := by
           rw [← pow_add]; exact congrArg (2 ^ ·) hk
         _ ≡ 1 * 2^2 [MOD 5] := pow4.mul_right _
         _ = 4 := by decide
  exact Nat.modEq_zero_iff_dvd.mp ((ht.add_left 1).trans (by decide))

/-- For even positive binary exponent the binary component contains an ordinary
prime congruent to two modulo three, including the case when 53 divides the component. -/
theorem binary_supplies {a : ℕ} (ha : 0 < a) (hev : Even a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 1+2^a ∧ q ≠ 2 ∧ q ≠ 53 ∧ q % 3 = 2 := by
  by_cases h4 : a % 4 = 2
  · exact ⟨5, by decide, binary_five h4, by decide, by decide, by decide⟩
  obtain ⟨k,hk⟩ := hev
  have a4 : a = (a/4)*4 := by omega
  have miss : ¬ 53 ∣ 1+2^a := by
    rw [a4, pow_mul]
    exact fourth
  have two_even : 2^a % 2 = 0 := Nat.two_pow_mod_two_eq_zero.mpr ha
  have residue : 2^a % 3 = 1 := by
    rw [show a = 2*k by omega, pow_mul]
    simpa [Nat.ModEq] using (show (2^2 : ℕ) ≡ 1 [MOD 3] by decide).pow k
  obtain ⟨q,hq,qd,qr⟩ := ModThreeRigidity.exists_prime_two (M := 1+2^a) (by omega)
  refine ⟨q,hq,qd,?_,?_,qr⟩
  · rintro rfl
    omega
  · rintro rfl
    exact miss qd

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 53)

/-- The binary component and an ordinary successor cannot share an ordinary prime. -/
private theorem overlap {p r : ℕ} (n2 : 2 ∣ n)
    (hp : p.Prime) (pn : p ∣ n) (p2 : p ≠ 2) (p53 : p ≠ 53)
    (hr : r.Prime) (r2 : r ≠ 2) (r53 : r ≠ 53)
    (rb : r ∣ 1+2^n.factorization 2) (rp : r ∣ p+1) : False := by
  have pm := hp.mem_primeFactors pn h.2.ne'
  have both := pair_dvd h (Nat.prime_two.mem_primeFactors n2 h.2.ne') pm p2.symm
  rw [fac_one h.2.ne' unique pm p2 p53, pow_one, Nat.add_comm 1 p] at both
  have sqdiv : r^2 ∣ 2*n := by simpa only [sq] using (mul_dvd_mul rb rp).trans both
  have cop := ((Nat.coprime_primes hr Nat.prime_two).mpr r2).pow_left 2
  exact r53 ((unique r).mp ⟨hr, r2, cop.dvd_of_dvd_mul_left sqdiv⟩)

/-- Every ordinary factor of an ordinary successor avoids the residue two modulo
three, for every possible binary exponent. -/
theorem clean_ordinary_successor {p r : ℕ} (hp : p.Prime) (pn : p ∣ n)
    (p2 : p ≠ 2) (p53 : p ≠ 53) (hr : r.Prime) (rd : r ∣ p+1)
    (r2 : r ≠ 2) (r53 : r ≠ 53) : r % 3 ≠ 2 := by
  intro rm
  have root : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have n2 := has_two h hp pn p2 p53 root
  have aPos := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mp n2
  have rn := ((Nat.coprime_primes hr Nat.prime_two).mpr r2).dvd_of_dvd_mul_left
    (rd.trans (ordinary_component h unique hp pn p2 p53))
  rcases Nat.even_or_odd (n.factorization 2) with he | ho
  · obtain ⟨q,hq,qd,q2,q53,qm⟩ := binary_supplies aPos he
    have bdiv := single_dvd h (Nat.prime_two.mem_primeFactors n2 h.2.ne')
    have qn := ((Nat.coprime_primes hq Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (qd.trans bdiv)
    have eq := ordinary_eq h unique hr rn r2 r53 rm hq qn q2 q53 qm
    subst q
    exact overlap h unique n2 hp pn p2 p53 hr r2 r53 qd rd
  · have bd : 3 ∣ 1+2^n.factorization 2 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow 1 2
    exact overlap h unique n2 hr rn r2 r53 (by decide : Nat.Prime 3) (by decide) (by decide)
      bd (by omega)

#print axioms binary_supplies
#print axioms clean_ordinary_successor

end BinaryReservation
