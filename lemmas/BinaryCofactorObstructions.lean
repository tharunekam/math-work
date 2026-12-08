import CoprimeCofactorObstructions

/-! The binary component when 53 is the unique repeated odd prime.
Earlier progressions for binary exponents in the sole-repeated-3 case appear in
the reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.
Here the excluded prime 53 and the valuation of the binary exponent specify a different case. -/
namespace BinaryCofactor53

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd single_dvd)

private theorem binary_seed {q d : ℕ} (prime : q.Prime) (shape : q = 4*d+1) (odd : Odd d) :
    q ∣ 2^(2*d)+1 := by
  letI : Fact q.Prime := ⟨prime⟩
  obtain ⟨j, hj⟩ := odd
  have q8 : q % 8 = 5 := by omega
  have symb : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [q8, show q%2=1 by omega]
  have half : q/2 = 2*d := by omega
  have powmod : (2 : ZMod q)^(2*d) = -1 := by
    simpa only [symb, half, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow q (2 : ℤ)).symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [powmod, neg_add_cancel]

/-- If a prime 4d+1 has a successor divisible by 9, the odd half of the
binary exponent cannot be divisible by d. The exceptional prime 53 is omitted. -/
theorem forbidden_binary_divisor {q d m n : ℕ} (prime : q.Prime) (shape : q = 4*d+1)
    (q53 : q ≠ 53) (nine : 9 ∣ q+1) (od : Odd d) (om : Odd m)
    (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n = 2*m) : ¬d ∣ m := by
  rintro ⟨u, hm⟩
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← hm])).2
  have mpos : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have factor : n.factorization 2 = (2*d)*u := by
    rw [Nat.factorization_def n Nat.prime_two, binary, hm, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hu.2.ne').mpr (by
    rw [Nat.factorization_def n Nat.prime_two, binary]
    omega)
  have component := single_dvd hu (mem_pf hu.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at component
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← factor] at lift
  have q2 : q ≠ 2 := by omega
  have qn : q ∣ n := odd_dvd ((Nat.coprime_primes prime Nat.prime_two).mpr q2)
    (((binary_seed prime shape od).trans lift).trans component)
  have qm := mem_pf hu.2.ne' prime qn
  have form := single_dvd hu qm
  rw [fac_one hu.2.ne' uniq qm q2 q53, pow_one, Nat.add_comm 1] at form
  have square : 3^2 ∣ n := odd_dvd (by decide : Nat.Coprime (3^2) 2) (nine.trans form)
  have contra := (uniq 3).mp ⟨by decide, by decide, square⟩
  omega

/-- An odd cofactor of the binary exponent avoids a new divisor coprime to
any prescribed positive integer. -/
theorem fresh_binary_divisor (M B : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) →
        padicValNat 2 n = 2*m → Odd m → ¬d ∣ m := by
  obtain ⟨d, q, db, od, cop, pq, shape, res, nine⟩ :=
    Uniform53.exists_seed_progression 1 M B hM
  refine ⟨d, db, od, cop, ?_⟩
  intro n m hu uniq hbin om
  have q53 : q ≠ 53 := by rintro rfl; norm_num at res
  exact forbidden_binary_divisor pq (by simpa using shape) q53 nine od om hu uniq hbin

/-- Six explicit prime divisors excluded from the odd half of the binary exponent. -/
theorem explicit_binary_divisors {n m : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (hbin : padicValNat 2 n = 2*m) (om : Odd m) :
    ∀ d ∈ ([67,139,193,373,409,499] : List ℕ), ¬d ∣ m := by
  intro d mem
  have cert : Nat.Prime (4*d+1) ∧ 4*d+1 ≠ 53 ∧ 9 ∣ (4*d+1)+1 ∧ Odd d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact forbidden_binary_divisor cert.1 rfl cert.2.1 cert.2.2.1 cert.2.2.2 om hu uniq hbin

private def ruledOut (t : ℕ) : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    padicValNat 2 n ≠ 2*t

/-- A full residue class of starting terms realizes a block of any chosen length. -/
private theorem block_progression (a s : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) (length : ℕ) :
    ∃ C R : ℕ, 0 < C ∧ s ∣ C ∧ R ≡ a [MOD s] ∧
      ∀ x : ℕ, x ≡ R [MOD C] → ∀ i < length, ruledOut (x+s*i) := by
  induction length with
  | zero =>
    exact ⟨s, a, hs, dvd_rfl, Nat.ModEq.rfl, by simp⟩
  | succ l ih =>
    obtain ⟨C, R, hC, hsC, hR, hblock⟩ := ih
    obtain ⟨d, hd, _, hcop, hbad⟩ := fresh_binary_divisor C 0 hC
    let shift := s*l
    obtain ⟨S, hSC, hSd⟩ := Nat.chineseRemainder hcop.symm R ((d-1)*shift)
    refine ⟨C*d, S, Nat.mul_pos hC hd, hsC.trans (dvd_mul_right C d),
      (hSC.of_dvd hsC).trans hR, ?_⟩
    intro x hx i hi
    have hxC : x ≡ R [MOD C] :=
      (hx.of_dvd (dvd_mul_right C d)).trans hSC
    by_cases earlier : i < l
    · exact hblock x hxC i earlier
    have heq : i = l := by omega
    subst i
    have hxd : x ≡ (d-1)*shift [MOD d] :=
      (hx.of_dvd (dvd_mul_left d C)).trans hSd
    have he : (d-1)*shift+shift = d*shift := by
      calc (d-1)*shift+shift = ((d-1)+1)*shift := by ring
           _ = d*shift := by rw [Nat.sub_add_cancel hd]
    have hdiv : d ∣ x+shift := by
      apply Nat.modEq_zero_iff_dvd.mp
      have hsft := hxd.add_right shift
      rw [he] at hsft
      exact hsft.trans (dvd_mul_right d shift).modEq_zero_nat
    obtain ⟨u, hu⟩ := hdiv
    have hxodd : x+shift ≡ a [MOD 2] := by
      have hxa := ((hxC.of_dvd hsC).trans hR).of_dvd h2
      have hsh : 2 ∣ shift := h2.trans (dvd_mul_right s l)
      simpa using hxa.add hsh.modEq_zero_nat
    have hodd : Odd (x+shift) := Nat.odd_iff.mpr
      ((show (x+shift)%2 = a%2 from hxodd).trans (Nat.odd_iff.mp ha))
    intro n hn unique equal
    exact hbad n (x+shift) hn unique equal hodd ⟨u, hu⟩

/-- In every progression of odd positive integers, arbitrarily far out there are
arbitrarily long blocks of successive terms, none of which can be the odd half
of the binary exponent when 53 is the unique repeated odd prime. -/
theorem arbitrary_binary_gaps (a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) :
    ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := by
  obtain ⟨C, R, hC, hsC, hR, hblock⟩ := block_progression a s hs h2 ha length
  let T := a+s*B+1
  let x := R+T*C
  have hxC : x ≡ R [MOD C] := Nat.add_mul_modulus_modEq_iff.mpr Nat.ModEq.rfl
  have hxa : x ≡ a [MOD s] := (hxC.of_dvd hsC).trans hR
  have hfar : a+s*B < x := by
    have lower : T ≤ T*C := by simpa using (Nat.mul_le_mul_left T hC)
    change a+s*B < R+(a+s*B+1)*C
    change a+s*B+1 ≤ (a+s*B+1)*C at lower
    omega
  have hax : a ≤ x := by omega
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hax).mp hxa.symm
  have shape : x = a+s*j := by omega
  have hlarge : B < j := by
    by_contra! hsmall
    have := Nat.mul_le_mul_left s hsmall
    omega
  refine ⟨j, hlarge, ?_⟩
  intro i hi n hn uniq
  have impossible := hblock x hxC i hi n hn uniq
  simpa only [shape, Nat.mul_add, Nat.add_assoc] using impossible

end BinaryCofactor53
