import Unitary53OddPaths

/-! Uniform cofactor obstructions at every dyadic level for the repeated prime 53. -/

namespace Uniform53

private theorem coprime_of_congruent {x a m : ℕ} (h : x ≡ a [MOD m])
    (ha : a.Coprime m) : x.Coprime m := by
  change x.gcd m = 1
  rw [h.gcd_eq]
  exact ha

/-- At every dyadic level, primes providing a repeated factor 3 may be selected
with arbitrarily large odd multipliers coprime to any prescribed positive integer. -/
theorem exists_seed_progression (k M B : ℕ) (hM : 0 < M) :
    ∃ d q : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧ q.Prime ∧
      q = 2^(k+1)*d+1 ∧ q % 53 = 2 ∧ 9 ∣ q+1 := by
  classical
  let T := (insert 53 M.primeFactors).filter fun p => p ≠ 2 ∧ p ≠ 3
  let P := ∏ p ∈ T, p
  let L := 2^(k+1)
  let U := 2^(k+2)
  have hU : U = 2 * L := by
    change 2^(k+1+1) = 2 * 2^(k+1)
    rw [pow_succ, Nat.mul_comm]
  have Lpos : 0 < L := by dsimp [L]; positivity
  have params {p : ℕ} (hp : p ∈ T) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨hmem, h2, h3⟩ := Finset.mem_filter.mp hp
    refine ⟨?_, h2, h3⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · norm_num
    · exact Nat.prime_of_mem_primeFactors hmem
  have h2P : Nat.Coprime 2 P := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_two (params hp).1).mpr (Ne.symm (params hp).2.1)
  have h3P : Nat.Coprime 3 P := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (Nat.coprime_primes Nat.prime_three (params hp).1).mpr (Ne.symm (params hp).2.2)
  have Ppos : 0 < P := Finset.prod_pos fun p hp => (params hp).1.pos
  have h9P : Nat.Coprime 9 P := by simpa using h3P.pow_left 2
  have hUP : Nat.Coprime U (9*P) :=
    ((Nat.coprime_mul_iff_right).mpr ⟨by decide, h2P⟩ :
      Nat.Coprime 2 (9*P)).pow_left (k+2)
  obtain ⟨x, x9, xP⟩ := Nat.chineseRemainder h9P 8 2
  have hx : x.Coprime (9*P) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_congruent x9 (by decide), coprime_of_congruent xP h2P⟩
  have two_dvd : 2 ∣ L := by dsimp [L]; exact dvd_pow_self 2 (by omega)
  have hplus : L+1 ≡ 1 [MOD 2] := by
    simpa using two_dvd.modEq_zero_nat.add_right 1
  have hoddU : (L+1).Coprime U :=
    (coprime_of_congruent hplus (by decide)).pow_right (k+2)
  obtain ⟨a, aU, ax⟩ := Nat.chineseRemainder hUP (L+1) x
  have ha : a.Coprime (U*(9*P)) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_of_congruent aU hoddU, coprime_of_congruent ax hx⟩
  have Upos : 0 < U := by dsimp [U]; positivity
  have hmod : U*(9*P) ≠ 0 := by positivity
  obtain ⟨q, hqbound, hq, hqa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (L*(B+1)+1) hmod ha
  have qU : q ≡ L+1 [MOD U] :=
    (hqa.of_dvd (dvd_mul_right U (9*P))).trans aU
  have qx : q ≡ x [MOD 9*P] :=
    (hqa.of_dvd (dvd_mul_left (9*P) U)).trans ax
  have q9 : q ≡ 8 [MOD 9] := (qx.of_dvd (dvd_mul_right 9 P)).trans x9
  have qP : q ≡ 2 [MOD P] := (qx.of_dvd (dvd_mul_left P 9)).trans xP
  have hlarge : L+1 ≤ q := by
    have hb : L ≤ L*(B+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hlarge).mp qU.symm
  let d := 2*z+1
  have hform : q = L*d+1 := by
    calc q = (q-(L+1))+(L+1) := (Nat.sub_add_cancel hlarge).symm
         _ = L*d+1 := by rw [hz, hU]; dsimp [d]; ring
  have hbig : B < d := by
    by_contra! hsmall
    have hp := Nat.mul_le_mul_left L hsmall
    rw [Nat.mul_add, Nat.mul_one] at hqbound
    omega
  have hpP {p : ℕ} (hp : p ∈ T) : p ∣ P := Finset.dvd_prod_of_mem id hp
  have h53T : 53 ∈ T := by norm_num [T]
  have h53 := qP.of_dvd (hpP h53T)
  have qplus : 9 ∣ q+1 := Nat.modEq_zero_iff_dvd.mp
    ((q9.add_right 1).trans (by decide : 8+1 ≡ 0 [MOD 9]))
  refine ⟨d, q, hbig, ⟨z, rfl⟩, ?_, hq, hform, ?_, qplus⟩
  · apply Nat.coprime_of_dvd
    intro p pp pd pM
    by_cases h2 : p = 2
    · subst p
      dsimp [d] at pd
      omega
    have q2 : q ≡ 2 [MOD p] := by
      by_cases h3 : p = 3
      · subst p
        exact (q9.of_dvd (by decide : 3 ∣ 9)).trans (by decide)
      · apply qP.of_dvd
        apply hpP
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_insert_of_mem (pp.mem_primeFactors pM hM.ne'), h2, h3⟩
    have dvdLd : p ∣ L*d := dvd_mul_of_dvd_right pd _
    have q1 : q ≡ 1 [MOD p] := by
      rw [hform]
      simpa using dvdLd.modEq_zero_nat.add_right 1
    have impossible := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (q1.symm.trans q2)
    exact pp.not_dvd_one (by simpa using impossible)
  · exact h53

end Uniform53

namespace Level18Uniform

/-- A prime that is 2 modulo 53 sees 53 as a quadratic nonresidue.
Writing its half-exponent as 2^k d gives the indicated factor of a shifted power. -/
theorem reciprocity_seed {k d q : ℕ} (hq : q.Prime)
    (hshape : q = 2 ^ (k + 1) * d + 1) (hres : q % 53 = 2) :
    q ∣ 53 ^ (2 ^ k * d) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have hdouble : q = 2 * (2 ^ k * d) + 1 := by
    calc
      q = 2 ^ (k + 1) * d + 1 := hshape
      _ = 2 * (2 ^ k * d) + 1 := by rw [pow_succ]; ring
  have hodd : q ≠ 2 := by omega
  have hhalf : q / 2 = 2 ^ k * d := by omega
  have hresZ : (q : ℤ) % 53 = 2 := by exact_mod_cast hres
  have hsym : legendreSym q 53 = -1 := by
    calc
      legendreSym q 53 = legendreSym 53 (q : ℤ) :=
        legendreSym.quadratic_reciprocity_one_mod_four (p := 53) (q := q) (by decide) hodd
      _ = legendreSym 53 ((q : ℤ) % 53) := legendreSym.mod 53 q
      _ = legendreSym 53 2 := by rw [hresZ]
      _ = -1 := by
        rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
        decide
  have hpower : (53 : ZMod q) ^ (2 ^ k * d) = -1 := by
    simpa only [hsym, hhalf, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow q (53 : ℤ)).symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hpower, neg_add_cancel]

end Level18Uniform

/-!
For every dyadic valuation of the repeated-53 exponent, rule out odd
multiples of arbitrarily large divisors coprime to any given positive integer.
-/
namespace Uniform53

/-- An ordinary forced prime whose successor contains 3² rules out the exponent class. -/
theorem excludes_class {k d q : ℕ} (hq : q.Prime)
    (hqshape : q = 2 ^ (k + 1) * d + 1) (hq53 : q % 53 = 2)
    (h9 : 9 ∣ q + 1) {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) :
    n.factorization 53 % (2 * (2 ^ k * d)) ≠ 2 ^ k * d := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 9 ∣ 2 + 1) h9
  have hne : q ≠ 53 := by
    rintro rfl
    norm_num at hq53
  let vertices : List ℕ := [q, 3]
  have ordinary : ∀ p ∈ vertices, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
    intro p hp
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hq, hq2, hne⟩
    · exact ⟨by decide, by decide, by decide⟩
  apply Unitary53OddPaths.square_path hu uniq ordinary (q := q) (p := q) (r := 3) []
  · simp [vertices]
  · simp [vertices]
  · simp [UnitaryOrdinaryPaths.follows]
  · exact h9
  · exact Level18Uniform.reciprocity_seed hq hqshape hq53

/-- At every dyadic level, infinitely many cofactor divisibility classes escape any
fixed finite list of prime divisors while forcing another repeated odd prime. -/
theorem exists_coprime_obstruction (k M B : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
        ∀ u : ℕ, Odd u → n.factorization 53 ≠ 2 ^ k * d * u := by
  obtain ⟨d, q, hd, hodd, hcop, hq, shape, h53, h9⟩ := exists_seed_progression k M B hM
  refine ⟨d, hd, hodd, hcop, ?_⟩
  intro n hu uniq u ou he
  have hbad := excludes_class hq shape h53 h9 hu uniq
  apply hbad
  obtain ⟨j, hj⟩ := ou
  let m := 2 ^ k * d
  have hm : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  change n.factorization 53 % (2*m) = m
  rw [he, hj]
  change (m * _) % (2*m) = m
  have eqn : m * (2*j+1) = m + 2*m*j := by ring
  rw [eqn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end Uniform53

namespace Uniform53

private def ruledOut (k t : ℕ) : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 ≠ 2^k*t

/-- A full residue class of starting terms realizes a block of any chosen length. -/
private theorem block_progression (k a s : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) (length : ℕ) :
    ∃ C R : ℕ, 0 < C ∧ s ∣ C ∧ R ≡ a [MOD s] ∧
      ∀ x : ℕ, x ≡ R [MOD C] → ∀ i < length, ruledOut k (x+s*i) := by
  induction length with
  | zero =>
    exact ⟨s, a, hs, dvd_rfl, Nat.ModEq.rfl, by simp⟩
  | succ l ih =>
    obtain ⟨C, R, hC, hsC, hR, hblock⟩ := ih
    obtain ⟨d, hd, _, hcop, hbad⟩ := exists_coprime_obstruction k C 0 hC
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
    have huodd : Odd u := (Nat.odd_mul.mp (hu ▸ hodd)).2
    intro n hn unique equal
    apply hbad n hn unique u huodd
    rw [Nat.mul_assoc, ← hu]
    exact equal

/-- In every progression of odd positive integers, arbitrarily far out there are
arbitrarily long blocks of successive terms, none of which can be the odd part
of the 53-adic exponent at the specified dyadic level. -/
theorem arbitrary_progression_gaps (k a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) :
    ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      n.factorization 53 ≠ 2^k*(a+s*(j+i)) := by
  obtain ⟨C, R, hC, hsC, hR, hblock⟩ := block_progression k a s hs h2 ha length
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

end Uniform53
