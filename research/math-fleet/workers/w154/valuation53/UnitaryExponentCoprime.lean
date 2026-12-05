import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import Unitary53Seed23

/-! Divisibility restrictions on the exponents supplying a squarefree odd factor
of the unitary divisor sum. The prime-square argument uses Fermat and Mathlib's
lifting-the-exponent theorem. -/
namespace UnitaryExponentCoprime

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd)

private theorem not_both {p x : ℕ} (h : p.Prime) (succ : p ∣ x + 1) : ¬p ∣ x := by
  intro dv
  have one := Nat.dvd_sub succ dv
  exact h.not_dvd_one (by simpa using one)

/-- Any common odd prime of an exponent and its plus-one power occurs at least twice. -/
theorem common_prime_square {b e p : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (divExp : p ∣ e) (divPower : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨z, rfl⟩ := divExp
  rw [Nat.mul_comm p z, pow_mul] at divPower ⊢
  let x := b^z
  change p ∣ x^p+1 at divPower
  change p^2 ∣ x^p+1
  have first : p ∣ x+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hv := (ZMod.natCast_eq_zero_iff (x^p+1) p).mpr divPower
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.pow_card] using hv
  have lift := padicValNat.pow_add_pow (x := x) (y := 1) (prime.odd_of_ne_two odd)
      first (not_both prime first) (prime.odd_of_ne_two odd)
  simp only [one_pow] at lift
  have vx := (prime.dvd_iff_one_le_factorization (show x+1 ≠ 0 by omega)).mp first
  have vp := (prime.dvd_iff_one_le_factorization prime.ne_zero).mp (dvd_refl p)
  rw [Nat.factorization_def _ prime] at vx vp
  apply (prime.pow_dvd_iff_le_factorization (show x^p+1 ≠ 0 by omega)).mpr
  rw [Nat.factorization_def _ prime]
  omega

/-- If no odd square divides the plus-one power, its odd half is coprime to the exponent. -/
theorem exponent_coprime {b e : ℕ} (modFour : b % 4 = 1)
    (squarefree : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ b^e+1) :
    Nat.Coprime e ((b^e+1)/2) := by
  have bmod : b ≡ 1 [MOD 4] := modFour
  have power := bmod.pow e
  simp only [one_pow] at power
  change b^e % 4 = 1 at power
  apply Nat.coprime_of_dvd
  intro p prime pe pd
  have p2 : p ≠ 2 := by
    intro h
    subst p
    omega
  have half : (b^e+1)/2 ∣ b^e+1 := ⟨2, by omega⟩
  exact squarefree p prime p2 (common_prime_square prime p2 pe (pd.trans half))

/-- An odd cofactor is coprime to every earlier plus-one factor in its product. -/
theorem cofactor_coprime {b a t : ℕ} (modFour : b % 4 = 1) (odd : Odd t)
    (squarefree : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ b^(a*t)+1) :
    Nat.Coprime t ((b^a+1)/2) := by
  have hfour : b ≡ 1 [MOD 4] := modFour
  have m := hfour.pow a
  simp only [one_pow] at m
  change b^a % 4 = 1 at m
  have half : (b^a+1)/2 ∣ b^a+1 := ⟨2, by omega⟩
  have old := Odd.nat_add_dvd_pow_add_pow (b^a) 1 odd
  rw [one_pow, ← pow_mul] at old
  apply Nat.coprime_of_dvd
  intro p prime pt seed
  have p2 : p ≠ 2 := by
    intro h
    subst p
    omega
  exact squarefree p prime p2 (common_prime_square prime p2 (pt.trans (show t ∣ a*t from ⟨a, Nat.mul_comm a t⟩))
    ((seed.trans half).trans old))

private theorem outside_base {b e : ℕ} (prime : b.Prime) (pos : e ≠ 0) : ¬b ∣ b^e+1 := by
  exact fun h => not_both prime h (dvd_pow_self b pos)

/-- All odd primes occur at most once in the full plus-one component of 53. -/
theorem primary_component_squarefree {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ 53^(n.factorization 53)+1 := by
  have pp : Nat.Prime 53 := by decide
  have sq := ((unique 53).mpr rfl).2.2
  have bdiv := (dvd_pow_self 53 two_ne_zero).trans sq
  have epos := (pp.pow_dvd_iff_le_factorization hyp.2.ne').mp sq
  have supplier := single_dvd hyp (mem_pf hyp.2.ne' pp bdiv)
  rw [Nat.add_comm 1] at supplier
  intro p prime p2 square
  have force := odd_dvd (((Nat.coprime_primes prime Nat.prime_two).mpr p2).pow_left 2)
      (square.trans supplier)
  have eq := (unique p).mp ⟨prime, p2, force⟩
  subst p
  exact outside_base pp (by omega) ((dvd_pow_self 53 two_ne_zero).trans square)

/-- Every normalized cofactor is coprime to the complete odd seed even without factoring it. -/
theorem primary_cofactor {n a t : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (level : n.factorization 53 = a*t) (odd : Odd t) :
    Nat.Coprime t ((53^a+1)/2) := by
  apply cofactor_coprime (by decide : 53 % 4 = 1) odd
  rw [← level]
  exact primary_component_squarefree hyp unique

/-- The full exponent is coprime to the odd part of its own unitary factor. -/
theorem primary_exponent {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    Nat.Coprime (n.factorization 53) ((53^(n.factorization 53)+1)/2) :=
  exponent_coprime (by decide) (primary_component_squarefree hyp unique)

private theorem second_avoids_53 {f : ℕ} (four : 4 ∣ f) : ¬53 ∣ 970157363036161^f+1 := by
  obtain ⟨z, rfl⟩ := four
  intro divisor
  have zero := (ZMod.natCast_eq_zero_iff (970157363036161^(4*z)+1) 53).mpr divisor
  push_cast at zero
  have neg : (970157363036161 : ZMod 53)^(4*z) = -1 := by linear_combination zero
  have order : (970157363036161 : ZMod 53)^52 = 1 := by decide +kernel
  have impossible : (1 : ZMod 53) = -1 := by
    calc 1 = ((970157363036161 : ZMod 53)^52)^z := by rw [order, one_pow]
         _ = ((970157363036161 : ZMod 53)^(4*z))^13 := by
           rw [← pow_mul, ← pow_mul]
           congr 1
           omega
         _ = -1 := by
           rw [neg]
           decide +kernel
  exact (by decide : (1 : ZMod 53) ≠ -1) impossible

/-- Once four divides the second exponent, its plus-one component has a squarefree odd part. -/
theorem secondary_component_squarefree {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161)
    (four : 4 ∣ n.factorization 970157363036161) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p^2 ∣ 970157363036161^(n.factorization 970157363036161)+1 := by
  have qp := Unitary53Level23.seed_prime
  have pos : 0 < n.factorization 970157363036161 :=
    (qp.dvd_iff_one_le_factorization hyp.2.ne').mp qn
  have supplier := single_dvd hyp (mem_pf hyp.2.ne' qp qn)
  rw [Nat.add_comm 1] at supplier
  intro p prime p2 square
  have forced := odd_dvd (((Nat.coprime_primes prime Nat.prime_two).mpr p2).pow_left 2)
      (square.trans supplier)
  have pf := (dvd_pow_self p two_ne_zero).trans square
  rcases cover p prime p2 forced with eq | eq
  · subst p
    exact second_avoids_53 four pf
  · subst p
    exact outside_base (e := n.factorization 970157363036161) qp pos.ne' pf

/-- Every secondary exponent divisible by four is coprime to its odd unitary component. -/
theorem secondary_exponent {n : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161)
    (four : 4 ∣ n.factorization 970157363036161) :
    Nat.Coprime (n.factorization 970157363036161)
      ((970157363036161^(n.factorization 970157363036161)+1)/2) :=
  exponent_coprime (by decide) (secondary_component_squarefree hyp qn cover four)

/-- At the first unresolved secondary level, the 1,919-digit odd part constrains all multipliers. -/
theorem secondary_level_seven {n t : ℕ} (hyp : Erdos1052.IsUnitaryPerfect n)
    (qn : 970157363036161 ∣ n)
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161)
    (level : n.factorization 970157363036161 = 128*t) (odd : Odd t) :
    Nat.Coprime t ((970157363036161^128+1)/2) := by
  have four : 4 ∣ n.factorization 970157363036161 := ⟨32*t, by rw [level]; ring⟩
  apply cofactor_coprime (by decide : 970157363036161 % 4 = 1) odd
  rw [← level]
  exact secondary_component_squarefree hyp qn cover four

end UnitaryExponentCoprime
