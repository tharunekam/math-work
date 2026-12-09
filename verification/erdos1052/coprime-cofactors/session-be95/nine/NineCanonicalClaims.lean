module
prelude
import CanonicalUniformNamed
import CanonicalBinaryExplicit
import CanonicalMathlibOddDeep
example {k d q : Nat} (hq : q.Prime)
    (shape : q=2^(k+1)*d+1) (r53 : q%53=2) (nine : 9∣q+1)
    {n : Nat} (hu : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) :
    (@DFunLike.coe (@Finsupp Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) Nat (fun _ => Nat) (@Finsupp.instFunLike Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) (Nat.factorization n) 53) % (2*(2^k*d)) ≠ 2^k*d :=
  Uniform53.excludes_class hq shape r53 nine hu unique

example (k M B : Nat) (hM : 0<M) :
    ∃ d : Nat, B<d ∧ (@Odd Nat Nat.instSemiring d) ∧ d.Coprime M ∧
      ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) →
        ∀ u : Nat, (@Odd Nat Nat.instSemiring u) → (@DFunLike.coe (@Finsupp Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) Nat (fun _ => Nat) (@Finsupp.instFunLike Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) (Nat.factorization n) 53) ≠ 2^k*d*u :=
  Uniform53.exists_coprime_obstruction k M B hM

example (k a s length B : Nat) (hs : 0<s)
    (h2 : 2∣s) (ha : (@Odd Nat Nat.instSemiring a)) :
    ∃ j : Nat, B<j ∧ ∀ i : Nat, i<length → ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=53) →
      (@DFunLike.coe (@Finsupp Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) Nat (fun _ => Nat) (@Finsupp.instFunLike Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) (Nat.factorization n) 53) ≠ 2^k*(a+s*(j+i)) :=
  Uniform53.arbitrary_progression_gaps k a s length B hs h2 ha

example (k M B : Nat) (hM : 0<M) :
    ∃ d q : Nat, B<d ∧ @Odd Nat Nat.instSemiring d ∧ Nat.Coprime d M ∧ q.Prime ∧
      q=2^(k+1)*d+1 ∧ q%53=2 ∧ 9∣q+1 :=
  Uniform53.exists_seed_progression k M B hM

example {k d q : Nat} (hq : q.Prime) (shape : q=2^(k+1)*d+1) (res : q%53=2) :
    q∣53^(2^k*d)+1 := Level18Uniform.reciprocity_seed hq shape res

example : ∀ {q d m n : Nat} (_prime : q.Prime) (_shape : q = 4*d+1)
    (_q53 : q ≠ 53) (_nine : 9 ∣ q+1) (_od : (@Odd Nat Nat.instSemiring d)) (_om : (@Odd Nat Nat.instSemiring m))
    (_hu : Erdos1052.IsUnitaryPerfect n)
    (_uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (_binary : padicValNat 2 n = 2*m), ¬d ∣ m := @BinaryCofactor53.forbidden_binary_divisor

example : ∀ (M B : Nat) (_hM : 0 < M), ∃ d : Nat, B < d ∧ (@Odd Nat Nat.instSemiring d) ∧ Nat.Coprime d M ∧
      ∀ n m : Nat, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) →
        padicValNat 2 n = 2*m → (@Odd Nat Nat.instSemiring m) → ¬d ∣ m := @BinaryCofactor53.fresh_binary_divisor

example : ∀ {n m : Nat} (_hu : Erdos1052.IsUnitaryPerfect n)
    (_uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (_hbin : padicValNat 2 n = 2*m) (_om : (@Odd Nat Nat.instSemiring m)), ∀ d ∈ ([67,139,193,373,409,499] : List Nat), ¬d ∣ m := @BinaryCofactor53.explicit_binary_divisors

example : ∀ (a s length B : Nat) (_hs : 0 < s)
    (_h2 : 2 ∣ s) (_ha : (@Odd Nat Nat.instSemiring a)), ∃ j : Nat, B < j ∧ ∀ i < length, ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := @BinaryCofactor53.arbitrary_binary_gaps

#print axioms Uniform53.exists_seed_progression
#print axioms Level18Uniform.reciprocity_seed
#print axioms Uniform53.excludes_class
#print axioms Uniform53.exists_coprime_obstruction
#print axioms Uniform53.arbitrary_progression_gaps
#print axioms BinaryCofactor53.forbidden_binary_divisor
#print axioms BinaryCofactor53.fresh_binary_divisor
#print axioms BinaryCofactor53.explicit_binary_divisors
#print axioms BinaryCofactor53.arbitrary_binary_gaps
