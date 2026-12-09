module
prelude
public import CanonicalR1
public import Registered2657Family
import Init.RCases
import Init.Omega

@[expose] public section

local notation "ℕ" => Nat
set_option maxHeartbeats 50000
set_option warn.classDefReducibility false
attribute [class] SetLike
attribute [local instance] Finset.instSetLike SetLike.instMembership Finset.instInsert Finset.instSingleton
noncomputable local instance :
    CoeFun (@Finsupp Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) (fun _ => Nat → Nat) :=
  let z := @MulZeroClass.toZero Nat Nat.instMulZeroClass
  ⟨@DFunLike.coe (@Finsupp Nat Nat z) Nat (fun _ => Nat) (@Finsupp.instFunLike Nat Nat z)⟩

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    2657 ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1
/-!
In the residual case 2657 ∣ ν₂(n)/2, the binary component excludes both
2657² and 2657·3761 as divisors of ν₂(n)/2. Its cofactor therefore contains
neither residual prime. Cofactor one already gives the explicit bound 5314.
The balance identity and its modulus-three divisor obstruction are due to the
authors of the upstream 2657/3761 reduction (open-math-agents PR #171403).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

/-- The two composite binary indices are impossible for every member of the
four-prime single-repetition family with binary exponent 2 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    padicValNat 2 n % 4 = 2 →
    (¬ 2657 ^ 2 ∣ padicValNat 2 n / 2) ∧ (¬ 2657 * 3761 ∣ padicValNat 2 n / 2)

/-- The remaining bound for a proper cofactor containing neither residual prime. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ∀ k : ℕ, padicValNat 2 n / 2 = 2657 * k →
    1 < k → ¬ 2657 ∣ k → ¬ 3761 ∣ k → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H1 := by
  exact Registered2657Family.reduce Erdos1052.IsUnitaryPerfect Nat.Prime
    (fun z => z ∈ ({23, 41, 53, 97} : Finset Nat))
    (fun n z => ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (fun n z => n.factorization z) (padicValNat 2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

#print axioms OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1.main
