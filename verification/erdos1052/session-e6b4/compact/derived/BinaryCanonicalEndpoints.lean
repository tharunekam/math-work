module
prelude
public import BinaryForbiddenFromLevel
public import BaseTwoSeed
public import PrimeSeedCovering
public import CofactorResidueLift

@[expose] public section
namespace BinaryCofactor53

theorem forbidden_binary_divisor {q d m n : ℕ} (prime : q.Prime) (shape : q = 4*d+1)
    (q53 : q ≠ 53) (nine : 9 ∣ q+1) (od : Odd d) (om : Odd m)
    (hu : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (binary : padicValNat 2 n = 2*m) : ¬d ∣ m := by
  have q2 : q≠2 := by
    intro eq
    have impossible : 9∣2+1 := by
      simpa only [eq] using nine
    exact (by decide : ¬ 9∣2+1) impossible
  exact forbidden_from_binary_seed prime q2 q53 nine (quadratic_character_binary_seed prime shape od)
    om hu uniq binary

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
  have q53 : q ≠ 53 := by rintro rfl; contradiction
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

theorem arbitrary_binary_gaps (a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) :
    ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := by
  obtain ⟨j,jb,all⟩ := Uniform53.arbitrary_prime_seed_blocks 1 a s length B 0 hs
  refine ⟨j,jb,?_⟩
  intro i hi n hu uniq hb
  obtain ⟨d,q,_,od,qp,shape,r53,nine,dvd⟩ := all i hi
  have ne53 : q≠53 := by
    intro eq
    have impossible : 53%53=2 := by
      simpa only [eq] using r53
    exact (by decide : 53%53≠2) impossible
  have om : Odd (a+s*(j+i)) := by
    apply Nat.odd_iff.mpr
    exact CofactorResidueLift.odd_affine (Nat.odd_iff.mp ha) h2
  exact forbidden_binary_divisor qp shape ne53 nine od om hu uniq hb dvd
end BinaryCofactor53
