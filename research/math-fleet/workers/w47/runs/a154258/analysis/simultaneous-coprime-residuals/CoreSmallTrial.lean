module

prelude
public import CoreLeastDivisors
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

/-- Trial division through 34 suffices to identify a proposed least divisor of
every residual below 35², even when the proposed divisor is the residual itself. -/
abbrev SmallTrial (r q : Nat) := 1 < q ∧ q ∣ r ∧
  ∀ d : Fin 35, 1 < d.val → d.val ∣ r → q ≤ d.val

theorem smallTrial_identifies {r q : Nat} (pos : 1 < r) (small : r < 35*35)
    (trial : SmallTrial r q) : leastDivisor r = q := by
  obtain ⟨big,dvd,checked⟩ := trial
  obtain ⟨⟨factorBig,factorDvd⟩,least⟩ := leastDivisor_spec pos
  have upper := least q big dvd
  have qr := Nat.le_of_dvd (show 0 < r by omega) dvd
  apply Nat.le_antisymm upper
  rcases Classical.em (leastDivisor r < 35) with early | late
  · exact checked ⟨_,early⟩ factorBig factorDvd
  · obtain ⟨v,hv⟩ := factorDvd
    rcases Classical.em (v < 35) with smallv | largev
    · rcases Classical.em (1 < v) with vb | lone
      · have vdiv : v ∣ r := ⟨leastDivisor r, by rw [Nat.mul_comm]; exact hv⟩
        have qv := checked ⟨v,smallv⟩ vb vdiv
        have fv := least v vb vdiv
        omega
      · have veq : v=1 := by
          cases v with
          | zero => simp at hv; omega
          | succ v => omega
        simpa only [veq,Nat.mul_one] using (show q ≤ leastDivisor r*v from hv ▸ qr)
    · have large := Nat.mul_le_mul (show 35 ≤ leastDivisor r by omega) (show 35 ≤ v by omega)
      omega

abbrev HasDistinctLeast (k n B : Nat) :=
  ∃ w : Fin k → Nat, (∀ i, AllowedIn n B (w i)) ∧
    ∀ i j, leastDivisor (n-w i) = leastDivisor (n-w j) → i=j

abbrev FactorStamp := CandidateStamp × Nat

abbrev TrialRow (k n B : Nat) (s : Fin k → FactorStamp) :=
  (∀ i, 2 ≤ (s i).1.2.1 ∧ 2 ≤ (s i).1.2.2 ∧
    (fib (s i).1.2.1 % 2 = 1 ∨ fib (s i).1.2.2 % 2 = 1) ∧
    fib (s i).1.2.1 + fib (s i).1.2.2 ^ 2 = (s i).1.1 ∧ (s i).1.1 ≤ B ∧
    3 ≤ n-(s i).1.1 ∧ (n-(s i).1.1)%2 = 1 ∧ SmallTrial (n-(s i).1.1) (s i).2) ∧
  ∀ i j, (s i).2 = (s j).2 → i=j

theorem distinctLeast_of_trial {k n B : Nat} (small : n < 35*35)
    (s : Fin k → FactorStamp) (facts : TrialRow k n B s) : HasDistinctLeast k n B := by
  have valid (i) : AllowedIn n B (s i).1.1 ∧ leastDivisor (n-(s i).1.1) = (s i).2 := by
    obtain ⟨a,b,p,e,bd,sz,od,trial⟩ := facts.1 i
    exact ⟨⟨⟨_,_,a,b,p,e⟩,bd,sz,od⟩,smallTrial_identifies (by omega) (by omega) trial⟩
  refine ⟨fun i => (s i).1.1,fun i => (valid i).1,?_⟩
  intro i j eq
  exact facts.2 i j ((valid i).2.symm.trans (eq.trans (valid j).2))

theorem distinctLeast_of_avoid {n B : Nat} (a : AvoidsWithin 14 n B) :
    HasDistinctLeast 15 n B := by
  obtain ⟨w,good,diff⟩ := fifteen_least_divisors a
  exact ⟨w,fun i => (good i).1,diff⟩

#print axioms smallTrial_identifies
#print axioms distinctLeast_of_trial
end A154258.ResidueCertificate.Core
