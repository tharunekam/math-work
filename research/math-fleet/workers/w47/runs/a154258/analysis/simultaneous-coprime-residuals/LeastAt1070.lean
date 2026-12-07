module

prelude
public import CoreSmallTrial
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Core.Least1070

def factors : Array Nat := #[3,5,7,11,13,17,19,29,79,757,773,977,1061,1063]
def factor (i : Fin 14) := factors[i.val]!

private theorem finite : ∀ s : Fin 17, ∀ t : Fin 9,
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val + fib t.val^2
    3 ≤ 1070-h → (1070-h)%2=1 →
    ∃ j : Fin 14, SmallTrial (1070-h) (factor j) := by decide +kernel

private theorem fib_step (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1+(fibPair n).2
    omega

private theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)

/-- All positive odd residuals at 1070, with unrestricted Fibonacci indices. -/
theorem every_least {B h : Nat} (allowed : AllowedIn 1070 B h) :
    ∃ j : Fin 14, leastDivisor (1070-h) = factor j := by
  obtain ⟨⟨s,t,hs,ht,par,eq⟩,_,size,odd⟩ := allowed
  have sb : s < 17 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 17≤s by omega)
    change 1597 ≤ fib s at l
    omega
  have tb : t < 9 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 9≤t by omega)
    change 34 ≤ fib t at l
    have sq := Nat.mul_le_mul l l
    change 1156 ≤ fib t*fib t at sq
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at eq
    omega
  subst h
  obtain ⟨j,trial⟩ := finite ⟨s,sb⟩ ⟨t,tb⟩ hs ht par size odd
  exact ⟨j,smallTrial_identifies (by omega) (by omega) trial⟩

theorem no_fifteen (B : Nat) : ¬HasDistinctLeast 15 1070 B := by
  rintro ⟨w,allowed,different⟩
  have hits (i : Fin 15) := every_least (allowed i)
  let color (i : Fin 15) := Classical.choose (hits i)
  have eq (i : Fin 15) := Classical.choose_spec (hits i)
  have inj (i j : Fin 15) (same : color i=color j) : i=j := by
    apply different i j
    exact (eq i).trans ((congrArg factor same).trans (eq j).symm)
  have bound := fin_width color inj
  omega

#print axioms every_least
#print axioms no_fifteen
end A154258.ResidueCertificate.Core.Least1070
