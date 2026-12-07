module
prelude
public import Init.Omega
public import Init.Data.Bool
public import Init.Data.Int.Pow
public import Init.Data.Nat.Lemmas
public import Init.ByCases
@[expose] public section
namespace PrimeTrial
def block (p start : Nat) : Nat → Bool
  | 0 => p%start != 0
  | k+1 => block p start k && block p (start+2^k) k
theorem sound {p : Nat} (k start d : Nat) (ok : block p start k=true)
    (low : start ≤ d) (high : d < start+2^k) : p%d ≠ 0 := by
  induction k generalizing start with
  | zero =>
    have eq : d = start := by
      simp only [Nat.pow_zero] at high
      omega
    subst d
    simpa only [block,bne_iff_ne] using ok
  | succ k ih =>
    have lr := Bool.and_eq_true_iff.mp ok
    by_cases h : d < start+2^k
    · exact ih start lr.1 low h
    · apply ih (start+2^k) lr.2 (by omega)
      rw [Nat.pow_succ] at high
      omega
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
/-- Trial division below a square bound rules out any nontrivial factorization. -/
theorem irreducible_of_trial {p limit : Nat} (low : 1<p) (bound : p < limit*limit)
    (trial : ∀ d, 2 ≤ d → d < limit → p%d ≠ 0) (a b : Nat) (h : a*b=p) :
    a=1 ∨ b=1 := by
  by_cases az : a=0
  · rw [az, Nat.zero_mul] at h
    omega
  by_cases bz : b=0
  · rw [bz, Nat.mul_zero] at h
    omega
  by_cases one : a=1
  · exact Or.inl one
  by_cases other : b=1
  · exact Or.inr other
  by_cases aSmall : a<limit
  · exact False.elim ((trial a (by omega) aSmall) (by rw [←h]; exact Nat.mul_mod_right a b))
  by_cases bSmall : b<limit
  · exact False.elim ((trial b (by omega) bSmall) (by rw [←h]; exact Nat.mul_mod_left a b))
  have bounds := Nat.mul_le_mul (show limit≤a by omega) (show limit≤b by omega)
  omega
#print axioms sound
#print axioms irreducible_of_trial
end PrimeTrial
