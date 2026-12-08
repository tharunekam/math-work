import Mathlib

/-! An unbounded family indexed by two independent natural numbers. The first admissible
factor of (p+4)/5 has form a=16t+13. Writing d=(5a-1)/16, the second factor b satisfies
d ∣ b+1. This produces positive denominators even when a and b are both composite. -/

namespace SierpinskiBivariateFactor

def number (t s : ℕ) : ℕ :=
  (400*t^2+645*t+260)*s + (400*t^2+565*t+191)

def Solution (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0<x ∧ 0<y ∧ 0<z ∧ 5*x*y*z = p*(y*z+x*z+x*y)

theorem family (t s : ℕ) : Solution (number t s) := by
  let a := 16*t+13
  let d := 5*t+4
  let c := s+1
  let e := 80*t^2+125*t+49
  let h := e*s+(80*t^2+109*t+36)
  let p := number t s
  refine ⟨a*h*d*p,a*c*d,h*c*d,?_,?_,?_,?_⟩
  · dsimp [a,h,e,d,p,number]; positivity
  · dsimp [a,c,d]; positivity
  · dsimp [h,e,c,d]; positivity
  · dsimp [a,h,e,d,p,c,number]; ring

theorem of_factor_pair {p t b : ℕ}
    (hnum : p+4=5*(16*t+13)*b) (hdiv : 5*t+4 ∣ b+1) : Solution p := by
  obtain ⟨c,hc⟩ := hdiv
  cases c with
  | zero => simp at hc
  | succ s =>
    have scaled := congrArg (fun z : ℕ => 5*(16*t+13)*z) hc
    have eq : p=number t s := by
      dsimp [number]
      simp only [Nat.succ_eq_add_one] at scaled
      nlinarith only [scaled,hnum]
    rw [eq]
    exact family t s

end SierpinskiBivariateFactor
