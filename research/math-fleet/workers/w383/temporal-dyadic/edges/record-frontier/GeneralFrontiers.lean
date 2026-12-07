prelude
import GeneralDynamics
import FrontierDebt

namespace Rule30GeneralFrontiers

def threshold : Nat → Nat
  | 0 => 2
  | n+1 => threshold n+2^(threshold n-1)

private theorem size (n : Nat) : 2+n≤threshold n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p:=Nat.two_pow_pos (threshold n-1)
    rw [threshold]
    omega

/-- Simultaneously for every initial row with defined dyadic first records, the
pointwise minimum is bounded below by 2s−n throughout the n-th exponential threshold. -/
theorem universal (R : Nat → Nat → Bool) (rule : Dynamics R) (a : Nat → Nat)
    (h : Records R a) (n s : Nat) (lo : 1≤s) (hi : s<threshold n) :
    2*s≤a s+n := by
  induction n generalizing s with
  | zero =>
    change s<2 at hi
    have eq:s=1:=by omega
    have pos : 0<a 0 := by
      by_cases zero : a 0=0
      · have fail:=h.differs 0
        rw [zero,rule.edge,rule.edge] at fail
        exact False.elim (fail rfl)
      · omega
    have inc:=increasing rule h 0
    rw [eq]
    omega
  | succ n ih =>
    exact Rule30FrontierDebt.extend a (increasing rule h) (after_unit rule h)
      1 (threshold n) 0 n (by have z:=size n; omega)
      (fun k l hk=>by simpa using ih k l hk) s lo hi

end Rule30GeneralFrontiers
#print axioms Rule30GeneralFrontiers.universal
