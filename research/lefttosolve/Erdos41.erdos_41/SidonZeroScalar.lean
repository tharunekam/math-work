module
prelude
public import Init.Grind
public import Init.Data.Int.OfNat
public import Init.GrindInstances.Ring.Nat
public import Init.Omega

@[expose] public section
namespace Erdos41.SidonZeroScalar

def annuli (u : Nat) := 4096*u^2
def blocks (u : Nat) := 1024*u^2
def ratio (u : Nat) := 2^42*u^7

/-- Cross-multiplied all-u energy and spacing budgets of the geometric sieve. -/
theorem constants (u : Nat) :
    32*u*(2^14*u*blocks u*(2*u*annuli u))=ratio u ∧
    (2^19*u^3)*(1024*u*(2*u*annuli u))=ratio u ∧
    (32*u)^2=blocks u := by
  unfold annuli blocks ratio
  constructor
  · grind
  constructor <;> grind

/-- The last selected index stays in its interval, with uniform integer spacing. -/
theorem spacing (B K : Nat) (hk : 0<K) (hb : 2*K+2≤B) :
    B ≤ 2*(K*((B-1)/K)) := by
  have divmod := Nat.div_add_mod (B-1) K
  have rem := Nat.mod_lt (B-1) hk
  have step : 1 ≤ (B-1)/K := by
    rcases Nat.eq_zero_or_pos ((B-1)/K) with h|h
    · simp only [h,Nat.mul_zero] at divmod
      omega
    · omega
  have large := Nat.mul_le_mul_left K step
  simp only [Nat.mul_one] at large
  omega

end Erdos41.SidonZeroScalar
#print axioms Erdos41.SidonZeroScalar.constants
#print axioms Erdos41.SidonZeroScalar.spacing

