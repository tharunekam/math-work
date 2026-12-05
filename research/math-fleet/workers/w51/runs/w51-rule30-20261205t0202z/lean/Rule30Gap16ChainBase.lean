import Rule30Gap16Packed
namespace W51.Gap16Packed.Chain

def cap : Nat := ((1 <<< 87867) <<< 1) - 1
def state0 : Nat := 1
theorem end0 : ticks cap 0 1=state0 := rfl

theorem append_ticks (m a b x : Nat) :
    ticks m (a+b) x = ticks m b (ticks m a x) := by
  induction a generalizing x with
  | zero => simp only [Nat.zero_add,ticks]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (advance m x)

end W51.Gap16Packed.Chain
