import SeedResidues

namespace PeriodicSeeds

open SeedResidues (squareMod squareMod_eq)

def value (k : Nat) := 53 ^ (2^k)
def pureAt (k : Nat) := (value k + 1) / 2
def tripleAt (k : Nat) := value k * (value k - 1) + 1

private theorem shift {m k l : Nat} (h : squareMod 53 m k = squareMod 53 m l) (j : Nat) :
    squareMod 53 m (k+j) = squareMod 53 m (l+j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (fun a => a*a % m) ih

private theorem iterate_cycle {m k d : Nat} (cycle : squareMod 53 m (k+d) = squareMod 53 m k)
    (s : Nat) : squareMod 53 m (k+d*s) = squareMod 53 m k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have idx : k+d*(s+1) = (k+d)+d*s := by rw [Nat.mul_succ]; omega
    rw [idx]
    exact (shift cycle (d*s)).trans ih

theorem pure_next_family (s : Nat) : 67 ∣ pureAt (8+10*s)+1 := by
  have cycle : squareMod 53 134 (8+10) = squareMod 53 134 8 := by decide +kernel
  have start : squareMod 53 134 8 = 131 := by decide +kernel
  have modval : value (8+10*s) % 134 = 131 := by
    unfold value
    exact (squareMod_eq 53 134 _).symm.trans ((iterate_cycle cycle s).trans start)
  unfold pureAt
  omega

theorem triple_next_family (s : Nat) : 1747 ∣ tripleAt (18+48*s)+1 := by
  have cycle : squareMod 53 1747 (18+48) = squareMod 53 1747 18 := by decide +kernel
  have start : squareMod 53 1747 18 = 1193 := by decide +kernel
  have modval : value (18+48*s) % 1747 = 1193 := by
    unfold value
    exact (squareMod_eq 53 1747 _).symm.trans ((iterate_cycle cycle s).trans start)
  have pred : (value (18+48*s) - 1) % 1747 = 1192 := by omega
  have prod : (value (18+48*s) * (value (18+48*s)-1)) % 1747 = 1745 := by
    rw [Nat.mul_mod, modval, pred]
  unfold tripleAt
  omega

/-- Both successor obstructions apply simultaneously on an infinite progression of levels. -/
theorem simultaneous (s : Nat) :
    67 ∣ pureAt (18+240*s)+1 ∧ 1747 ∣ tripleAt (18+240*s)+1 := by
  constructor
  · have idx : 18+240*s = 8+10*(1+24*s) := by omega
    rw [idx]
    exact pure_next_family _
  · have idx : 18+240*s = 18+48*(5*s) := by omega
    rw [idx]
    exact triple_next_family _

end PeriodicSeeds
