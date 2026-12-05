import Std

/-! Sharp finite certificate for the length-39 window at the primorial 210. -/
namespace Fleet687.PooledOffsets

def ordinary : List Nat := [11, 13, 17, 19, 23, 29, 31, 37]
def tripled : List Nat := [33, 39]
def pooled : List Nat := ordinary ++ tripled

/-- The largest size of a *nonzero* row modulo p on a given list of sites. -/
def maxRow (p : Nat) (sites : List Nat) : Nat :=
  ((List.range p).drop 1).foldl
    (fun best r => max best (sites.countP fun t => t % p == r)) 0

def maxRows (sites : List Nat) : List Nat := [3, 5, 7].map (fun p => maxRow p sites)

theorem site_data : pooled.Nodup ∧ pooled.all (fun t => 1 ≤ t && t ≤ 39) = true := by
  decide

/-- The separate row bounds give zero in each component. Pooling guarantees one. -/
theorem individual_and_pooled_bounds :
    ordinary.length = (maxRows ordinary).sum ∧ tripled.length = (maxRows tripled).sum ∧
    maxRows pooled = [4, 3, 2] ∧ pooled.length = (maxRows pooled).sum + 1 := by
  decide

def survivors (c : Int) (sites : List Nat) : Nat :=
  sites.countP fun t => Int.gcd (c + (t : Int)) 210 == 1

private def testResidue (n : Nat) : Bool :=
  let c : Int := n
  if c % 2 = 0 ∧ c % 3 ≠ 0 ∧ c % 5 ≠ 0 ∧ c % 7 ≠ 0 then
    decide (2 ≤ survivors c pooled)
  else true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem period_certificate : (List.range 210).all testResidue = true := by
  decide

/-- Translating by an arbitrary whole number of periods preserves the count,
including for negative centres. -/
theorem reduce_centre (c : Int) (sites : List Nat) :
    survivors c sites = survivors (c % 210) sites := by
  have pointwise (t : Nat) :
      Int.gcd (c + (t : Int)) 210 = Int.gcd (c % 210 + (t : Int)) 210 := by
    have eqn : c + (t : Int) = (c % 210 + (t : Int)) + 210 * (c / 210) := by omega
    rw [eqn, Int.gcd_add_mul_left_left]
  simp only [survivors, pointwise]

/-- Among the ten distinct offsets in [1,39] at least two give units modulo 210
for every integer centre divisible by 2 and coprime to 3, 5 and 7. -/
theorem two_survivors (c : Int) (h2 : 2 ∣ c) (h3 : ¬ 3 ∣ c)
    (h5 : ¬ 5 ∣ c) (h7 : ¬ 7 ∣ c) : 2 ≤ survivors c pooled := by
  let n := (c % 210).toNat
  have hr : (n : Int) = c % 210 := by
    dsimp [n]
    omega
  have hn : n ∈ List.range 210 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp period_certificate n hn
  have good : (n : Int) % 2 = 0 ∧ (n : Int) % 3 ≠ 0 ∧
      (n : Int) % 5 ≠ 0 ∧ (n : Int) % 7 ≠ 0 := by omega
  simpa only [testResidue, good, if_true, decide_eq_true_eq, hr, ← reduce_centre c] using hc

/-- The sharp minimum is attained at this compatible centre. -/
theorem minimum_attained : (2 : Int) ∣ 122 ∧ ¬ (3 : Int) ∣ 122 ∧
    ¬ (5 : Int) ∣ 122 ∧ ¬ (7 : Int) ∣ 122 ∧ survivors 122 pooled = 2 := by
  decide

#print axioms site_data
#print axioms individual_and_pooled_bounds
#print axioms reduce_centre
#print axioms two_survivors
#print axioms minimum_attained

end Fleet687.PooledOffsets
