module
prelude
public import GuardedWindowDigits

@[expose] public section
namespace Erdos41.GuardedTagClouds
open GuardedWindowDigits

theorem sum_two (r a b : Nat → Nat) (n : Nat) :
    value r (fun i => a i + b i) n = value r a n + value r b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, ih, Nat.mul_add]
    omega

/-- Distinct data at any position separates arbitrary single-site tag fillings. -/
theorem singles (r a b : Nat → Nat) (n k : Nat) (hk : k < n)
    (ha : ∀ i, i < n → a i < r i) (hb : ∀ i, i < n → b i < r i)
    (different : a k ≠ b k) : value r a n ≠ value r b n := by
  intro h
  exact different (equal_digits r a b n ha hb h k hk)

/-- Even the two-fold frequency clouds of different sites are disjoint,
when their data positions agree within a site and disagree across sites. -/
theorem doubled (r a a' b b' : Nat → Nat) (n k : Nat) (hk : k < n)
    (ha : ∀ i, i < n → a i+a' i < r i) (hb : ∀ i, i < n → b i+b' i < r i)
    (sameA : a k = a' k) (sameB : b k = b' k) (different : a k ≠ b k) :
    value r a n + value r a' n ≠ value r b n + value r b' n := by
  intro h
  have merged : value r (fun i => a i+a' i) n = value r (fun i => b i+b' i) n := by
    simpa only [sum_two] using h
  have atK := equal_digits r _ _ n ha hb merged k hk
  omega

/-- A displacement bounded at the earlier index cannot move this pair
past one another when the base values differ by more than the bound. -/
theorem ordered_past (g t : Nat → Nat) (i j u : Nat)
    (separate : g i + u < g j) (bounded : t i ≤ u) :
    g i + t i < g j + t j := by omega

end Erdos41.GuardedTagClouds
#print axioms Erdos41.GuardedTagClouds.singles
#print axioms Erdos41.GuardedTagClouds.doubled
#print axioms Erdos41.GuardedTagClouds.ordered_past
