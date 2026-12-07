module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.QuarticPairWindows

/-- The central window around the midpoint of the opposite-parameter involution. -/
def Central (p c x : Nat) : Prop :=
  100*x + 50*p ≤ 100*c+p ∧ 100*c ≤ 100*x+51*p

/-- The two disjoint parameter bands in units of one six-hundredth of the modulus. -/
def Band (p y : Nat) : Prop :=
  (100*p ≤ 600*y ∧ 600*y ≤ 110*p) ∨
  (294*p ≤ 600*y ∧ 600*y ≤ 306*p)

theorem early {p x : Nat} (large : 1000 ≤ p) (small : 100*x ≤ p) :
    p+x-5*p/6 < p ∧ Band p (p+x-5*p/6) := by
  constructor
  · omega
  · left
    omega

theorem central {p x : Nat} (large : 1000 ≤ p) (inside : Central p (5*p/6) x) :
    p+x-5*p/6 < p ∧ Band p (p+x-5*p/6) := by
  unfold Central at inside
  constructor
  · omega
  · right
    omega

theorem avoids_zero {p a b c : Nat} (positive : 0 < p)
    (ha : Band p a) (hb : Band p b) (hc : Band p c) :
    (a+b+c)%p ≠ 0 := by
  have ranges : (0 < a+b+c ∧ a+b+c < p) ∨ (p < a+b+c ∧ a+b+c < 2*p) := by
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> omega
  rcases ranges with h|h
  · rw [Nat.mod_eq_of_lt h.2]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ a+b+c), Nat.mod_eq_of_lt (by omega : a+b+c-p < p)]
    omega

/-- Every permitted odd displacement has a central pair with opposite residues. -/
theorem odd_pair {p d : Nat} (large : 1000 ≤ p) (oddp : p%2=1) (oddd : d%2=1)
    (small : 50*d ≤ p) : ∃ x z : Nat,
    Central p (5*p/6) x ∧ Central p (5*p/6) z ∧ x+d=z ∧
    (p+x-5*p/6)+(p+z-5*p/6)=p := by
  have ep : p=2*(p/2)+1 := by omega
  have ed : d=2*(d/2)+1 := by omega
  let x := 5*p/6-p/2-d/2-1
  refine ⟨x,x+d,?_,?_,rfl,?_⟩
  · unfold x Central
    omega
  · unfold x Central
    omega
  · unfold x
    omega

end Erdos41.QuarticPairWindows
#print axioms Erdos41.QuarticPairWindows.early
#print axioms Erdos41.QuarticPairWindows.central
#print axioms Erdos41.QuarticPairWindows.avoids_zero
#print axioms Erdos41.QuarticPairWindows.odd_pair
