import BicliqueCover

namespace Erdos142Interval90.BicliqueTree

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.BicliqueCover

inductive Tree where
  | leaf
  | left (i : Nat) (yes no : Tree)
  | right (j : Nat) (yes no : Tree)

def flip (m i : Nat) : Nat := m ^^^ (2^i)

private theorem drop_when_false {s : Nat → Bool} {w m i : Nat} (covered : Contained w m s)
    (absent : s i = false) : Contained w (flip m i) s := by
  intro j small chosen
  by_cases same : i=j
  · subst j; simp [absent] at chosen
  · have old := covered j small chosen
    simp [flip, Nat.testBit_xor, same, old]

private theorem intersect {s : Nat → Bool} {w m n : Nat} (a : Contained w m s)
    (b : Contained w n s) : Contained w (m &&& n) s := by
  intro j inside selected
  simp [Nat.testBit_and, a j inside selected, b j inside selected]

/-- The two matrices contain exactly the same relation viewed from opposite sides. -/
def transpose (w : Nat) (neighbors : Nat → Nat) (j : Nat) : Nat :=
  mask (fun i => (neighbors i).testBit j) 0 w

def check (w z : Nat) (nl nr : Nat → Nat) (terminal : Nat → Nat → Bool) : Tree → Nat → Nat → Bool
  | .leaf, x, y => terminal x y
  | .left i yes no, x, y =>
      decide (i<w) && (check w z nl nr terminal yes x (y &&& nl i) &&
        check w z nl nr terminal no (flip x i) y)
  | .right j yes no, x, y =>
      decide (j<z) && (check w z nl nr terminal yes (x &&& nr j) y &&
        check w z nl nr terminal no x (flip y j))

/-- Each split distinguishes occupancy of one coordinate and restricts the opposite allowed mask when it is present. -/
theorem sound {w z : Nat} {nl nr : Nat → Nat} {terminal : Nat → Nat → Bool}
    {left right : Nat → Bool} {goal : Prop}
    (lmat : ∀ i, i<w → left i = true → Contained z (nl i) right)
    (rmat : ∀ j, j<z → right j = true → Contained w (nr j) left)
    (leaf : ∀ x y, terminal x y = true → Contained w x left → Contained z y right → goal)
    (tree : Tree) (x y : Nat) (hx : Contained w x left) (hy : Contained z y right)
    (ok : check w z nl nr terminal tree x y = true) : goal := by
  induction tree generalizing x y with
  | leaf => exact leaf x y ok hx hy
  | left i yes no ihYes ihNo =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases picked : left i with
    | false => exact ihNo _ _ (drop_when_false hx picked) hy ok.2.2
    | true => exact ihYes _ _ hx (intersect hy (lmat i ok.1 picked)) ok.2.1
  | right j yes no ihYes ihNo =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases picked : right j with
    | false => exact ihNo _ _ hx (drop_when_false hy picked) ok.2.2
    | true => exact ihYes _ _ (intersect hx (rmat j ok.1 picked)) hy ok.2.1

/-- Sound quarter capacities turn a successful numerical tree into a bound on both selected populations. -/
theorem cap_bound {w z bound : Nat} {nl : Nat → Nat} {left right : Nat → Bool}
    (compatible : ∀ i, i<w → ∀ j, j<z → left i = true → right j = true → (nl i).testBit j = true)
    {capL capR : Nat → Nat} (sL : SoundCaps w capL) (sR : SoundCaps z capR)
    (fl : Free left w) (fr : Free right z) (tree : Tree) (x y : Nat)
    (hx : Contained w x left) (hy : Contained z y right)
    (ok : check w z nl (transpose w nl) (fun a b => decide (capL a + capR b ≤ bound)) tree x y = true) :
    count left 0 w + count right 0 z ≤ bound := by
  apply sound (fun i hi l j hj r => compatible i hi j hj l r) _ _ tree x y hx hy ok
  · intro j hj r i hi l
    unfold transpose
    rw [mask_testBit _ 0 w i hi, Nat.zero_add]
    exact compatible i hi j hj l r
  · intro a b term leftIn rightIn
    exact Nat.le_trans (Nat.add_le_add (sL a left fl leftIn) (sR b right fr rightIn)) (of_decide_eq_true term)

#print axioms sound
#print axioms cap_bound

end Erdos142Interval90.BicliqueTree
