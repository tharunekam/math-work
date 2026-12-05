import Std

/-! A four-block certificate for five red points in every valid 73-cell interval. -/

namespace Green17FourBlocks

def rows : List (Nat × Nat) :=
  [(8, 4), (6, 4), (39, 2), (5, 2), (23, 3), (24, 3), (22, 3), (17, 2), (18, 2), (40, 2), (28, 1), (11, 1), (1, 4), (3, 4), (45, 1), (56, 1), (15, 1), (32, 1)]

def misses (a d x : Nat) : Bool :=
  decide (x < a ∨ a + 16*d < x ∨ x % d ≠ a % d)

def hasTriple (x y z w : Nat) : Bool :=
  decide (x+z = 2*y ∨ x+w = 2*y ∨ x+w = 2*z ∨ y+w = 2*z)

def good (x b c e : Nat) : Bool :=
  let y := 17 + b
  let z := 34 + c
  let w := 51 + e
  hasTriple x y z w ||
    rows.any (fun h => misses h.1 h.2 x && misses h.1 h.2 y &&
      misses h.1 h.2 z && misses h.1 h.2 w)

private def all17 (f : Nat → Bool) : Bool := (List.range 17).all f

private theorem all17_spec (f : Nat → Bool) (h : all17 f = true)
    (i : Fin 17) : f i.val = true :=
  (List.all_eq_true.mp h) i.val (List.mem_range.mpr i.isLt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table_ok :
    all17 (fun x => all17 (fun y => all17 (fun z => all17 (good x y z)))) = true := by
  decide +kernel

theorem certified (x y z w : Fin 17) : good x.val y.val z.val w.val = true :=
  all17_spec _ (all17_spec _ (all17_spec _ (all17_spec _ table_ok x) y) z) w

theorem rows_valid : ∀ q ∈ rows, 0 < q.2 ∧ q.1 + 16*q.2 < 73 := by
  decide +kernel

#print axioms certified
end Green17FourBlocks
