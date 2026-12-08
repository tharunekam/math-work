import SingleStarPrefix

namespace Erdos132.SingleStarPrefix
open Erdos132.SixRootMasks (names maskAllows)
open Erdos132.ReflectedPattern (digit)

def oldFour (n word : Nat) (pins : List Nat) : List Nat :=
  (List.range 4).flatMap fun i => ((List.range 4).filter fun j => decide (i<j)).map
    fun j => digit n word (pins[i]?.getD 0) (pins[j]?.getD 0)

def chartKey (observed : List Nat) : Nat × Nat :=
  let a := names [] observed
  (base5 (a.take 6),base5 (a.drop 6))

def modelKey (word : Nat) (p : List Nat) : Nat × Nat :=
  chartKey (oldFour 5 word p ++ (List.range 4).map fun i => digit 5 word
    (p[i]?.getD 0) (p[4]?.getD 0))

def restrictionKey (b : Bank) (q : Slice) (localStar : Nat) : Nat × Nat :=
  let w := b.base.foldr (fun c t => c+8*t) 0
  chartKey (oldFour 7 w q.pins ++ (List.range 4).map (atPin localStar))

def registered (lookup : Nat → Nat) (v : Nat × Nat) : Bool := maskAllows (lookup v.1) v.2

def Slice.agrees (b : Bank) (lookup : Nat → Nat) (q : Slice) : Bool :=
  (List.range 625).all fun s =>
    decide (maskAllows q.mask s=registered lookup (restrictionKey b q s))

def agree (b : Bank) (lookup : Nat → Nat) : Bool :=
  b.levels.all fun qs => qs.all (Slice.agrees b lookup)

def modelValid (lookup : Nat → Nat) (orders : List (List Nat)) (w : Nat) : Bool :=
  orders.all fun p => registered lookup (modelKey w p)

theorem allowed_of_model {b : Bank} {lookup : Nat → Nat} {q : Slice} (ok : q.agrees b lookup=true)
    {localStar : Nat} (bound : localStar<625) {w : Nat} {orders : List (List Nat)}
    (known : modelValid lookup orders w=true) {p : List Nat} (hp : p∈orders)
    (same : restrictionKey b q localStar=modelKey w p) : maskAllows q.mask localStar=true := by
  have matches := of_decide_eq_true (List.all_eq_true.mp ok localStar (List.mem_range.mpr bound))
  have accepted := List.all_eq_true.mp known p hp
  rw [matches,same]
  exact accepted

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.allowed_of_model
