module
prelude
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public import Init.Omega
public section

namespace Erdos132.ExceptionalMarkCover

/-- The first three bits colour a triangle, the next three colour independent
edges. The value nine denotes a pair bearing an ordinary colour. -/
@[expose] def mark (bits i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  if a=0 ∧ b=1 then bits%2
  else if a=0 ∧ b=2 then bits/2%2
  else if a=1 ∧ b=2 then bits/4%2
  else if a=3 ∧ b=4 then bits/8%2
  else if a=5 ∧ b=6 then bits/16%2
  else if a=7 ∧ b=8 then bits/32%2 else 9

@[expose] def applySwap (swap colour : Nat) : Nat :=
  if colour=9 then 9 else if swap=1 then 1-colour else colour

@[expose] def site (packed i : Nat) : Nat := packed / 16^i % 16

structure Chart where
  standard : Nat
  permutation : Nat
  swap : Nat
  left : Nat
  right : Nat
  kept : Nat
  hue : Nat
  triangle : Bool

@[expose] def markedOnSeven (triangle : Bool) (i j : Nat) : Prop :=
  (i=0 ∧ j=1) ∨ (if triangle then (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) ∨ (i=3 ∧ j=4)
                  else (i=2 ∧ j=3) ∨ (i=4 ∧ j=5))

instance (triangle : Bool) (i j : Nat) : Decidable (markedOnSeven triangle i j) := by
  unfold markedOnSeven
  cases triangle <;> infer_instance

@[expose] def Covers (bits : Nat) (q : Chart) : Prop :=
  q.standard∈[55,39,7,62,54,38,6] ∧ q.swap≤1 ∧ q.hue≤1 ∧ q.left<9 ∧ q.right<9 ∧ q.left≠q.right ∧
  ((List.range 9).map (site q.permutation)).Nodup ∧
  ((List.range 7).map (site q.kept)).Nodup ∧
  (∀ i : Fin 9, site q.permutation i.val<9) ∧
  (∀ i : Fin 7, site q.kept i.val<9 ∧ site q.kept i.val≠q.left ∧ site q.kept i.val≠q.right) ∧
  (∀ i j : Fin 9, i<j → applySwap q.swap (mark bits (site q.permutation i.val)
    (site q.permutation j.val))=mark q.standard i.val j.val) ∧
  (∀ i j : Fin 7, i<j → mark q.standard (site q.kept i.val) (site q.kept j.val)=
    if markedOnSeven q.triangle i.val j.val then q.hue else 9)

instance (bits : Nat) (q : Chart) : Decidable (Covers bits q) := by unfold Covers; infer_instance
end Erdos132.ExceptionalMarkCover
