import SixRootMasks

namespace Erdos132.SingleStarPrefix
open Erdos132.SixRootMasks (names maskAllows)
open Erdos132.ReflectedPattern (digit)

structure Slice where
  pins : List Nat
  mask : Nat

structure Bank where
  base : List Nat
  order : List Nat
  levels : List (List Slice)
  finalStars : List Nat

def atPin (code i : Nat) : Nat := (code/(5^i))%5
def base5 : List Nat → Nat
  | [] => 0
  | x::xs => x+5*base5 xs

def Slice.allowed (q : Slice) (star : Nat) : Bool :=
  maskAllows q.mask (base5 (q.pins.map (atPin star)))

def next (b : Bank) (depth raw hue : Nat) : Nat :=
  raw+hue*5^(b.order[depth]?.getD 0)

def pass (b : Bank) (depth raw hue : Nat) : Bool :=
  let visited := b.order.take depth
  decide (b.base.count hue+(visited.map (atPin raw)).count hue≤13) &&
    (b.levels[depth]?.getD []).all fun q => q.allowed raw

def children (b : Bank) (depth raw : Nat) : List Nat :=
  ((List.range 5).filter fun c => pass b (depth+1) (next b depth raw c) c).map (next b depth raw)

def frontier (b : Bank) : Nat → List Nat
  | 0 => [0]
  | d+1 => (frontier b d).flatMap (children b d)

def path (b : Bank) (labels : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => next b d (path b labels d) (labels (b.order[d]?.getD 0))

/-- The finite enumeration follows every possible assignment meeting the cap
and the satisfied four-pin conditions at each prefix. -/
theorem mem_frontier (b : Bank) (labels : Nat → Nat) (bound : ∀ i,labels i<5) (d : Nat)
    (possible : ∀ j<d,pass b (j+1) (path b labels (j+1)) (labels (b.order[j]?.getD 0))=true) :
    path b labels d∈frontier b d := by
  induction d with
  | zero => simp [path,frontier]
  | succ d ih =>
    apply List.mem_flatMap.mpr
    refine ⟨path b labels d,ih (fun j hj => possible j (Nat.lt_succ_of_lt hj)),?_⟩
    apply List.mem_map.mpr
    exact ⟨labels (b.order[d]?.getD 0),List.mem_filter.mpr
      ⟨List.mem_range.mpr (bound _),possible d (Nat.lt_succ_self d)⟩,rfl⟩

def wellFormed (b : Bank) : Bool :=
  decide (b.order.length=7 ∧ b.order.Nodup) && (b.order.all (fun p => decide (p<7)) &&
    (List.range 8).all fun d => (b.levels[d]?.getD []).all fun q =>
      decide (q.pins.length=4 ∧ q.pins.Nodup) && q.pins.all (b.order.take d).contains)

def checked (b : Bank) : Bool := wellFormed b && decide (frontier b 7=b.finalStars)

theorem final_of_checked (b : Bank) (ok : checked b=true) (labels : Nat → Nat)
    (bound : ∀ i,labels i<5) (possible : ∀ j<7,pass b (j+1) (path b labels (j+1))
      (labels (b.order[j]?.getD 0))=true) : path b labels 7∈b.finalStars := by
  have equality := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [←equality]
  exact mem_frontier b labels bound 7 possible

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.mem_frontier
#print axioms Erdos132.SingleStarPrefix.final_of_checked
