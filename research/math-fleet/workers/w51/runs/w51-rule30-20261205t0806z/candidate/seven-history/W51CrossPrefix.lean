import W51WeightedPrefix
import W51MovingPair

/-! A prefix tree can compare two different roots of one decision
diagram across an actual reset. This permits stage-dependent finite
languages as well as a single stationary potential. -/
namespace W51.CrossPrefix
open W51.SevenHistory W51.BlackPairDelay W51.MovingPair W51.WeightedPrefix

def observe (D : Model) (root word : Nat) : Nat → Nat
  | 0 => root
  | k+1 => D.advance (observe D root word k) k (word.testBit k)

theorem observe_inside (D : Model) (root word k : Nat) (valid : root<D.size) :
    observe D root word k<D.size := by
  induction k with
  | zero => exact valid
  | succ k ih => exact D.advance_inside _ _ _ ih

theorem observe_value (D : Model) (root word k : Nat) (valid : root<D.size) :
    D.value word (observe D root word k)=D.value word root := by
  induction k with
  | zero => rfl
  | succ k ih => exact (D.advance_value word _ k (observe_inside D root word k valid)).trans ih

theorem observe_low (D : Model) (root word p k : Nat)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) :
    observe D root word k=observe D root p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [observe,ih (fun i hi => same i (by omega)),same k (by omega)]

def block (D : Model) (old next pattern : Nat) : Bool :=
  let d := delay pattern
  tree D d (d+D.extra) 7 pattern (observe D old pattern 7) next

theorem block_sound (D : Model) (old next word : Nat) (before : old<D.size)
    (afterwards : next<D.size) (ok : block D old next (word%128)=true) :
    D.a*delay word+D.value (reset word) next≤D.b+D.value word old := by
  let p := word%128
  have small : p<128 := Nat.mod_lt _ (by decide)
  have same (i : Nat) (hi : i<7) : word.testBit i=p.testBit i := by
    change word.testBit i=(word%2^7).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have eq := observe_low D old word p 7 same
  have got : D.a*delay p+D.value (east 511 word (delay p) >>> 2) next≤
      D.b+D.value word (observe D old p 7) :=
    sound D (delay p) (delay p+D.extra) 7 p (observe D old p 7) next word
      (observe_inside D old p 7 before) afterwards small same ok
  rw [←eq,observe_value D old word 7 before] at got
  change D.a*delay word+D.value (east 511 word (delay word) >>> 2) next≤D.b+D.value word old
  rw [delay_mod word]
  exact got

#print axioms observe_inside
#print axioms observe_value
#print axioms observe_low
#print axioms block
#print axioms block_sound
end W51.CrossPrefix
