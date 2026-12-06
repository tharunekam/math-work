import W51ResetLocality
import W51SharpScoreBounds
import W51BlackPairDelay

/-! A complete low-bit prefix cover proves the weighted transition
inequality on every input of a high-delay family. The remaining bits
can be discarded when the two score intervals already imply the bound. -/

namespace W51.SharpPrefix
open W51.SevenHistory W51.BlackPairDelay W51.ResetLocality W51.SharpScoreBounds
open W51.SharpPairPotential

private def after (word d : Nat) : Nat := east 511 word d >>> 2

private def nextNode (d k grown node : Nat) : Nat :=
  if d+2≤k then
    let bit := k-d-2
    advance node bit ((after grown d).testBit bit)
  else node

private theorem next_inside (d k grown node : Nat) (inside : node<3691) :
    nextNode d k grown node<3691 := by
  unfold nextNode
  split
  · exact advance_inside _ _ _ inside
  · exact inside

private theorem next_value (word p k d node : Nat) (valid : node<3691) (small : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) :
    value (after word d) (nextNode d k (extend p k (word.testBit k)) node)=
      value (after word d) node := by
  unfold nextNode
  split
  · rename_i ready
    have bitEq : (after word d).testBit (k-d-2)=
        (after (extend p k (word.testBit k)) d).testBit (k-d-2) :=
      after_bit word p k d small same ready
    change value (after word d) (advance node (k-d-2)
      ((after (extend p k (word.testBit k)) d).testBit (k-d-2))) = value (after word d) node
    rw [←bitEq]
    exact advance_value _ _ _ valid
  · rfl

def tree (d : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,old,next => decide (2*d+upper next≤17+lower old)
  | f+1,k,p,old,next =>
    if 2*d+upper next≤17+lower old then true else
      let child (b : Bool) :=
        let grown := extend p k b
        tree d f (k+1) grown (advance old k b) (nextNode d k grown next)
      child false && child true

theorem merge {d f k p old next : Nat}
    (left : tree d f (k+1) (extend p k false) (advance old k false)
      (nextNode d k (extend p k false) next)=true)
    (right : tree d f (k+1) (extend p k true) (advance old k true)
      (nextNode d k (extend p k true) next)=true) :
    tree d (f+1) k p old next=true := by
  by_cases good : 2*d+upper next≤17+lower old
  · rw [tree,if_pos good]
  · rw [tree,if_neg good]
    exact Bool.and_eq_true_iff.mpr ⟨left,right⟩

theorem sound (d fuel k p old next word : Nat)
    (before : old<3691) (following : next<3691) (small : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i)
    (ok : tree d fuel k p old next=true) :
    2*d+value (after word d) next≤17+value word old := by
  induction fuel generalizing k p old next with
  | zero =>
    by_cases good : 2*d+upper next≤17+lower old
    · have a := (value_range (after word d) next following).2
      have b := (value_range word old before).1
      omega
    · simp only [tree,decide_eq_false good] at ok
      cases ok
  | succ fuel ih =>
    by_cases good : 2*d+upper next≤17+lower old
    · have a := (value_range (after word d) next following).2
      have b := (value_range word old before).1
      omega
    · let b := word.testBit k
      let child (bit : Bool) := tree d fuel (k+1) (extend p k bit)
        (advance old k bit) (nextNode d k (extend p k bit) next)
      have both : child false=true ∧ child true=true := by
        have tests : (child false && child true)=true := by
          simpa only [tree,if_neg good] using ok
        exact Bool.and_eq_true_iff.mp tests
      have sub : child b=true := by cases b <;> first | exact both.1 | exact both.2
      have result := ih (k+1) (extend p k b) (advance old k b) (nextNode d k (extend p k b) next)
        (advance_inside old k b before) (next_inside d k _ next following)
        (extend_bound p k b small) (extend_bits word p k small same) sub
      rw [show value word (advance old k b)=value word old from advance_value word old k before,
        show value (after word d) (nextNode d k (extend p k b) next)=value (after word d) next
          from next_value word p k d next following small same] at result
      exact result

private def observed (word : Nat) : Nat → Nat
  | 0 => 3690
  | k+1 => advance (observed word k) k (word.testBit k)

private theorem observed_inside (word k : Nat) : observed word k<3691 := by
  induction k with
  | zero => change 3690<3691; decide
  | succ k ih => exact advance_inside _ _ _ ih

private theorem observed_value (word k : Nat) : value word (observed word k)=potential word := by
  induction k with
  | zero => exact root_value word
  | succ k ih => exact (advance_value word _ k (observed_inside word k)).trans ih

private theorem observed_low (word p k : Nat)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) : observed word k=observed p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [observed,ih (fun i hi => same i (by omega)),same k (by omega)]

def family (pattern : Nat) : Bool :=
  let d := delay pattern
  tree d (d+15) 7 pattern (observed pattern 7) 3690

theorem family_sound (word : Nat) (ok : family (word%128)=true) :
    2*delay word+potential (east 511 word (delay word) >>> 2)≤17+potential word := by
  let p := word%128
  have small : p<128 := Nat.mod_lt _ (by decide)
  have same (i : Nat) (hi : i<7) : word.testBit i=p.testBit i := by
    change word.testBit i=(word%2^7).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have eq : observed word 7=observed p 7 := observed_low word p 7 same
  have checked := sound (delay p) (delay p+15) 7 p (observed p 7) 3690 word
    (observed_inside p 7) (by decide) small same ok
  rw [←eq,observed_value,root_value] at checked
  have d : delay word=delay p := delay_mod word
  rw [d]
  exact checked

theorem finite_law (checks : ∀ p : Fin 128, 6≤delay p.val → family p.val=true) (word : Nat) :
    2*delay word+potential (east 511 word (delay word) >>> 2)≤17+potential word := by
  by_cases lowDelay : delay word≤5
  · have lim := potential_bound (east 511 word (delay word) >>> 2)
    omega
  · apply family_sound
    apply checks ⟨word%128,Nat.mod_lt _ (by decide)⟩
    change 6≤delay (word%128)
    rw [←delay_mod word]
    omega

#print axioms tree
#print axioms merge
#print axioms sound
#print axioms family
#print axioms family_sound
#print axioms finite_law
end W51.SharpPrefix
