import W51ResetLocality
import W51BlackPairDelay

/-! A checked cover of low-bit prefixes proves a weighted pair-reset law.
The bound applies to any finite decision diagram whose readout is preserved
by a one-bit observation and whose leaves carry verified intervals. -/
namespace W51.WeightedPrefix
open W51.SevenHistory W51.BlackPairDelay W51.ResetLocality

structure Model where
  size : Nat
  root : Nat
  extra : Nat
  a : Nat
  b : Nat
  value : Nat → Nat → Nat
  lower : Nat → Nat
  upper : Nat → Nat
  advance : Nat → Nat → Bool → Nat
  root_inside : root<size
  value_range : ∀ word n, n<size → lower n≤value word n ∧ value word n≤upper n
  advance_inside : ∀ n j bit, n<size → advance n j bit<size
  advance_value : ∀ word n j, n<size → value word (advance n j (word.testBit j))=value word n

def score (D : Model) (word : Nat) : Nat := D.value word D.root

private def after (word d : Nat) : Nat := east 511 word d >>> 2

private def nextNode (D : Model) (d k grown node : Nat) : Nat :=
  if d+2≤k then
    let bit := k-d-2
    D.advance node bit ((after grown d).testBit bit)
  else node

private theorem next_inside (D : Model) (d k grown node : Nat) (inside : node<D.size) :
    nextNode D d k grown node<D.size := by
  unfold nextNode
  split
  · exact D.advance_inside _ _ _ inside
  · exact inside

private theorem next_value (D : Model) (word p k d node : Nat) (valid : node<D.size) (small : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) :
    D.value (after word d) (nextNode D d k (extend p k (word.testBit k)) node)=
      D.value (after word d) node := by
  unfold nextNode
  split
  · rename_i ready
    have bitEq : (after word d).testBit (k-d-2)=
        (after (extend p k (word.testBit k)) d).testBit (k-d-2) :=
      after_bit word p k d small same ready
    change D.value (after word d) (D.advance node (k-d-2)
      ((after (extend p k (word.testBit k)) d).testBit (k-d-2))) = D.value (after word d) node
    rw [←bitEq]
    exact D.advance_value _ _ _ valid
  · rfl

def tree (D : Model) (d : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,old,next => decide (D.a*d+D.upper next≤D.b+D.lower old)
  | f+1,k,p,old,next =>
    if D.a*d+D.upper next≤D.b+D.lower old then true else
      let child (b : Bool) :=
        let grown := extend p k b
        tree D d f (k+1) grown (D.advance old k b) (nextNode D d k grown next)
      child false && child true

theorem merge (D : Model) {d f k p old next : Nat}
    (left : tree D d f (k+1) (extend p k false) (D.advance old k false)
      (nextNode D d k (extend p k false) next)=true)
    (right : tree D d f (k+1) (extend p k true) (D.advance old k true)
      (nextNode D d k (extend p k true) next)=true) :
    tree D d (f+1) k p old next=true := by
  by_cases good : D.a*d+D.upper next≤D.b+D.lower old
  · rw [tree,if_pos good]
  · rw [tree,if_neg good]
    exact Bool.and_eq_true_iff.mpr ⟨left,right⟩

theorem sound (D : Model) (d fuel k p old next word : Nat)
    (before : old<D.size) (following : next<D.size) (small : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i)
    (ok : tree D d fuel k p old next=true) :
    D.a*d+D.value (after word d) next≤D.b+D.value word old := by
  induction fuel generalizing k p old next with
  | zero =>
    by_cases good : D.a*d+D.upper next≤D.b+D.lower old
    · have a := (D.value_range (after word d) next following).2
      have b := (D.value_range word old before).1
      omega
    · simp only [tree,decide_eq_false good] at ok
      cases ok
  | succ fuel ih =>
    by_cases good : D.a*d+D.upper next≤D.b+D.lower old
    · have a := (D.value_range (after word d) next following).2
      have b := (D.value_range word old before).1
      omega
    · let b := word.testBit k
      let child (bit : Bool) := tree D d fuel (k+1) (extend p k bit)
        (D.advance old k bit) (nextNode D d k (extend p k bit) next)
      have both : child false=true ∧ child true=true := by
        have tests : (child false && child true)=true := by
          simpa only [tree,if_neg good] using ok
        exact Bool.and_eq_true_iff.mp tests
      have sub : child b=true := by cases b <;> first | exact both.1 | exact both.2
      have result := ih (k+1) (extend p k b) (D.advance old k b) (nextNode D d k (extend p k b) next)
        (D.advance_inside old k b before) (next_inside D d k _ next following)
        (extend_bound p k b small) (extend_bits word p k small same) sub
      rw [show D.value word (D.advance old k b)=D.value word old from D.advance_value word old k before,
        show D.value (after word d) (nextNode D d k (extend p k b) next)=D.value (after word d) next
          from next_value D word p k d next following small same] at result
      exact result

private def observed (D : Model) (word : Nat) : Nat → Nat
  | 0 => D.root
  | k+1 => D.advance (observed D word k) k (word.testBit k)

private theorem observed_inside (D : Model) (word k : Nat) : observed D word k<D.size := by
  induction k with
  | zero => exact D.root_inside
  | succ k ih => exact D.advance_inside _ _ _ ih

private theorem observed_value (D : Model) (word k : Nat) : D.value word (observed D word k)=score D word := by
  induction k with
  | zero => rfl
  | succ k ih => exact (D.advance_value word _ k (observed_inside D word k)).trans ih

private theorem observed_low (D : Model) (word p k : Nat)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) : observed D word k=observed D p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [observed,ih (fun i hi => same i (by omega)),same k (by omega)]

def family (D : Model) (pattern : Nat) : Bool :=
  let d := delay pattern
  tree D d (d+D.extra) 7 pattern (observed D pattern 7) D.root

theorem family_sound (D : Model) (word : Nat) (ok : family D (word%128)=true) :
    D.a*delay word+score D (east 511 word (delay word) >>> 2)≤D.b+score D word := by
  let p := word%128
  have small : p<128 := Nat.mod_lt _ (by decide)
  have same (i : Nat) (hi : i<7) : word.testBit i=p.testBit i := by
    change word.testBit i=(word%2^7).testBit i
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have eq : observed D word 7=observed D p 7 := observed_low D word p 7 same
  have checked := sound D (delay p) (delay p+D.extra) 7 p (observed D p 7) D.root word
    (observed_inside D p 7) D.root_inside small same ok
  rw [←eq,observed_value D] at checked
  have d : delay word=delay p := delay_mod word
  rw [d]
  exact checked

theorem finite_law (D : Model) (lowDelay : Nat) (cheap : D.a*lowDelay+D.upper D.root≤D.b)
    (checks : ∀ p : Fin 128, lowDelay<delay p.val → family D p.val=true) (word : Nat) :
    D.a*delay word+score D (east 511 word (delay word) >>> 2)≤D.b+score D word := by
  by_cases low : delay word≤lowDelay
  · have lim := (D.value_range (east 511 word (delay word) >>> 2) D.root D.root_inside).2
    have scale := Nat.mul_le_mul_left D.a low
    calc
      D.a*delay word+D.value (east 511 word (delay word) >>> 2) D.root
          ≤ D.a*lowDelay+D.upper D.root := Nat.add_le_add scale lim
      _ ≤ D.b := cheap
      _ ≤ D.b+score D word := by omega
  · apply family_sound
    apply checks ⟨word%128,Nat.mod_lt _ (by decide)⟩
    change lowDelay<delay (word%128)
    rw [←delay_mod word]
    omega

#print axioms Model
#print axioms score
#print axioms tree
#print axioms merge
#print axioms sound
#print axioms family
#print axioms family_sound
#print axioms finite_law
end W51.WeightedPrefix
