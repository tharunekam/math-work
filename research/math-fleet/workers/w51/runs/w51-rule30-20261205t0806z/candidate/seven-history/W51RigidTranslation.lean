import W51Triangle

/-! A three-valued finite certificate for unequal readings along a spacetime
diagonal. The two bit planes record sites already known to be black or white.
A leaf is closed only when ordinary Rule 30 propagation forces opposite bits. -/
namespace W51.RigidTranslation
open W51.SevenHistory W51.Triangle

structure Bounds where
  black : Nat
  white : Nat

def Consistent (black white value : Bool) : Prop :=
  (black=true → value=true) ∧ (white=true → value=false)

def Covers (b : Bounds) (word : Nat) : Prop :=
  ∀ j, Consistent (b.black.testBit j) (b.white.testBit j) (word.testBit j)

def advance (b : Bounds) : Bounds :=
  let yes := (b.black >>> 1) ||| (b.black >>> 2)
  let no := (b.white >>> 1) &&& (b.white >>> 2)
  ⟨(b.black &&& no) ||| (b.white &&& yes),(b.black &&& yes) ||| (b.white &&& no)⟩

private theorem gate :
    ∀ a u b v c w x y z : Bool,
    Consistent a u x → Consistent b v y → Consistent c w z →
    Consistent ((a && (v && w)) || (u && (b || c)))
      ((a && (b || c)) || (u && (v && w))) (xor x (y || z)) := by
  unfold Consistent
  decide +kernel

theorem advance_sound (b : Bounds) (word : Nat) (safe : Covers b word) :
    Covers (advance b) (word ^^^ ((word >>> 1) ||| (word >>> 2))) := by
  intro i
  simpa only [advance,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight]
    using gate _ _ _ _ _ _ _ _ _ (safe i) (safe (1+i)) (safe (2+i))

def iterate (b : Bounds) : Nat → Bounds
  | 0 => b
  | t+1 => advance (iterate b t)

theorem iterate_sound (b : Bounds) (word t : Nat) (safe : Covers b word) :
    Covers (iterate b t) (cone word t) := by
  induction t with
  | zero => exact safe
  | succ t ih => exact advance_sound _ _ ih

def initial (word : Nat) : Bounds :=
  let p := word%2^20
  ⟨p,p ^^^ (2^20-1)⟩

theorem initial_sound (word : Nat) : Covers (initial word) word := by
  intro i
  simp only [initial,Consistent,Nat.testBit_xor,Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one]
  by_cases inside : i<20 <;> cases word.testBit i <;> simp [inside]

def specify (b : Bounds) (k : Nat) (bit : Bool) : Bounds :=
  if bit then ⟨b.black ||| 2^k,b.white⟩ else ⟨b.black,b.white ||| 2^k⟩

theorem specify_sound (b : Bounds) (word k : Nat) (safe : Covers b word) :
    Covers (specify b k (word.testBit k)) word := by
  intro j
  have old := safe j
  by_cases eq : k=j
  · subst j
    cases h : word.testBit k <;>
      simp_all [specify,Consistent,Nat.testBit_or]
  · cases h : word.testBit k <;>
      simpa [specify,h,Nat.testBit_or,Nat.testBit_two_pow,eq] using old

def conflicts (b : Bounds) : Nat :=
  let out := iterate b 17
  (out.black &&& (b.white >>> 13)) ||| (out.white &&& (b.black >>> 13))

def rejects (b : Bounds) : Bool := decide (conflicts b%2^24≠0)

def Agreement (word : Nat) : Prop :=
  ∀ j, j<24 → (cone word 17).testBit j=word.testBit (13+j)

private theorem no_clash : ∀ a u b v x y : Bool,
    Consistent a u x → Consistent b v y → x=y → ((a && v) || (u && b))=false := by
  unfold Consistent
  decide +kernel

private theorem clear (b : Bounds) (word : Nat) (safe : Covers b word)
    (same : Agreement word) : rejects b=false := by
  have zero : conflicts b%2^24=0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.zero_testBit]
    by_cases inside : j<24
    · simp only [decide_eq_true inside,Bool.true_and,conflicts,
        Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight]
      exact no_clash _ _ _ _ _ _ (iterate_sound b word 17 safe j) (safe (13+j)) (same j inside)
    · simp [inside]
  unfold rejects
  rw [zero]
  decide

def check (fuel depth : Nat) (b : Bounds) : Bool :=
  match fuel with
  | 0 => rejects b
  | f+1 =>
    if rejects b then true
    else check f (depth+1) (specify b depth false) &&
      check f (depth+1) (specify b depth true)

theorem check_sound (fuel depth : Nat) (b : Bounds) (word : Nat)
    (safe : Covers b word) (accepted : check fuel depth b=true) : ¬ Agreement word := by
  intro same
  induction fuel generalizing depth b with
  | zero => simp [check,clear b word safe same] at accepted
  | succ f ih =>
    have pair : check f (depth+1) (specify b depth false)=true ∧
        check f (depth+1) (specify b depth true)=true := by
      simpa [check,clear b word safe same] using accepted
    have next := specify_sound b word depth safe
    cases h : word.testBit depth with
    | false =>
      rw [h] at next
      exact ih (depth+1) _ next pair.1
    | true =>
      rw [h] at next
      exact ih (depth+1) _ next pair.2

/-- A certified initial 20-bit prefix forces a discrepancy somewhere in
24 consecutive positions after a 4-cell translation in 17 ticks. -/
theorem physical (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (fuel : Nat) (accepted : check fuel 20 (initial (sample s A x 20))=true) :
    ∃ j : Nat, j<24 ∧ s (A+17) (x+((17+j : Nat) : Int))≠s A (x+((13+j : Nat) : Int)) := by
  let word := sample s A x 58
  have small : word%2^20=sample s A x 20 := by
    simpa [word,cone] using window s update A x 58 0 0 20 (by decide)
  have lift : initial word=initial (sample s A x 20) := by
    have short := sample_bound s A x 20
    simp only [initial,small,Nat.mod_eq_of_lt short]
  have verified := check_sound fuel 20 (initial word) word (initial_sound word)
    (by simpa only [lift] using accepted)
  apply Classical.byContradiction
  intro none
  apply verified
  intro j inside
  have eq : s (A+17) (x+((17+j : Nat) : Int))=s A (x+((13+j : Nat) : Int)) :=
    Classical.byContradiction fun ne => none ⟨j,inside,ne⟩
  rw [read s update A x 58 17 j (by omega),sample_bit s A x 58 (13+j) (by omega)]
  simpa only [Nat.add_comm j 17] using eq

#print axioms advance_sound
#print axioms iterate_sound
#print axioms initial_sound
#print axioms specify_sound
#print axioms check_sound
#print axioms physical
end W51.RigidTranslation
