import Resolution

/-! Unit propagation with explicit pivots and two natural-number bitsets. -/
namespace W9061608.GraphResolution.Masks

structure Mask where
  pos : Nat
  neg : Nat
deriving DecidableEq

def HoldsSome (σ : Nat → Bool) (m : Mask) : Prop :=
  (∃ i, m.pos.testBit i = true ∧ σ i = true) ∨ (∃ i, m.neg.testBit i = true ∧ σ i = false)

def HoldsAll (σ : Nat → Bool) (m : Mask) : Prop :=
  (∀ i, m.pos.testBit i = true → σ i = true) ∧ (∀ i, m.neg.testBit i = true → σ i = false)

def remove (a b : Nat) := a ^^^ (a &&& b)

theorem remove_bit (a b i : Nat) : (remove a b).testBit i = true ↔
    a.testBit i = true ∧ b.testBit i = false := by
  rw [remove,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

def prune (c trail : Mask) : Mask := ⟨remove c.pos trail.neg,remove c.neg trail.pos⟩

private theorem prune_sound {σ : Nat → Bool} {c trail : Mask} (sound : HoldsAll σ trail)
    (sat : HoldsSome σ c) : HoldsSome σ (prune c trail) := by
  rcases sat with ⟨i,bit,yes⟩ | ⟨i,bit,no⟩
  · refine Or.inl ⟨i,(remove_bit _ _ _).mpr ⟨bit,?_⟩,yes⟩
    cases h : trail.neg.testBit i with
    | false => rfl
    | true => have bad := sound.2 i h; simp_all
  · refine Or.inr ⟨i,(remove_bit _ _ _).mpr ⟨bit,?_⟩,no⟩
    cases h : trail.pos.testBit i with
    | false => rfl
    | true => have bad := sound.1 i h; simp_all

def withPositive (t : Mask) (i : Nat) : Mask := ⟨t.pos ||| 2^i,t.neg⟩
def withNegative (t : Mask) (i : Nat) : Mask := ⟨t.pos,t.neg ||| 2^i⟩

private theorem positive_sound {σ : Nat → Bool} {t : Mask} (sound : HoldsAll σ t)
    (i : Nat) (yes : σ i = true) : HoldsAll σ (withPositive t i) := by
  refine ⟨?_,sound.2⟩
  intro j hj
  change (t.pos ||| 2^i).testBit j = true at hj
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  rcases hj with old | rfl
  · exact sound.1 j old
  · exact yes

private theorem negative_sound {σ : Nat → Bool} {t : Mask} (sound : HoldsAll σ t)
    (i : Nat) (no : σ i = false) : HoldsAll σ (withNegative t i) := by
  refine ⟨sound.1,?_⟩
  intro j hj
  change (t.neg ||| 2^i).testBit j = true at hj
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  rcases hj with old | rfl
  · exact sound.2 j old
  · exact no

private theorem single_pos {σ : Nat → Bool} {i : Nat} (s : HoldsSome σ ⟨2^i,0⟩) : σ i = true := by
  simpa [HoldsSome,Nat.testBit_two_pow] using s

private theorem single_neg {σ : Nat → Bool} {i : Nat} (s : HoldsSome σ ⟨0,2^i⟩) : σ i = false := by
  simpa [HoldsSome,Nat.testBit_two_pow] using s

inductive Step where
  | clash (row : Nat)
  | positive (row pivot : Nat)
  | negative (row pivot : Nat)

def Step.row : Step → Nat
  | .clash row | .positive row _ | .negative row _ => row

def consume (db : Nat → Mask) : List Step → Mask → Bool
  | [], _ => false
  | .clash j :: _, trail => decide (prune (db j) trail = ⟨0,0⟩)
  | .positive j v :: rest, trail =>
    decide (prune (db j) trail = ⟨2^v,0⟩) && consume db rest (withPositive trail v)
  | .negative j v :: rest, trail =>
    decide (prune (db j) trail = ⟨0,2^v⟩) && consume db rest (withNegative trail v)

theorem consume_sound (db : Nat → Mask) (σ : Nat → Bool) (steps : List Step) :
    ∀ trail, HoldsAll σ trail → (∀ h ∈ steps,HoldsSome σ (db h.row)) →
      consume db steps trail = true → False := by
  induction steps with
  | nil => intro trail _ _ test; simp [consume] at test
  | cons h rest ih =>
    intro trail sound valid test
    have sat := prune_sound sound (valid h (List.mem_cons_self ..))
    have tail (s : Step) (hs : s ∈ rest) := valid s (List.mem_cons_of_mem _ hs)
    cases h with
    | clash j =>
      have empty : prune (db j) trail = ⟨0,0⟩ := of_decide_eq_true test
      change HoldsSome σ (prune (db j) trail) at sat
      rw [empty] at sat
      simpa [HoldsSome] using sat
    | positive j v =>
      obtain ⟨unit,checked⟩ := Bool.and_eq_true_iff.mp test
      change HoldsSome σ (prune (db j) trail) at sat
      rw [of_decide_eq_true unit] at sat
      exact ih _ (positive_sound sound v (single_pos sat)) tail checked
    | negative j v =>
      obtain ⟨unit,checked⟩ := Bool.and_eq_true_iff.mp test
      change HoldsSome σ (prune (db j) trail) at sat
      rw [of_decide_eq_true unit] at sat
      exact ih _ (negative_sound sound v (single_neg sat)) tail checked

def checkRow (db : Nat → Mask) (i : Nat) (steps : List Step) : Bool :=
  steps.all (fun h => decide (h.row < i)) && consume db steps ⟨(db i).neg,(db i).pos⟩

theorem row_sound {db : Nat → Mask} (σ : Nat → Bool) (i : Nat) (steps : List Step)
    (earlier : ∀ j < i, HoldsSome σ (db j)) (checked : checkRow db i steps = true) :
    HoldsSome σ (db i) := by
  classical
  by_contra failed
  obtain ⟨refs,ran⟩ := Bool.and_eq_true_iff.mp checked
  apply consume_sound db σ steps _ _ _ ran
  · constructor
    · intro v b
      cases h : σ v with
      | true => rfl
      | false => exact False.elim (failed (Or.inr ⟨v,b,h⟩))
    · intro v b
      cases h : σ v with
      | false => rfl
      | true => exact False.elim (failed (Or.inl ⟨v,b,h⟩))
  · intro h member
    exact earlier h.row (of_decide_eq_true (List.all_eq_true.mp refs h member))

def block (db : Nat → Mask) (hints : Nat → List Step) (first count : Nat) : Bool :=
  (List.range count).all fun k => checkRow db (first+k) (hints (first+k))

theorem block_at {db : Nat → Mask} {hints : Nat → List Step} {first count : Nat}
    (checked : block db hints first count = true) (i : Nat) (lo : first ≤ i) (hi : i < first+count) :
    checkRow db i (hints i) = true := by
  have small : i-first < count := by omega
  have found := List.all_eq_true.mp checked (i-first) (List.mem_range.mpr small)
  have same : first + (i-first) = i := by omega
  rw [same] at found
  exact found

theorem refutation (db : Nat → Mask) (steps : Nat → List Step) (base stop : Nat)
    (empty : db stop = ⟨0,0⟩) (rows : ∀ i, base ≤ i → i ≤ stop → checkRow db i (steps i) = true)
    (σ : Nat → Bool) (initial : ∀ i < base, HoldsSome σ (db i)) : False := by
  have all (i : Nat) (bound : i ≤ stop) : HoldsSome σ (db i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases before : i < base
      · exact initial i before
      · exact row_sound σ i _ (fun j lt => ih j lt (by omega)) (rows i (by omega) bound)
  have contradiction := all stop (Nat.le_refl _)
  rw [empty] at contradiction
  simpa [HoldsSome] using contradiction

def bits (sign : Bool) : Clause → Nat
  | [] => 0
  | l :: tail => if l.sign = sign then bits sign tail ||| 2^l.var else bits sign tail

def pack (c : Clause) : Mask := ⟨bits true c,bits false c⟩

private theorem bit_of_mem (sign : Bool) (l : Literal) (s : l.sign = sign)
    (c : Clause) (mem : l ∈ c) : (bits sign c).testBit l.var = true := by
  induction c with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · simp only [bits,s,if_true,Nat.testBit_or,Nat.testBit_two_pow_self,Bool.or_true]
    · have found := ih old
      by_cases same : head.sign = sign
      · simp only [bits,same,if_true,Nat.testBit_or,found,Bool.true_or]
      · simpa only [bits,same,if_false] using found

theorem pack_sound {σ : Nat → Bool} {c : Clause} (sat : Satisfies σ c) : HoldsSome σ (pack c) := by
  obtain ⟨l,mem,yes⟩ := sat
  change σ l.var = l.sign at yes
  cases s : l.sign with
  | true => exact Or.inl ⟨l.var,bit_of_mem true l s c mem,yes.trans s⟩
  | false => exact Or.inr ⟨l.var,bit_of_mem false l s c mem,yes.trans s⟩

end W9061608.GraphResolution.Masks
