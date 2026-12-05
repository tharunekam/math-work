import F6HintedRows
namespace Green17FastPropagation.F6.Shared
open Green17FastPropagation Green17FastPropagation.F6 Green17FastPropagation.F6.Masked

def origin (tape : Nat) := decodeRow (tape % 65536)
def witness (tape : Nat) : Nat := (tape / 65536) % 512
def unitLit (tape : Nat) : Lit := (witness tape, RowColor (origin tape))

def claims (s : Marks) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, tape =>
    (origin tape).legal &&
      ((remaining (origin tape) s == 2 ^ witness tape) &&
        claims (s.remember (unitLit tape)) n (tape / 33554432))

def advance (s : Marks) : Nat → Nat → Marks
  | 0, _ => s
  | n+1, tape => advance (s.remember (unitLit tape)) n (tape / 33554432)

theorem advance_correct (n tape : Nat) (f : Nat → Bool) (s : Marks)
    (model : Model f) (known : s.correct f) (tested : claims s n tape = true) :
    (advance s n tape).correct f := by
  induction n generalizing s tape with
  | zero => exact known
  | succ n ih =>
    obtain ⟨legal,more⟩ := Bool.and_eq_true_iff.mp tested
    obtain ⟨single,rest⟩ := Bool.and_eq_true_iff.mp more
    have eq_mask : remaining (origin tape) s = 2 ^ witness tape := beq_iff_eq.mp single
    obtain ⟨i,live,col⟩ := remaining_witness (origin tape) f s model legal known
    have hb := congrArg (fun a : Nat => a.testBit i) eq_mask
    simp only [live,Nat.testBit_two_pow,Bool.true_eq,decide_eq_true_eq] at hb
    have value : f (unitLit tape).1 = (unitLit tape).2 := by
      change f (witness tape) = RowColor (origin tape)
      rw [hb]
      exact col
    exact ih _ _ (remember_correct _ f _ known value) rest

def merged (s : Marks) (red blue : Nat) : Marks := ⟨s.red ||| red,s.blue ||| blue⟩

def same (a b : Marks) : Bool := a.red == b.red && a.blue == b.blue

theorem same_implies_eq (a b : Marks) (h : same a b = true) : a=b := by
  obtain ⟨hr,hb⟩ := Bool.and_eq_true_iff.mp h
  cases a
  cases b
  congr 1 <;> apply beq_iff_eq.mp <;> assumption

def validated (s : Marks) (n tape red blue : Nat) : Bool :=
  claims s n tape && same (advance s n tape) (merged s red blue)

theorem merged_correct (f : Nat → Bool) (s : Marks) (n tape red blue : Nat)
    (model : Model f) (known : s.correct f) (checked : validated s n tape red blue = true) :
    (merged s red blue).correct f := by
  obtain ⟨ok,eqs⟩ := Bool.and_eq_true_iff.mp checked
  rw [← same_implies_eq _ _ eqs]
  exact advance_correct n tape f s model known ok

inductive Tree where
  | leaf (length tape : Nat)
  | clash (cell : Nat)
  | fork (n tape red blue cell : Nat) (yes no : Tree)

def Tree.checked : Tree → Marks → Bool
  | .leaf n tape, s => Hinted.checkWords s n tape
  | .clash cell, s => s.red.testBit cell && s.blue.testBit cell
  | .fork n tape red blue v y b, s =>
    let next := merged s red blue
    validated s n tape red blue &&
      (y.checked (next.remember (v,true)) && b.checked (next.remember (v,false)))

theorem Tree.impossible (t : Tree) (f : Nat → Bool) (s : Marks)
    (model : Model f) (known : s.correct f) (checked : t.checked s = true) : False := by
  induction t generalizing s with
  | leaf n tape => exact Hinted.contradiction n tape f s model known checked
  | clash v =>
    obtain ⟨red,blue⟩ := Bool.and_eq_true_iff.mp checked
    exact Bool.noConfusion ((known.1 _ red).symm.trans (known.2 _ blue))
  | fork n tape rd bd v y b ihy ihb =>
    obtain ⟨units,rest⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp rest
    have valid := merged_correct f s n tape rd bd model known units
    cases h : f v with
    | false => exact ihb _ (remember_correct _ f _ valid h) no
    | true => exact ihy _ (remember_correct _ f _ valid h) yes

theorem exclude_tree (guard : List Lit) (t : Tree) (checked : t.checked (seed guard) = true) :
    Excluded guard := by
  intro f model cube
  exact t.impossible f _ model (seed_correct _ f cube) checked

#print axioms Tree.impossible
end Green17FastPropagation.F6.Shared
