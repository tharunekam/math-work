import Mathlib

namespace W40FastProp

abbrev Literal := Nat × Bool
abbrev Clause := List Literal

structure State where
  falseBits : Nat
  trueBits : Nat
  todo : List Nat

def Sat (v : Nat → Bool) (s : State) : Prop :=
  (∀ i, s.falseBits.testBit i = true → v i = false) ∧
  (∀ i, s.trueBits.testBit i = true → v i = true)

def ClauseSat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, v l.1 = l.2
def FormulaSat (v : Nat → Bool) (f : List Clause) : Prop := ∀ c ∈ f, ClauseSat v c

def assign (s : State) (i : Nat) (b : Bool) : State :=
  if b then ⟨s.falseBits, s.trueBits ||| 2 ^ i, i :: s.todo⟩
  else ⟨s.falseBits ||| 2 ^ i, s.trueBits, i :: s.todo⟩

theorem assign_sound {v : Nat → Bool} {s : State} {i : Nat} {b : Bool}
    (hs : Sat v s) (hv : v i = b) : Sat v (assign s i b) := by
  cases b
  · constructor
    · intro j hj
      change (s.falseBits ||| 2 ^ i).testBit j = true at hj
      rw [Nat.testBit_or] at hj
      rcases Bool.or_eq_true_iff.mp hj with hj | hj
      · exact hs.1 j hj
      · have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
        simpa [← hij] using hv
    · exact hs.2
  · constructor
    · exact hs.1
    · intro j hj
      change (s.trueBits ||| 2 ^ i).testBit j = true at hj
      rw [Nat.testBit_or] at hj
      rcases Bool.or_eq_true_iff.mp hj with hj | hj
      · exact hs.2 j hj
      · have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
        simpa [← hij] using hv

def literalFalse (s : State) (l : Literal) : Bool :=
  if l.2 then s.falseBits.testBit l.1 else s.trueBits.testBit l.1

def literalTrue (s : State) (l : Literal) : Bool :=
  if l.2 then s.trueBits.testBit l.1 else s.falseBits.testBit l.1

theorem false_literal {v : Nat → Bool} {s : State} {l : Literal}
    (hs : Sat v s) (hl : literalFalse s l = true) : ¬ v l.1 = l.2 := by
  rcases l with ⟨i, b⟩
  cases b
  · have hv := hs.2 i (by simpa [literalFalse] using hl)
    simpa [hv]
  · have hv := hs.1 i (by simpa [literalFalse] using hl)
    simpa [hv]

def residual (s : State) (c : Clause) : Clause :=
  c.filter fun l => !literalFalse s l

theorem residual_sat {v : Nat → Bool} {s : State} {c : Clause}
    (hs : Sat v s) (hc : ClauseSat v c) : ClauseSat v (residual s c) := by
  rcases hc with ⟨l, hl, hv⟩
  have hf : literalFalse s l = false := by
    cases he : literalFalse s l
    · rfl
    · exact False.elim (false_literal hs he hv)
  exact ⟨l, by simp [residual, hl, hf], hv⟩

def reduce (c : Clause) (s : State) : Option State :=
  match residual s c with
  | [] => none
  | [l] => if literalTrue s l then some s else some (assign s l.1 l.2)
  | _ :: _ :: _ => some s

theorem reduce_sound {v : Nat → Bool} {s : State} {c : Clause}
    (hs : Sat v s) (hc : ClauseSat v c) :
    ∃ t, reduce c s = some t ∧ Sat v t := by
  have hr := residual_sat hs hc
  cases he : residual s c with
  | nil => simp [he, ClauseSat] at hr
  | cons l ls =>
    cases ls with
    | nil =>
      have hl : v l.1 = l.2 := by simpa [he, ClauseSat] using hr
      by_cases ht : literalTrue s l = true
      · exact ⟨s, by simp [reduce, he, ht], hs⟩
      · exact ⟨assign s l.1 l.2, by simp [reduce, he, ht], assign_sound hs hl⟩
    | cons l' ls => exact ⟨s, by simp [reduce, he], hs⟩

def process : List Clause → State → Option State
  | [], s => some s
  | c :: cs, s =>
    match reduce c s with
    | none => none
    | some t => process cs t

theorem process_sound {v : Nat → Bool} (f : List Clause) (s : State)
    (hf : FormulaSat v f) (hs : Sat v s) :
    ∃ t, process f s = some t ∧ Sat v t := by
  induction f generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons c cs ih =>
    obtain ⟨t, ht, htv⟩ := reduce_sound hs (hf c (by simp))
    obtain ⟨u, hu, huv⟩ := ih t (fun d hd => hf d (by simp [hd])) htv
    exact ⟨u, by simp [process, ht, hu], huv⟩

def close (query : Nat → List Clause) : Nat → State → Option State
  | 0, s => some s
  | fuel + 1, s =>
    match s.todo with
    | [] => some s
    | i :: todo =>
      match process (query i) ⟨s.falseBits, s.trueBits, todo⟩ with
      | none => none
      | some t => close query fuel t

theorem close_sound {v : Nat → Bool} {query : Nat → List Clause}
    (hq : ∀ i, FormulaSat v (query i)) (fuel : Nat) (s : State) (hs : Sat v s) :
    ∃ t, close query fuel s = some t ∧ Sat v t := by
  induction fuel generalizing s with
  | zero => exact ⟨s, rfl, hs⟩
  | succ fuel ih =>
    cases he : s.todo with
    | nil => exact ⟨s, by simp [close, he], hs⟩
    | cons i todo =>
      have hpop : Sat v (State.mk s.falseBits s.trueBits todo) := hs
      obtain ⟨t, ht, htv⟩ := process_sound (query i) _ (hq i) hpop
      obtain ⟨u, hu, huv⟩ := ih t htv
      exact ⟨u, by simp [close, he, ht, hu], huv⟩

inductive Index where
  | leaf (clauses : List Clause)
  | node (left right : Index)

def Index.lookup : Index → Nat → List Clause
  | .leaf clauses, _ => clauses
  | .node left right, i =>
    if i % 2 = 0 then left.lookup (i / 2) else right.lookup (i / 2)

def Index.Sat (v : Nat → Bool) : Index → Prop
  | .leaf clauses => FormulaSat v clauses
  | .node left right => left.Sat v ∧ right.Sat v

theorem Index.lookup_sound {v : Nat → Bool} (tree : Index) (i : Nat)
    (h : tree.Sat v) : FormulaSat v (tree.lookup i) := by
  induction tree generalizing i with
  | leaf clauses => exact h
  | node left right ihl ihr =>
    by_cases hi : i % 2 = 0
    · simpa [Index.lookup, hi] using ihl (i / 2) h.1
    · simpa [Index.lookup, hi] using ihr (i / 2) h.2

def makeIndex (f : List Clause) : Nat → Nat → Nat → Index
  | 0, base, _ => .leaf (f.filter fun c => c.any fun l => l.1 == base)
  | fuel + 1, base, stride =>
    .node (makeIndex f fuel base (2 * stride))
      (makeIndex f fuel (base + stride) (2 * stride))

theorem makeIndex_sound {v : Nat → Bool} {f : List Clause}
    (hf : FormulaSat v f) (fuel base stride : Nat) :
    (makeIndex f fuel base stride).Sat v := by
  induction fuel generalizing base stride with
  | zero =>
    intro c hc
    exact hf c (List.mem_filter.mp hc).1
  | succ fuel ih => exact ⟨ih base (2 * stride), ih (base + stride) (2 * stride)⟩

def query (f : List Clause) (indexBits : Nat) : Nat → List Clause :=
  (makeIndex f indexBits 0 1).lookup

theorem query_sound {v : Nat → Bool} {f : List Clause}
    (hf : FormulaSat v f) (indexBits i : Nat) :
    FormulaSat v (query f indexBits i) :=
  Index.lookup_sound _ i (makeIndex_sound hf indexBits 0 1)

def initial (variables : Nat) : State := ⟨0, 0, List.range variables⟩

theorem initial_sat (v : Nat → Bool) (variables : Nat) : Sat v (initial variables) := by
  simp [Sat, initial]

theorem formulaSat_of_cnfSat {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (h : Std.Sat.CNF.Sat v f) : FormulaSat v f.clauses.toList := by
  have hAll : ∀ i (hi : i < f.clauses.size),
      Std.Sat.CNF.Clause.eval v f.clauses[i] = true := by
    simpa only [Std.Sat.CNF.Sat, Std.Sat.CNF.eval, Array.all_eq_true] using h
  intro c hc
  have hc' : c ∈ f.clauses := by simpa using hc
  rcases Array.mem_iff_getElem.mp hc' with ⟨i, hi, he⟩
  have hv := hAll i hi
  rw [he] at hv
  simpa [Std.Sat.CNF.Clause.eval, ClauseSat, List.any_eq_true] using hv

def smokeFormula : List Clause := [[(0, true)], [(0, false)]]

theorem smoke_checks : close (query smokeFormula 1) 4 (initial 1) = none := by
  decide +kernel

theorem smoke_unsat (v : Nat → Bool) : ¬ FormulaSat v smokeFormula := by
  intro hf
  obtain ⟨s, hs, _⟩ := close_sound (query_sound hf 1) 4 (initial 1) (initial_sat v 1)
  rw [smoke_checks] at hs
  contradiction

end W40FastProp

#print axioms W40FastProp.close_sound
#print axioms W40FastProp.smoke_checks
#print axioms W40FastProp.smoke_unsat
