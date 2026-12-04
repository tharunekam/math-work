import Mathlib

namespace W40BitsetRUP

structure Clause where
  pos : Nat
  neg : Nat
  deriving DecidableEq

structure State where
  falseBits : Nat
  trueBits : Nat
  deriving DecidableEq

def ClauseSat (v : Nat → Bool) (c : Clause) : Prop :=
  (∃ i, c.pos.testBit i = true ∧ v i = true) ∨
  (∃ i, c.neg.testBit i = true ∧ v i = false)

def StateSat (v : Nat → Bool) (s : State) : Prop :=
  (∀ i, s.falseBits.testBit i = true → v i = false) ∧
  (∀ i, s.trueBits.testBit i = true → v i = true)

def FormulaSat (v : Nat → Bool) (f : List Clause) : Prop :=
  ∀ c ∈ f, ClauseSat v c

def difference (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem testBit_difference (a b i : Nat) :
    (difference a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [difference, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

def residual (s : State) (c : Clause) : Clause :=
  ⟨difference c.pos s.falseBits, difference c.neg s.trueBits⟩

theorem residual_sat {v : Nat → Bool} {s : State} {c : Clause}
    (hs : StateSat v s) (hc : ClauseSat v c) : ClauseSat v (residual s c) := by
  rcases hc with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · have hn : s.falseBits.testBit i = false := by
      cases he : s.falseBits.testBit i
      · rfl
      · have h := hs.1 i he
        simp [hv] at h
    exact Or.inl ⟨i, by simp [residual, testBit_difference, hi, hn], hv⟩
  · have hn : s.trueBits.testBit i = false := by
      cases he : s.trueBits.testBit i
      · rfl
      · have h := hs.2 i he
        simp [hv] at h
    exact Or.inr ⟨i, by simp [residual, testBit_difference, hi, hn], hv⟩

def bitIndex (n : Nat) : Nat → Nat → Nat
  | 0, low => low
  | fuel + 1, low =>
    let middle := low + 2 ^ fuel
    if n < 2 ^ middle then bitIndex n fuel low else bitIndex n fuel middle

def single (n : Nat) : Bool :=
  if n &&& (n - 1) = 0 then decide (n = 2 ^ bitIndex n 13 0) else false

theorem single_power {n : Nat} (h : single n = true) :
    n = 2 ^ bitIndex n 13 0 := by
  unfold single at h
  split at h
  · exact of_decide_eq_true h
  · contradiction

theorem true_unit {v : Nat → Bool} {p k : Nat}
    (hc : ClauseSat v ⟨p, 0⟩) (hp : p = 2 ^ k) :
    ∀ i, p.testBit i = true → v i = true := by
  rcases hc with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
  · have hjk : k = j := by simpa [hp, Nat.testBit_two_pow] using hj
    intro i hi
    have hki : k = i := by simpa [hp, Nat.testBit_two_pow] using hi
    simpa [← hjk, ← hki] using hv
  · simp at hj

theorem false_unit {v : Nat → Bool} {p k : Nat}
    (hc : ClauseSat v ⟨0, p⟩) (hp : p = 2 ^ k) :
    ∀ i, p.testBit i = true → v i = false := by
  rcases hc with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
  · simp at hj
  · have hjk : k = j := by simpa [hp, Nat.testBit_two_pow] using hj
    intro i hi
    have hki : k = i := by simpa [hp, Nat.testBit_two_pow] using hi
    simpa [← hjk, ← hki] using hv

theorem add_true {v : Nat → Bool} {s : State} {p : Nat}
    (hs : StateSat v s) (hp : ∀ i, p.testBit i = true → v i = true) :
    StateSat v ⟨s.falseBits, s.trueBits ||| p⟩ := by
  refine ⟨hs.1, ?_⟩
  intro i hi
  rcases Bool.or_eq_true_iff.mp (by simpa using hi) with hi | hi
  · exact hs.2 i hi
  · exact hp i hi

theorem add_false {v : Nat → Bool} {s : State} {p : Nat}
    (hs : StateSat v s) (hp : ∀ i, p.testBit i = true → v i = false) :
    StateSat v ⟨s.falseBits ||| p, s.trueBits⟩ := by
  refine ⟨?_, hs.2⟩
  intro i hi
  rcases Bool.or_eq_true_iff.mp (by simpa using hi) with hi | hi
  · exact hs.1 i hi
  · exact hp i hi

def assign (s : State) (i : Nat) (b : Bool) : State :=
  if b then ⟨s.falseBits, s.trueBits ||| 2 ^ i⟩
  else ⟨s.falseBits ||| 2 ^ i, s.trueBits⟩

theorem assign_sound {v : Nat → Bool} {s : State} {i : Nat} {b : Bool}
    (hs : StateSat v s) (hv : v i = b) : StateSat v (assign s i b) := by
  cases b
  · apply add_false hs
    intro j hj
    have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
    simpa [← hij] using hv
  · apply add_true hs
    intro j hj
    have hij : i = j := by simpa [Nat.testBit_two_pow] using hj
    simpa [← hij] using hv

def reduce (c : Clause) (s : State) : Option State :=
  let r := residual s c
  if r.pos = 0 then
    if r.neg = 0 then none
    else if single r.neg then some ⟨s.falseBits ||| r.neg, s.trueBits⟩
    else some s
  else if r.neg = 0 ∧ single r.pos = true then
    some ⟨s.falseBits, s.trueBits ||| r.pos⟩
  else some s

theorem reduce_sound {v : Nat → Bool} {s : State} {c : Clause}
    (hs : StateSat v s) (hc : ClauseSat v c) :
    ∃ t, reduce c s = some t ∧ StateSat v t := by
  have hr := residual_sat hs hc
  unfold reduce
  dsimp only
  split
  · rename_i hp
    split
    · rename_i hn
      simp [ClauseSat, hp, hn] at hr
    · rename_i hn
      split
      · rename_i hu
        refine ⟨_, rfl, add_false hs ?_⟩
        apply false_unit (p := (residual s c).neg) (k := bitIndex (residual s c).neg 13 0)
        · simpa [ClauseSat, hp] using hr
        · exact single_power hu
      · exact ⟨s, rfl, hs⟩
  · rename_i hp
    split
    · rename_i hu
      refine ⟨_, rfl, add_true hs ?_⟩
      apply true_unit (p := (residual s c).pos) (k := bitIndex (residual s c).pos 13 0)
      · simpa [ClauseSat, hu.1] using hr
      · exact single_power hu.2
    · exact ⟨s, rfl, hs⟩

def sweep : List Clause → State → Option State
  | [], s => some s
  | c :: cs, s =>
    match reduce c s with
    | none => none
    | some t => sweep cs t

theorem sweep_sound {v : Nat → Bool} (f : List Clause) (s : State)
    (hf : FormulaSat v f) (hs : StateSat v s) :
    ∃ t, sweep f s = some t ∧ StateSat v t := by
  induction f generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons c cs ih =>
    obtain ⟨t, ht, htv⟩ := reduce_sound hs (hf c (by simp))
    obtain ⟨u, hu, huv⟩ := ih t (fun d hd => hf d (by simp [hd])) htv
    exact ⟨u, by simp [sweep, ht, hu], huv⟩

def close (f : List Clause) : Nat → State → Option State
  | 0, s => some s
  | fuel + 1, s =>
    match sweep f s with
    | none => none
    | some t => if t = s then some t else close f fuel t

theorem close_sound {v : Nat → Bool} {f : List Clause}
    (hf : FormulaSat v f) (fuel : Nat) (s : State) (hs : StateSat v s) :
    ∃ t, close f fuel s = some t ∧ StateSat v t := by
  induction fuel generalizing s with
  | zero => exact ⟨s, rfl, hs⟩
  | succ fuel ih =>
    obtain ⟨t, ht, htv⟩ := sweep_sound f s hf hs
    by_cases he : t = s
    · exact ⟨t, by simp [close, ht, he], htv⟩
    · obtain ⟨u, hu, huv⟩ := ih t htv
      exact ⟨u, by simp [close, ht, he, hu], huv⟩

def propagate (f : List Clause) : Nat → State → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match sweep f s with
    | none => true
    | some t => if t = s then false else propagate f fuel t

theorem propagate_sound {v : Nat → Bool} {f : List Clause}
    (hf : FormulaSat v f) (fuel : Nat) (s : State) (hs : StateSat v s)
    (h : propagate f fuel s = true) : False := by
  induction fuel generalizing s with
  | zero => simp [propagate] at h
  | succ fuel ih =>
    obtain ⟨t, ht, htv⟩ := sweep_sound f s hf hs
    simp only [propagate, ht] at h
    split at h
    · contradiction
    · exact ih t htv h

def rup (fuel : Nat) (f : List Clause) (c : Clause) : Bool :=
  propagate f fuel ⟨c.pos, c.neg⟩

theorem rup_sound {v : Nat → Bool} {f : List Clause} {c : Clause} {fuel : Nat}
    (hf : FormulaSat v f) (h : rup fuel f c = true) : ClauseSat v c := by
  by_contra hn
  have hs : StateSat v ⟨c.pos, c.neg⟩ := by
    constructor
    · intro i hi
      cases he : v i
      · rfl
      · exact False.elim (hn (Or.inl ⟨i, hi, he⟩))
    · intro i hi
      cases he : v i
      · exact False.elim (hn (Or.inr ⟨i, hi, he⟩))
      · rfl
  exact propagate_sound hf fuel ⟨c.pos, c.neg⟩ hs h

def check (fuel : Nat) (f : List Clause) : List Clause → Bool
  | [] => false
  | c :: cs =>
    if rup fuel f c then
      if c.pos = 0 ∧ c.neg = 0 then true else check fuel (c :: f) cs
    else false

theorem check_sound {v : Nat → Bool} (fuel : Nat) (steps f : List Clause)
    (hf : FormulaSat v f) (h : check fuel f steps = true) : False := by
  induction steps generalizing f with
  | nil => simp [check] at h
  | cons c cs ih =>
    by_cases hr : rup fuel f c = true
    · have hc := rup_sound hf hr
      simp only [check, hr, if_true] at h
      split at h
      · rename_i he
        simp [ClauseSat, he.1, he.2] at hc
      · apply ih (c :: f) ?_ h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact hf d hd
    · simp [check, hr] at h

def ofClause : Std.Sat.CNF.Clause Nat → Clause
  | [] => ⟨0, 0⟩
  | (i, b) :: cs =>
    let c := ofClause cs
    if b then ⟨2 ^ i ||| c.pos, c.neg⟩ else ⟨c.pos, 2 ^ i ||| c.neg⟩

theorem ofClause_sat {v : Nat → Bool} (c : Std.Sat.CNF.Clause Nat)
    (h : Std.Sat.CNF.Clause.eval v c = true) : ClauseSat v (ofClause c) := by
  induction c with
  | nil => simp at h
  | cons l cs ih =>
    rcases l with ⟨i, b⟩
    simp only [Std.Sat.CNF.Clause.eval_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hv | hc
    · cases b
      · exact Or.inr ⟨i, by simp [ofClause, Nat.testBit_two_pow], hv⟩
      · exact Or.inl ⟨i, by simp [ofClause, Nat.testBit_two_pow], hv⟩
    · have ht := ih hc
      rcases ht with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
      · cases b
        · exact Or.inl ⟨j, by simpa [ofClause] using hj, hv⟩
        · exact Or.inl ⟨j, by simp [ofClause, hj], hv⟩
      · cases b
        · exact Or.inr ⟨j, by simp [ofClause, hj], hv⟩
        · exact Or.inr ⟨j, by simpa [ofClause] using hj, hv⟩

def ofCNF (f : Std.Sat.CNF Nat) : List Clause := f.clauses.toList.map ofClause

theorem ofCNF_sat {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (h : Std.Sat.CNF.Sat v f) : FormulaSat v (ofCNF f) := by
  have hAll : ∀ i (hi : i < f.clauses.size),
      Std.Sat.CNF.Clause.eval v f.clauses[i] = true := by
    simpa only [Std.Sat.CNF.Sat, Std.Sat.CNF.eval, Array.all_eq_true] using h
  intro c hc
  rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
  have hd' : d ∈ f.clauses := by simpa using hd
  rcases Array.mem_iff_getElem.mp hd' with ⟨i, hi, he⟩
  apply ofClause_sat
  simpa [he] using hAll i hi

theorem cnf_excludes {v : Nat → Bool} {f : Std.Sat.CNF Nat} {steps : List Clause}
    {fuel : Nat} (h : check fuel (ofCNF f) steps = true)
    (hv : Std.Sat.CNF.Sat v f) : False :=
  check_sound fuel steps (ofCNF f) (ofCNF_sat hv) h

def smokeFormula : List Clause := [⟨1, 0⟩, ⟨0, 1⟩]
def smokeProof : List Clause := [⟨0, 0⟩]

set_option maxRecDepth 20000 in
theorem smoke_checks : check 8 smokeFormula smokeProof = true := by decide +kernel

theorem smoke_unsat (v : Nat → Bool) : ¬ FormulaSat v smokeFormula :=
  fun h => check_sound 8 smokeProof smokeFormula h smoke_checks

end W40BitsetRUP

#print axioms W40BitsetRUP.check_sound
#print axioms W40BitsetRUP.smoke_checks
#print axioms W40BitsetRUP.smoke_unsat
