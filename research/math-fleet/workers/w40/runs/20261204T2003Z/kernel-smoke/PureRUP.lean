import Mathlib

namespace W40PureRUP

abbrev Literal := Nat × Bool
abbrev Clause := List Literal

def negate (l : Literal) : Literal := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Literal) : Prop := v l.1 = l.2
def ClauseSat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l
def UnitsSat (v : Nat → Bool) (a : List Literal) : Prop := ∀ l ∈ a, Holds v l
def FormulaSat (v : Nat → Bool) (f : Array Clause) : Prop :=
  ∀ c ∈ f, ClauseSat v c

theorem holds_negate (v : Nat → Bool) (l : Literal) :
    Holds v (negate l) ↔ ¬ Holds v l := by
  rcases l with ⟨n, b⟩
  cases b <;> cases h : v n <;> simp [Holds, negate, h]

def residual (a : List Literal) (c : Clause) : Clause :=
  c.filter fun l => decide (negate l ∉ a)

theorem residual_sat {v : Nat → Bool} {a : List Literal} {c : Clause}
    (ha : UnitsSat v a) (hc : ClauseSat v c) : ClauseSat v (residual a c) := by
  rcases hc with ⟨l, hl, hv⟩
  have hn : negate l ∉ a := by
    intro h
    exact (holds_negate v l).mp (ha (negate l) h) hv
  exact ⟨l, by simp [residual, hl, hn], hv⟩

def propagate (f : Array Clause) (a : List Literal) : List Nat → Bool
  | [] => false
  | i :: hints =>
    if hi : i < f.size then
      match residual a f[i] with
      | [] => true
      | [l] => propagate f (l :: a) hints
      | _ :: _ :: _ => false
    else false

theorem propagate_sound {v : Nat → Bool} {f : Array Clause}
    (hf : FormulaSat v f) (hints : List Nat) (a : List Literal)
    (ha : UnitsSat v a) (h : propagate f a hints = true) : False := by
  induction hints generalizing a with
  | nil => simp [propagate] at h
  | cons i hints ih =>
    by_cases hi : i < f.size
    · have hc : ClauseSat v f[i] := hf f[i] (by simp)
      have hr := residual_sat ha hc
      cases he : residual a f[i] with
      | nil => simp [he, ClauseSat] at hr
      | cons l ls =>
        cases ls with
        | nil =>
          have hl : Holds v l := by simpa [he, ClauseSat] using hr
          have hnext : propagate f (l :: a) hints = true := by
            simpa [propagate, hi, he] using h
          apply ih (l :: a) ?_ hnext
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl
          · exact ha x hx
        | cons l' ls => simp [propagate, hi, he] at h
    · simp [propagate, hi] at h

def rup (f : Array Clause) (c : Clause) (hints : List Nat) : Bool :=
  propagate f (c.map negate) hints

theorem rup_sound {v : Nat → Bool} {f : Array Clause} {c : Clause}
    {hints : List Nat} (hf : FormulaSat v f) (h : rup f c hints = true) :
    ClauseSat v c := by
  by_contra hn
  have ha : UnitsSat v (c.map negate) := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨m, hm, rfl⟩
    apply (holds_negate v m).mpr
    intro hv
    exact hn ⟨m, hm, hv⟩
  exact propagate_sound hf hints (c.map negate) ha h

structure Step where
  clause : Clause
  hints : List Nat

def check (f : Array Clause) : List Step → Bool
  | [] => false
  | s :: steps =>
    if rup f s.clause s.hints then
      if s.clause.isEmpty then true else check (f.push s.clause) steps
    else false

theorem check_sound {v : Nat → Bool} (steps : List Step) (f : Array Clause)
    (hf : FormulaSat v f) (h : check f steps = true) : False := by
  induction steps generalizing f with
  | nil => simp [check] at h
  | cons s steps ih =>
    by_cases hs : rup f s.clause s.hints = true
    · have hc := rup_sound hf hs
      cases he : s.clause with
      | nil => simp [he, ClauseSat] at hc
      | cons l ls =>
        have hnext : check (f.push s.clause) steps = true := by
          have hparts : rup f (l :: ls) s.hints = true ∧
              check (f.push (l :: ls)) steps = true := by
            simpa [check, he] using h
          simpa [he] using hparts.2
        apply ih (f.push s.clause) ?_ hnext
        intro c hm
        rcases Array.mem_push.mp hm with hm | rfl
        · exact hf c hm
        · exact hc
    · simp [check, hs] at h

theorem formulaSat_of_cnfSat {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (h : Std.Sat.CNF.Sat v f) : FormulaSat v f.clauses := by
  have hAll : ∀ i (hi : i < f.clauses.size),
      Std.Sat.CNF.Clause.eval v f.clauses[i] = true := by
    simpa only [Std.Sat.CNF.Sat, Std.Sat.CNF.eval, Array.all_eq_true] using h
  intro c hc
  rcases Array.mem_iff_getElem.mp hc with ⟨i, hi, he⟩
  have hv := hAll i hi
  rw [he] at hv
  simpa [Std.Sat.CNF.Clause.eval, ClauseSat, Holds, List.any_eq_true] using hv

theorem cnf_excludes {v : Nat → Bool} {f : Std.Sat.CNF Nat} {steps : List Step}
    (h : check f.clauses steps = true) (hv : Std.Sat.CNF.Sat v f) : False :=
  check_sound steps f.clauses (formulaSat_of_cnfSat hv) h

def smokeFormula : Std.Sat.CNF Nat := { clauses := #[[(0, true)], [(0, false)]] }
def smokeProof : List Step := [⟨[], [0, 1]⟩]

theorem smoke_checks : check smokeFormula.clauses smokeProof = true := by decide +kernel
theorem smoke_unsat (v : Nat → Bool) : ¬ Std.Sat.CNF.Sat v smokeFormula :=
  fun h => cnf_excludes smoke_checks h

end W40PureRUP

#print axioms W40PureRUP.check_sound
#print axioms W40PureRUP.smoke_checks
#print axioms W40PureRUP.smoke_unsat
