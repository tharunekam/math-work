module
prelude
public import Std.Sat.CNF.Basic

@[expose] public section

namespace W868.UnitPropagation

open Std.Sat

abbrev Clause := CNF.Clause Nat

/-- Each recorded variable already has the indicated value. -/
def Agrees (a : Nat → Bool) (facts : Clause) : Prop :=
  ∀ l ∈ facts, a l.1 = l.2

def opposite (l : Nat × Bool) : Nat × Bool := (l.1, !l.2)

/-- Remove those literals already known to be false. -/
def remaining (facts c : Clause) : Clause :=
  c.filter fun l => !facts.contains (opposite l)

/-- A successful trace ends in a conflict. Each intermediate hint must
have a single surviving literal, which is then recorded as true. -/
def conflict (facts : Clause) : List Clause → Bool
  | [] => false
  | hint :: tail =>
    match remaining facts hint with
    | [] => true
    | [l] => conflict (l :: facts) tail
    | _ => false

def rup (target : Clause) (hints : List Clause) : Bool :=
  conflict (target.map opposite) hints

private theorem remaining_true (a : Nat → Bool) (facts c : Clause)
    (hf : Agrees a facts) (hc : c.eval a = true) : (remaining facts c).eval a = true := by
  obtain ⟨l, hl, good⟩ := List.any_eq_true.mp hc
  have av : a l.1 = l.2 := by simpa using good
  have no : opposite l ∉ facts := by
    intro h
    have bad := hf _ h
    rcases l with ⟨v, b⟩
    cases b <;> simp_all [opposite]
  apply List.any_eq_true.mpr
  exact ⟨l, List.mem_filter.mpr ⟨hl, by simpa using no⟩, good⟩

private theorem conflict_sound (a : Nat → Bool) (hints : List Clause) :
    ∀ facts, Agrees a facts → (∀ c ∈ hints, c.eval a = true) → conflict facts hints = false := by
  induction hints with
  | nil => intro facts _ _; rfl
  | cons c cs ih =>
    intro facts hf holds
    have hc := remaining_true a facts c hf (holds c (by simp))
    cases he : remaining facts c with
    | nil => simp [he] at hc
    | cons l rest =>
      cases rest with
      | nil =>
        have hv : a l.1 = l.2 := by simpa [he] using hc
        simp only [conflict, he]
        apply ih
        · intro z hz
          rcases List.mem_cons.mp hz with hz | hz
          · subst z; exact hv
          · exact hf _ hz
        · intro d hd
          exact holds _ (List.mem_cons_of_mem _ hd)
      | cons x xs => simp [conflict, he]

/-- A checked RUP step is entailed by its hints under every assignment. -/
theorem rup_sound (target : Clause) (hints : List Clause) (check : rup target hints = true)
    (a : Nat → Bool) (holds : ∀ c ∈ hints, c.eval a = true) : target.eval a = true := by
  cases h : target.eval a with
  | true => rfl
  | false =>
    exfalso
    have hf : Agrees a (target.map opposite) := by
      intro l hl
      obtain ⟨⟨v,b⟩, hv, rfl⟩ := List.mem_map.mp hl
      have bad := List.any_eq_false.mp h (v,b) hv
      cases b <;> cases hab : a v <;> simp_all [opposite]
    have no := conflict_sound a hints _ hf holds
    exact Bool.false_ne_true (no.symm.trans check)

end W868.UnitPropagation

#print axioms W868.UnitPropagation.rup_sound

namespace W868.UnitPropagation

open Std.Sat

structure Rule where
  target : Clause
  /-- Zero-based indices into the input followed by preceding derived clauses. -/
  hints : List Nat

/-- A missing hint is a tautology, hence cannot create a false conflict. -/
def readHint (db : Array Clause) (i : Nat) : Clause :=
  if h : i < db.size then db[i] else [(0,true),(0,false)]

def verify (db : Array Clause) : List Rule → Bool
  | [] => false
  | r :: rs =>
    if rup r.target (r.hints.map (readHint db)) then
      match r.target with
      | [] => true
      | _ :: _ => verify (db.push r.target) rs
    else false

private theorem read_true (a : Nat → Bool) (db : Array Clause)
    (sat : ∀ c ∈ db, c.eval a = true) (i : Nat) : (readHint db i).eval a = true := by
  unfold readHint
  split
  next hi => exact sat _ (Array.getElem_mem hi)
  next _ => cases h : a 0 <;> simp [h]

private theorem verify_false (a : Nat → Bool) (rs : List Rule) :
    ∀ db, (∀ c ∈ db, c.eval a = true) → verify db rs = false := by
  induction rs with
  | nil => intro db _; rfl
  | cons r rs ih =>
    intro db sat
    rw [verify]
    split
    next check =>
      have good := rup_sound r.target (r.hints.map (readHint db)) check a (by
        intro c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        exact read_true a db sat i)
      cases h : r.target with
      | nil => simp [h] at good
      | cons l ls =>
        apply ih
        exact Array.forall_mem_push.mpr ⟨h ▸ good, sat⟩
    next _ => rfl

theorem unsat_of_verify (f : CNF Nat) (rs : List Rule) (check : verify f.clauses rs = true) :
    f.Unsat := by
  intro a
  cases h : f.eval a with
  | false => rfl
  | true =>
    exfalso
    have no := verify_false a rs f.clauses (Array.all_eq_true'.mp h)
    exact Bool.false_ne_true (no.symm.trans check)

end W868.UnitPropagation

#print axioms W868.UnitPropagation.unsat_of_verify
