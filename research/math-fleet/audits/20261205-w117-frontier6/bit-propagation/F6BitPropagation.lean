import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas

namespace Green17FastPropagation

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

structure Marks where
  red : Nat
  blue : Nat

def Marks.correct (s : Marks) (f : Nat → Bool) : Prop :=
  (∀ i, s.red.testBit i = true → f i = true) ∧
  (∀ i, s.blue.testBit i = true → f i = false)

def Marks.empty : Marks := ⟨0, 0⟩

def Marks.remember (s : Marks) (l : Lit) : Marks :=
  if l.2 then ⟨s.red ||| 2 ^ l.1, s.blue⟩ else ⟨s.red, s.blue ||| 2 ^ l.1⟩

def Marks.compatible (s : Marks) (l : Lit) : Bool :=
  if l.2 then !s.blue.testBit l.1 else !s.red.testBit l.1

theorem empty_correct (f : Nat → Bool) : Marks.empty.correct f := by
  constructor <;> intro i h <;> simp [Marks.empty] at h

private theorem addBit_correct (m v : Nat) (b : Bool) (f : Nat → Bool)
    (valid : ∀ i, m.testBit i = true → f i = b) (hv : f v = b) :
    ∀ i, (m ||| 2 ^ v).testBit i = true → f i = b := by
  intro i hi
  rw [Nat.testBit_or, Nat.testBit_two_pow] at hi
  rcases Bool.or_eq_true_iff.mp hi with old | newBit
  · exact valid i old
  · have he : v = i := of_decide_eq_true newBit
    exact he ▸ hv

theorem remember_correct (s : Marks) (f : Nat → Bool) (l : Lit)
    (valid : s.correct f) (assigned : f l.1 = l.2) : (s.remember l).correct f := by
  rcases l with ⟨v, b⟩
  cases b with
  | false => exact ⟨valid.1, addBit_correct s.blue v false f valid.2 assigned⟩
  | true => exact ⟨addBit_correct s.red v true f valid.1 assigned, valid.2⟩

theorem compatible_of_satisfied (s : Marks) (f : Nat → Bool) (l : Lit)
    (valid : s.correct f) (assigned : f l.1 = l.2) : s.compatible l = true := by
  rcases l with ⟨v, b⟩
  cases b with
  | false =>
    change (!(s.red.testBit v)) = true
    cases h : s.red.testBit v with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((valid.1 v h).symm.trans assigned))
  | true =>
    change (!(s.blue.testBit v)) = true
    cases h : s.blue.testBit v with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((valid.2 v h).symm.trans assigned))

def seed : List Lit → Marks
  | [] => Marks.empty
  | l :: rest => (seed rest).remember l

theorem seed_correct (cube : List Lit) (f : Nat → Bool)
    (cubeSat : ∀ l ∈ cube, f l.1 = l.2) : (seed cube).correct f := by
  induction cube with
  | nil => exact empty_correct f
  | cons l rest ih =>
    apply remember_correct
    · apply ih
      intro x hx
      exact cubeSat x (List.mem_cons_of_mem l hx)
    · exact cubeSat l List.mem_cons_self

def check (s : Marks) : List Clause → Bool
  | [] => false
  | c :: rest =>
    match c.filter (s.compatible ·) with
    | [] => true
    | [l] => check (s.remember l) rest
    | _ => false

theorem check_contradiction (rows : List Clause) (f : Nat → Bool) (s : Marks)
    (valid : s.correct f) (satisfied : ∀ c ∈ rows, ∃ l ∈ c, f l.1 = l.2)
    (checked : check s rows = true) : False := by
  induction rows generalizing s with
  | nil => simp [check] at checked
  | cons c rest ih =>
    obtain ⟨l, hl, hf⟩ := satisfied c List.mem_cons_self
    have hm : l ∈ c.filter (s.compatible ·) :=
      List.mem_filter.mpr ⟨hl, compatible_of_satisfied s f l valid hf⟩
    cases rem : c.filter (s.compatible ·) with
    | nil =>
      rw [rem] at hm
      cases hm
    | cons u us =>
      cases us with
      | nil =>
        have same : l = u := by simpa [rem] using hm
        have hu : f u.1 = u.2 := same ▸ hf
        have tail : ∀ r ∈ rest, ∃ p ∈ r, f p.1 = p.2 := by
          intro r hr
          exact satisfied r (List.mem_cons_of_mem c hr)
        exact ih (s.remember u) (remember_correct s f u valid hu) tail
          (by simpa only [check, rem] using checked)
      | cons v vs => simp only [check, rem, Bool.false_eq_true] at checked

#print axioms check_contradiction
end Green17FastPropagation
