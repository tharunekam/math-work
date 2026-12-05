import Symmetry
namespace W386LexClauses
open W386Symmetry

def bit : List Bool → Nat → Bool
  | [], _ => false
  | a::_, 0 => a
  | _::xs, n+1 => bit xs n

def eqPrefix : List Bool → List Bool → Nat → Bool
  | _, _, 0 => true
  | a::as, b::bs, n+1 => (a == b) && eqPrefix as bs n
  | _, _, _+1 => false

theorem next_order (xs ys : List Bool) (n : Nat) (len : xs.length = ys.length)
    (lex : LexOK xs ys = true) (eq : eqPrefix xs ys n = true) :
    bit xs n = false ∨ bit ys n = true := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp [bit]
    | cons a as =>
      cases ys with
      | nil => simp at len
      | cons b bs =>
        cases a <;> cases b <;> simp_all [bit,LexOK]
  | succ n ih =>
    cases xs with
    | nil => simp [bit]
    | cons a as =>
      cases ys with
      | nil => simp at len
      | cons b bs =>
        obtain ⟨same,rest⟩ : a=b ∧ eqPrefix as bs n=true := by simpa [eqPrefix] using eq
        subst b
        exact ih as bs (by simpa using len) (by simpa [LexOK] using lex) rest

theorem next_equal (xs ys : List Bool) (n : Nat) (bound : n < xs.length) (len : xs.length = ys.length)
    (eq : eqPrefix xs ys n = true) (same : bit xs n = bit ys n) :
    eqPrefix xs ys (n+1) = true := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp at bound
    | cons a as =>
      cases ys with
      | nil => simp at len
      | cons b bs => simpa [eqPrefix,bit] using same
  | succ n ih =>
    cases xs with
    | nil => simp at bound
    | cons a as =>
      cases ys with
      | nil => simp at len
      | cons b bs =>
        obtain ⟨ab,rest⟩ : a=b ∧ eqPrefix as bs n=true := by simpa [eqPrefix] using eq
        subst b
        have l : as.length = bs.length := by simpa using len
        have z : n < as.length := Nat.lt_of_succ_lt_succ (by simpa using bound)
        have next := ih as bs z l rest (by simpa [bit] using same)
        simpa [eqPrefix] using next

theorem clauses (xs ys : List Bool) (n : Nat) (bound : n < xs.length) (len : xs.length = ys.length)
    (lex : LexOK xs ys = true) :
    (eqPrefix xs ys n = false ∨ bit xs n = false ∨ bit ys n = true) ∧
    (eqPrefix xs ys n = false ∨ bit xs n = true ∨ bit ys n = true ∨ eqPrefix xs ys (n+1) = true) ∧
    (eqPrefix xs ys n = false ∨ bit xs n = false ∨ bit ys n = false ∨ eqPrefix xs ys (n+1) = true) := by
  cases he : eqPrefix xs ys n with
  | false => simp
  | true =>
    have order := next_order xs ys n len lex he
    have step := next_equal xs ys n bound len he
    cases hx : bit xs n <;> cases hy : bit ys n <;> simp_all
end W386LexClauses
#print axioms W386LexClauses.clauses

