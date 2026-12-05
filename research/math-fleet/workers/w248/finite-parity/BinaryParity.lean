import Std

namespace CayleyGrowth.BinaryParity

structure Matrix2 where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def Matrix2.nonsingular (u : Matrix2) : Bool :=
  (u.a && u.d) ^^ (u.b && u.c)

def Matrix2.leftS (u : Matrix2) : Matrix2 :=
  ⟨u.c, u.d, u.a, u.b⟩

def Matrix2.leftT (u : Matrix2) : Matrix2 :=
  ⟨u.a ^^ u.c, u.b ^^ u.d, u.c, u.d⟩

def identity : Matrix2 := ⟨true, false, false, true⟩

/-- The identity and the two three-cycles on the nonzero vectors are the even elements. -/
def odd (u : Matrix2) : Bool :=
  !(u == identity || u == identity.leftT.leftS || u == identity.leftS.leftT)

theorem toggles_and_preserves (u : Matrix2) (hu : u.nonsingular = true) :
    u.leftS.nonsingular = true ∧ u.leftT.nonsingular = true ∧
    odd u.leftS = !(odd u) ∧ odd u.leftT = !(odd u) := by
  obtain ⟨a, b, c, d⟩ := u
  revert hu
  cases a <;> cases b <;> cases c <;> cases d <;> decide

inductive Letter | S | T
  deriving DecidableEq

def evaluate : List Letter → Matrix2
  | [] => identity
  | .S :: rest => (evaluate rest).leftS
  | .T :: rest => (evaluate rest).leftT

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

theorem evaluate_parity (w : List Letter) :
    (evaluate w).nonsingular = true ∧ odd (evaluate w) = parity w.length := by
  induction w with
  | nil => decide
  | cons a rest ih =>
    have ht := toggles_and_preserves (evaluate rest) ih.1
    cases a with
    | S => exact ⟨ht.1, ht.2.2.1.trans (congrArg Bool.not ih.2)⟩
    | T => exact ⟨ht.2.1, ht.2.2.2.trans (congrArg Bool.not ih.2)⟩

theorem equal_endpoints_length_parity {u v : List Letter} (h : evaluate u = evaluate v) :
    parity u.length = parity v.length := by
  rw [← (evaluate_parity u).2, ← (evaluate_parity v).2, h]

end CayleyGrowth.BinaryParity

#print axioms CayleyGrowth.BinaryParity.toggles_and_preserves
#print axioms CayleyGrowth.BinaryParity.evaluate_parity
#print axioms CayleyGrowth.BinaryParity.equal_endpoints_length_parity
