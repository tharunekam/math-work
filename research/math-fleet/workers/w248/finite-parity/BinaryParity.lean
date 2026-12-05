import Std

namespace CayleyGrowth.BinaryParity

/-- The four entries of a matrix over the two-element field, in row-major order. -/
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

/-- The three even matrices represent the identity and the two three-cycles on
the three nonzero vectors of the binary plane. -/
def odd (u : Matrix2) : Bool :=
  !(u == identity || u == identity.leftT.leftS || u == identity.leftS.leftT)

theorem toggles_and_preserves (u : Matrix2) (hu : u.nonsingular = true) :
    u.leftS.nonsingular = true ∧ u.leftT.nonsingular = true ∧
    odd u.leftS = !(odd u) ∧ odd u.leftT = !(odd u) := by
  obtain ⟨a,b,c,d⟩ := u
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
  | k + 1 => !(parity k)

theorem evaluate_parity (w : List Letter) :
    (evaluate w).nonsingular = true ∧ odd (evaluate w) = parity w.length := by
  induction w with
  | nil => decide
  | cons letter rest ih =>
    have ht := toggles_and_preserves (evaluate rest) ih.1
    cases letter with
    | S => exact ⟨ht.1, ht.2.2.1.trans (congrArg Bool.not ih.2)⟩
    | T => exact ⟨ht.2.1, ht.2.2.2.trans (congrArg Bool.not ih.2)⟩

theorem parity_eq_iff_mod_two (a b : Nat) : parity a = parity b ↔ a % 2 = b % 2 := by
  have elim : ∀ k, parity k = decide (k % 2 = 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [parity, ih]
      by_cases hk : k % 2 = 1
      · have hn : (k+1) % 2 ≠ 1 := by omega
        simp [hk, hn]
      · have hn : (k+1) % 2 = 1 := by omega
        simp [hk, hn]
  rw [elim, elim]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp [ha,hb] <;> omega

/-- Every word with a given binary matrix endpoint has the same parity. -/
theorem equal_endpoints_length_parity {u v : List Letter} (h : evaluate u = evaluate v) :
    u.length % 2 = v.length % 2 := by
  apply (parity_eq_iff_mod_two _ _).mp
  rw [← (evaluate_parity u).2, ← (evaluate_parity v).2, h]

end CayleyGrowth.BinaryParity

#print axioms CayleyGrowth.BinaryParity.toggles_and_preserves
#print axioms CayleyGrowth.BinaryParity.evaluate_parity
#print axioms CayleyGrowth.BinaryParity.equal_endpoints_length_parity
