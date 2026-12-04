import PRows

namespace W40PackedBoard

def run (cs : List (List Lit)) (u : Nat) : Nat → Board → Board
  | 0, a => a
  | n+1, a => run cs u n (sweep cs u a)

theorem run_good {v : Nat → Bool} {row u : Nat} (cs : List (List Lit)) (n : Nat)
    (a : Board) (hg : Good v row a) (hf : ∀ c ∈ cs, modelsClause v c) :
    Good v row (run cs u n a) := by
  induction n generalizing a with
  | zero => exact hg
  | succ n ih => exact ih _ (sweep_good cs a hg hf)

def conflicts (a : Board) : Nat → Nat
  | 0 => 0
  | n+1 => conflicts a n ||| conflict a n

theorem conflicts_clear {v : Nat → Bool} {row : Nat} {a : Board} (hg : Good v row a)
    (n : Nat) : (conflicts a n).testBit row = false := by
  induction n with
  | zero => simp [conflicts]
  | succ n ih => simp [conflicts, ih, conflict_clear hg]

/-- Simultaneous unit propagation for every path in the certificate tree. -/
def check (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat) : Bool :=
  let u := 2^t.count-1
  (conflicts (run cs u rounds (seed t nvars)) nvars &&& u) == u

theorem check_sound (t : Tree) (cs : List (List Lit)) (nvars rounds : Nat)
    (verified : check t cs nvars rounds = true) (v : Nat → Bool)
    (hf : ∀ c ∈ cs, modelsClause v c) : False := by
  let u := 2^t.count-1
  let a := run cs u rounds (seed t nvars)
  have hg : Good v (t.row v) a := run_good cs rounds _ (seed_good t nvars v) hf
  have h0 := conflicts_clear hg nvars
  have h1 : u.testBit (t.row v) = true := by simpa [u] using t.row_lt v
  have he : (conflicts a nvars &&& u) = u := by
    simpa only [check, a, u, beq_iff_eq] using verified
  have hbit := congrArg (fun s : Nat => s.testBit (t.row v)) he
  simp [Nat.testBit_and, h0, h1] at hbit

end W40PackedBoard

#print axioms W40PackedBoard.check_sound
