import FoldRank

namespace A257926Finite.Legendre.FoldStrict

/-- Force a kernel numeral before placing it in the optional arithmetic accumulator. -/
def packed : ℕ → Option ℕ
  | 0 => some 0
  | n+1 => some (n+1)

theorem packed_eq (n : ℕ) : packed n = some n := by cases n <;> rfl

def collect (f : ℕ → Option ℕ) (s : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n+1 =>
    match f (s+n), collect f s n with
    | some v, some u => packed (u+v)
    | _, _ => none

theorem collect_eq (f : ℕ → Option ℕ) (s n : ℕ) :
    collect f s n = FoldRank.collect f s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [collect,FoldRank.collect,ih]
    cases f (s+n) <;> cases FoldRank.collect f s n <;> simp only [packed_eq]

def eval (small : ℕ → ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, a, x => Machine.fixedTerminal small a x
  | d+1, a, x =>
    match Machine.fixedTerminal small a x with
    | some v => packed v
    | none =>
      match collect (fun j => eval small d j (x/cutoff (j+1))) 0 a with
      | none => none
      | some v => packed (wheel x-v)

theorem eval_eq (small : ℕ → ℕ) (d a x : ℕ) :
    eval small d a x = FoldRank.eval small d a x := by
  induction d generalizing a x with
  | zero => rfl
  | succ d ih =>
    simp only [eval,FoldRank.eval,collect_eq,ih]
    cases Machine.fixedTerminal small a x with
    | some v => exact packed_eq v
    | none =>
      cases FoldRank.collect (fun j => FoldRank.eval small d j (x/cutoff (j+1))) 0 a with
      | none => rfl
      | some v => exact packed_eq (wheel x-v)

theorem tested {x s n v : ℕ} (h : x < Machine.xBound ∧ s+n ≤ 1868 ∧
    collect (fun j => eval ShortPi.inclusive 3 j (x/cutoff (j+1))) s n = some v) :
    FoldRank.Packet x s n v := by
  apply FoldRank.tested
  simpa only [collect_eq,eval_eq] using h

end A257926Finite.Legendre.FoldStrict
