import FastMachine

namespace A257926Finite.Legendre.Machine

/-- Inline a small, fixed prime cutoff while retaining early small-rank exits. -/
def nextFixed (small f : ℕ → ℕ) (j p x : ℕ) : ℕ :=
  f x - (terminal small j (x/p)).getD (f (x/p))

def fixedOne (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small wheel 0 13
def fixedTwo (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedOne small) 1 17
def fixedThree (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedTwo small) 2 19
def fixedFour (small : ℕ → ℕ) : ℕ → ℕ := nextFixed small (fixedThree small) 3 23

def fixedTerminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=
  match terminal small a x with
  | some v => some v
  | none =>
    match a with
    | 1 => some (fixedOne small x)
    | 2 => some (fixedTwo small x)
    | 3 => some (fixedThree small x)
    | 4 => some (fixedFour small x)
    | _ => none


def fixedTransition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  match fixedTerminal small a x with
  | some v => leaf acc tail sign v
  | none =>
    let p := cutoff a
    let y := x/p
    let j := a-1
    match fixedTerminal small j y with
    | none => children acc tail a x sign p
    | some v => leaf acc (job j x sign + radix*tail) (1-sign) v

def fixedUnpack (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let st := word / modulus
  if st = 0 then word
  else
    let code := st % radix - 1
    let hi := code / xBound
    fixedTransition small (word % modulus) (st / radix) (hi % aBound) (code % xBound) (hi / aBound)

def fixedStep (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fixedUnpack small (n+1)

def fixedRun (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => fixedStep small w) steps

end A257926Finite.Legendre.Machine
