import Machine

namespace A257926Finite.Legendre.Machine

def terminal (small : ℕ → ℕ) (a x : ℕ) : Option ℕ :=
  if a = 0 then some (wheel x)
  else if x = 0 then some 0
  else
    let p := cutoff a
    if x ≤ p then some 1
    else if x < 200000 ∧ x ≤ p*p then some (small x + 1 - (a+5))
    else none

def fusedTransition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  match terminal small a x with
  | some v => leaf acc tail sign v
  | none =>
    let p := cutoff a
    let y := x/p
    let j := a-1
    if a = 1 then leaf acc tail sign (wheel x - wheel y)
    else
      match terminal small j y with
      | none => children acc tail a x sign p
      | some v => leaf acc (job j x sign + radix*tail) (1-sign) v

def fusedUnpack (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let st := word / modulus
  if st = 0 then word
  else
    let code := st % radix - 1
    let hi := code / xBound
    fusedTransition small (word % modulus) (st / radix) (hi % aBound) (code % xBound) (hi / aBound)

def fusedStep (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fusedUnpack small (n+1)

def fusedRun (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => fusedStep small w) steps

end A257926Finite.Legendre.Machine
