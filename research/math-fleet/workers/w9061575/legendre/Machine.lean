import Numbers

namespace A257926Finite.Legendre

namespace Machine

def modulus : ℕ := 4294967296
def radix : ℕ := 4398046511104
def xBound : ℕ := 536870912
def aBound : ℕ := 2048

/-- Encode a single signed request. Both signs use a nonzero digit. -/
def job (a x sign : ℕ) : ℕ := 1 + x + xBound * (a + aBound * sign)

def initial (a x : ℕ) : ℕ := modulus * job a x 0

def leaf (acc tail sign value : ℕ) : ℕ :=
  let delta := if sign = 0 then value else modulus - value % modulus
  (acc + delta) % modulus + modulus * tail

def children (acc tail a x sign p : ℕ) : ℕ :=
  acc + modulus * (job (a-1) (x/p) (1-sign) + radix * (job (a-1) x sign + radix * tail))

def transition (small : ℕ → ℕ) (acc tail a x sign : ℕ) : ℕ :=
  if a = 0 then leaf acc tail sign (wheel x)
  else if x = 0 then leaf acc tail sign 0
  else
    let p := cutoff a
    if x ≤ p then leaf acc tail sign 1
    else if x < 200000 ∧ x ≤ p*p then leaf acc tail sign (small x + 1 - (a+5))
    else children acc tail a x sign p

def unpackStep (small : ℕ → ℕ) (word : ℕ) : ℕ :=
  let stack := word / modulus
  if stack = 0 then word
  else
    let code := stack % radix - 1
    let x := code % xBound
    let hi := code / xBound
    transition small (word % modulus) (stack / radix) (hi % aBound) x (hi / aBound)

/-- The constructor match forces the predecessor transition to a numeral before
    projecting any field, so separate projections do not replay its calculation. -/
def step (small : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => unpackStep small (n+1)

def run (small : ℕ → ℕ) (steps word : ℕ) : ℕ :=
  Nat.rec word (fun _ w => step small w) steps

end Machine

end A257926Finite.Legendre
