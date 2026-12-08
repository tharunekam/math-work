import OMAStatements.S_oeis_a214294

namespace PentominoSigned

/-- Even coordinates carry weight one and odd coordinates carry weight minus one. -/
def paritySign (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

def rowWeight (k : Fin 3) (p : ℕ × ℕ) : ℤ :=
  if p.1 % 3 = k.val then paritySign p.2 else 0

def colWeight (k : Fin 3) (p : ℕ × ℕ) : ℤ := rowWeight k p.swap

def weight (w : ℕ × ℕ → ℤ) (S : Finset (ℕ × ℕ)) : ℤ := ∑ p ∈ S, w p

end PentominoSigned
