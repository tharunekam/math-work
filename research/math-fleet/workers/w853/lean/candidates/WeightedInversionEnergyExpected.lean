import OMAStatements.S_oeis_a085807

def W853Expected : Prop :=
  ∀ (E : ℤ → List ℤ → ℤ) (I : List ℤ → ℤ),
    (∀ i, E i [] = 0) →
    (∀ i a l, E i (a :: l) = (a - i)^2 + E (i + 1) l) →
    I [] = 0 →
    (∀ a l, I (a :: l) = (l.map (fun b => max (a - b) 0)).sum + I l) →
    ∀ (l l' : List ℤ), l.Perm l' → ∀ i, E i l - 2 * I l = E i l' - 2 * I l'
