import OMAStatements.S_oeis_a085807

open OMA.S_oeis_a085807
open scoped BigOperators

def W853Expected : Prop :=
  ∀ (n q base high : ℕ), 0 < q → q ≤ n + 1 → base ≤ high →
    matrixPerm (toeplitzMatrix (n+2) (fun d => if d=0 then 0 else if d=n+1 then high else base)) ≤
      matrixPerm (toeplitzMatrix (n+2) (fun d => if d=0 then 0 else if d=q then high else base))
