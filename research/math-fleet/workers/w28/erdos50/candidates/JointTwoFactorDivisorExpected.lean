import Mathlib

def W28Expected : Prop :=
  ∀ (L A E p r : ℤ), 0 < L → 0 < A → |E| < min L A →
    2 ≤ p → 2 ≤ r → L * (p-1) * (r-1) = A*p*r + E →
    let Q := L-A
    let M := L*A + Q*E
    Q ≠ 0 ∧ 0 < M ∧ (Q*p-L) * (Q*r-L) = M ∧
      (Q*p-L) ∣ M ∧ ∀ p' : ℤ, Q*p-L = Q*p'-L → p=p'
