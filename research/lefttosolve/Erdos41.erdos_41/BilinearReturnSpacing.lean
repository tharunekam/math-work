module
prelude
public import Init.Omega
public import Init.ByCases
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.BilinearReturnSpacing

/-- The quotient after enlarging the old image span to dimension n-1
has dimension e_n+1. The joint r quotient maps therefore constrain
the separation of two bounded-excess levels. -/
theorem separated {m n E : Nat} (w : Nat → Nat)
    (early : w m ≤ m+E) (late : w n ≤ n+E)
    (jump : w m<n → m ≤ (n-m)*(w n-(n-1)))
    (apart : m+E<n) : m ≤ (n-m)*(E+1) := by
  have pos : n>0 := by omega
  have d : w n-(n-1) ≤ E+1 := by omega
  exact Nat.le_trans (jump (by omega)) (Nat.mul_le_mul_left _ d)

/-- Distinct leaders of bounded-excess clusters in a single octave. -/
theorem leaders {M E : Nat} (a : Nat → Nat) (k : Nat)
    (first : M ≤ a 0) (last : a k ≤ 2*M)
    (steps : ∀ i, i<k → M ≤ (a (i+1)-a i)*(E+1))
    (ordered : ∀ i, i<k → a i ≤ a (i+1)) : k*M ≤ M*(E+1) := by
  have starts : ∀ i, i≤k → a 0 ≤ a i := by
    intro i hi
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans (ih (by omega)) (ordered i (by omega))
  have sum : ∀ i, i≤k → i*M ≤ (a i-a 0)*(E+1) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have step := steps i (by omega)
      have order := ordered i (by omega)
      have base := starts i (by omega)
      have len : a (i+1)-a i + (a i-a 0) ≤ a (i+1)-a 0 := by omega
      rw [Nat.succ_mul]
      calc
        i*M+M ≤ (a (i+1)-a i)*(E+1)+(a i-a 0)*(E+1) := by omega
        _ = (a (i+1)-a i + (a i-a 0))*(E+1) := (Nat.add_mul _ _ _).symm
        _ ≤ (a (i+1)-a 0)*(E+1) := Nat.mul_le_mul_right _ len
  exact Nat.le_trans (sum k (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))

end Erdos41.BilinearReturnSpacing
