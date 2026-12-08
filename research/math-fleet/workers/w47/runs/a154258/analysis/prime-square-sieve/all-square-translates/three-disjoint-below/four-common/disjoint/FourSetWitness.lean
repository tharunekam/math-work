import FourSetSeparation
import AdjacentEightKernel

namespace A154258.FourSetSeparation

def Arithmetic (m : ℕ) (k : Fin 4) (p i j : ℕ) : Prop :=
  p%2=1 ∧ 1 < i ∧ 1 < j ∧ (Nat.fastFib i % 2=1 ∨ Nat.fastFib j % 2=1) ∧
    p+Nat.fastFib i+(Nat.fastFib j)^2=m^2+off k

instance (m : ℕ) (k : Fin 4) (p i j : ℕ) : Decidable (Arithmetic m k p i j) := by
  unfold Arithmetic
  infer_instance

theorem positive {m p : ℕ} {k : Fin 4} (i j : ℕ) (prime : p.Prime)
    (pass : Arithmetic m k p i j) : W m k p := by
  obtain ⟨odd,hi,hj,par,eq⟩ := pass
  simp only [Nat.fastFib_eq] at par eq
  exact ⟨prime,Nat.odd_iff.mpr odd,i,j,hi,hj,par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,eq⟩

theorem overlap {m p : ℕ} {k l : Fin 4} (kl : k ≠ l) (a : W m k p) (b : W m l p) :
    ¬ NoShared m := fun h => kl (h p k l a b)

def FourNonempty (m : ℕ) : Prop := ∀ k : Fin 4, ∃ p, W m k p

#print axioms positive
#print axioms overlap
end A154258.FourSetSeparation
