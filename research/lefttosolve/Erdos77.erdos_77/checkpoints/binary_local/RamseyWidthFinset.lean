import RamseyWidthPieces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77Modular

open Erdos77AdaptiveTwins (sumN)

private theorem sum_agree (n : ℕ) (f g : ℕ→ℕ) (eq : ∀i,i<n → f i=g i) :
    sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,ih (fun i hi => eq i (by omega)),eq n (by omega)]

theorem fnSum_eq_univ (n : ℕ) (f : Fin n→ℕ) : fnSum n f=∑i,f i := by
  induction n with
  | zero => simp [fnSum,sumN]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,←ih (fun i => f i.castSucc)]
    unfold fnSum
    rw [sumN]
    congr 1
    · apply sum_agree
      intro i hi
      simp [hi,Nat.lt_succ_of_lt hi]
    · simp [Fin.last]


noncomputable def cliqueWeight (B : Block) : ℕ := maxSize B true*maxSize B false

/-- The sum of the child weight products along a monochromatic clique
of the quotient is at most the parent's weight product. -/
theorem weighted_clique_budget {n : ℕ} (B : Fin n→Block) (H : Fin n→Fin n→Bool)
    (c : Bool) (S : Finset (Fin n))
    (mono : ∀i∈S,∀j∈S,i≠j → H i j=c) :
    (∑i∈S,cliqueWeight (B i))≤cliqueWeight (join n B H) := by
  classical
  let M : Fin n→Bool:=fun i => decide (i∈S)
  have actual : Erdos77AdaptiveTwins.Clique H c M := by
    intro i j ne yes yes'
    exact mono i (of_decide_eq_true yes) j (of_decide_eq_true yes') ne
  have raw:=quotient_budget n B H c M actual
  rw [fnSum_eq_univ] at raw
  have cap : (∑i∈S,maxSize (B i) c)≤maxSize (join n B H) c := by
    simpa [M,Finset.sum_ite_mem_eq] using raw
  cases c with
  | false =>
    calc
      (∑i∈S,cliqueWeight (B i))≤∑i∈S,maxSize (join n B H) true*maxSize (B i) false :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (child_bound B H i true))
      _ = maxSize (join n B H) true*(∑i∈S,maxSize (B i) false) := (Finset.mul_sum _ _ _).symm
      _ ≤ cliqueWeight (join n B H) := Nat.mul_le_mul_left _ cap
  | true =>
    calc
      (∑i∈S,cliqueWeight (B i))≤∑i∈S,maxSize (B i) true*maxSize (join n B H) false :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (child_bound B H i false))
      _ = (∑i∈S,maxSize (B i) true)*maxSize (join n B H) false := (Finset.sum_mul _ _ _).symm
      _ ≤ cliqueWeight (join n B H) := Nat.mul_le_mul_right _ cap

end Erdos77Modular

#print axioms Erdos77Modular.fnSum_eq_univ
#print axioms Erdos77Modular.weighted_clique_budget
