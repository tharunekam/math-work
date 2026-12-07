import HeptagonCycle
import HeptagonEuclidean

namespace Erdos132.HeptagonAxis
open Finset

/-- The exact upper triangular word 001221102122120102001 from the four-colour
catalogue row 5483, with 3 reserved for the diagonal. -/
def graph5483 (i j : Fin 7) : Nat :=
  match i.val,j.val with
  | 0, 0 => 3
  | 0, 1 => 0
  | 0, 2 => 0
  | 0, 3 => 1
  | 0, 4 => 2
  | 0, 5 => 2
  | 0, 6 => 1
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 1
  | 1, 3 => 0
  | 1, 4 => 2
  | 1, 5 => 1
  | 1, 6 => 2
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 3
  | 2, 3 => 2
  | 2, 4 => 1
  | 2, 5 => 2
  | 2, 6 => 0
  | 3, 0 => 1
  | 3, 1 => 0
  | 3, 2 => 2
  | 3, 3 => 3
  | 3, 4 => 1
  | 3, 5 => 0
  | 3, 6 => 2
  | 4, 0 => 2
  | 4, 1 => 2
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 3
  | 4, 5 => 0
  | 4, 6 => 0
  | 5, 0 => 2
  | 5, 1 => 1
  | 5, 2 => 2
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 3
  | 5, 6 => 1
  | 6, 0 => 1
  | 6, 1 => 2
  | 6, 2 => 0
  | 6, 3 => 2
  | 6, 4 => 0
  | 6, 5 => 1
  | 6, 6 => 3
  | _, _ => 3

def cycleOrder (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 4
  | 5 => 6
  | 6 => 2
  | _ => 0

private theorem cycleOrder_inj : Function.Injective cycleOrder := by
  exact (by decide +kernel : ∀ a b : Fin 7, cycleOrder a=cycleOrder b → a=b)
private theorem cycle_edge : ∀ i : Fin 7,
    graph5483 (cycleOrder (i+1)) (cycleOrder i)=0 := by decide +kernel

private theorem row_sum (v : Nat → ℝ) (i : Fin 7) :
    (∑ j : Fin 7, v (graph5483 (cycleOrder i) (cycleOrder j))) =
    ∑ j : Fin 7, v (graph5483 (cycleOrder 0) (cycleOrder j)) := by
  fin_cases i <;> norm_num [graph5483,cycleOrder,Fin.sum_univ_succ] <;> ring

private theorem cyclic_succ (k : ℕ) : cyclic7 (k+1)=cyclic7 k+1 := by
  apply Fin.ext
  change (k+1)%7=(k%7+1)%7
  omega

/-- Any Euclidean five-distance set containing a labelled copy of catalogue
entry 5483 has at most eight sites. Only its actual colour equalities are used. -/
theorem contains_5483_le_eight (A : Finset ℂ) (f : Fin 7 → ℂ)
    (injective : Function.Injective f) (contained : ∀ i, f i∈A)
    (length : Nat → ℝ)
    (matches : ∀ i j : Fin 7, i≠j →
       Complex.normSq (f i-f j)=length (graph5483 i j))
    (S : Finset ℝ) (small : S.card≤5)
    (distances : ∀ x∈A, ∀ y∈A, x≠y → Complex.normSq (x-y)∈S) :
    A.card≤8 := by
  classical
  let g := fun i => f (cycleOrder i)
  let v := fun n => if n=3 then 0 else length n
  have diag : ∀ i : Fin 7, graph5483 i i=3 := by decide +kernel
  have off : ∀ i j : Fin 7, i≠j → graph5483 i j≠3 := by decide +kernel
  have eq (i j : Fin 7) : Complex.normSq (g i-g j)=v (graph5483 (cycleOrder i) (cycleOrder j)) := by
    by_cases e : i=j
    · subst j
      simp [diag,v]
    have n := cycleOrder_inj.ne e
    simpa [g,v,off _ _ n] using matches _ _ n
  have same (i : Fin 7) : (∑ j, Complex.normSq (g i-g j))=∑ j, Complex.normSq (g 0-g j) := by
    simp only [eq]
    exact row_sum v i
  have sides (k : ℕ) : Complex.normSq (g (cyclic7 (k+1))-g (cyclic7 k))=
      Complex.normSq (g (cyclic7 1)-g (cyclic7 0)) := by
    have one : cyclic7 1=cyclic7 0+1 := cyclic_succ 0
    rw [eq,eq,cyclic_succ,one,cycle_edge,cycle_edge]
  obtain ⟨o,w,z,nonzero,period,simple,coordinates⟩ :=
    cycle_is_regular g (injective.comp cycleOrder_inj) same sides
  apply contains_regular_le_eight period simple A o w nonzero _ S small distances
  intro i
  rw [←coordinates]
  exact contained _

end Erdos132.HeptagonAxis
#print axioms Erdos132.HeptagonAxis.contains_5483_le_eight
