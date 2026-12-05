import WeightedChordWitness
import RegularSectorValues
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.SectorActualBudget

open Finset
open Erdos132.PolygonResiduePairs (Sector sectors fixedSector variableSector crossSector actualBudget)
open Erdos132.RegularChordOrder (sqChord count)
open Erdos132.RegularCyclotomicCosine (zeta)
open Erdos132.WeightedChordRows (internalRows crossRows axis)
open Erdos132.WeightedChordWitness (total inverseTotal)
open scoped Classical

noncomputable def blockTotal (n m p fixed : ℕ) (r w : ℝ) : ℕ :=
  internalRows fixed 1 w + internalRows (if fixed=n then m else n) r w + crossRows n m p r 1 w

private theorem list_range_fin (k : ℕ) (f : ℕ → ℕ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
  have base (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  exact (base k).trans (Fin.sum_univ_eq_sum_range _ _).symm

private noncomputable def term (z : ℂ) (r w : ℝ) (row : Sector) : ℕ :=
  if (w:ℂ)=row.magnitude z (r:ℂ) then row.weight else 0

private theorem term_value (z : ℂ) (r w q : ℝ) (s : Sector)
    (value : s.magnitude z (r:ℂ)=(q:ℂ)) :
    term z r w s = if q=w then s.weight else 0 := by
  unfold term
  rw [value]
  simp only [Complex.ofReal_inj,eq_comm]

private theorem fixed_sum (n s : ℕ) (hn : 0<n) (divides : s∣n) (r w : ℝ) :
    ((List.range (s/2)).map (fun i => term (zeta n) r w (fixedSector n s (i+1)))).sum =
      internalRows s 1 w := by
  rw [list_range_fin]
  unfold internalRows
  apply sum_congr rfl
  intro i _
  have bound := i.isLt
  exact term_value (zeta n) r w _ _
    (Erdos132.RegularSectorValues.fixed_sector_value (n:=n) (s:=s) (k:=i.val+1)
      (by omega) hn divides (by omega) r)

private theorem variable_sum (n s : ℕ) (hn : 0<n) (divides : s∣n) (r w : ℝ) :
    ((List.range (s/2)).map (fun i => term (zeta n) r w (variableSector n s (i+1)))).sum =
      internalRows s r w := by
  rw [list_range_fin]
  unfold internalRows
  apply sum_congr rfl
  intro i _
  have bound := i.isLt
  exact term_value (zeta n) r w _ _
    (Erdos132.RegularSectorValues.variable_sector_value (n:=n) (s:=s) (k:=i.val+1)
      (by omega) hn divides (by omega) r)

private theorem cross_sum (n m p : ℕ) (hn : 2 ≤ n) (hp : p ≤ 1) (r w : ℝ) :
    ((List.range ((n+2-p)/2)).map (fun j => term (zeta n) r w (crossSector n m p j))).sum =
      crossRows n m p r 1 w := by
  rw [list_range_fin]
  unfold crossRows
  apply sum_congr rfl
  intro i _
  have bound := i.isLt
  change i.val < (n+2-p)/2 at bound
  have row : 2*i.val+p ≤ n := by omega
  have he := term_value (zeta n) r w _ _ (Erdos132.RegularSectorValues.cross_sector_value
    (n:=n) (m:=m) (p:=p) (j:=i.val) hn hp row r)
  have eq : (2*i.val+p=0 ∨ 2*i.val+p=n) ↔ axis n p i.val := by unfold axis; omega
  simpa only [crossSector,eq] using he

/-- Evaluating every serialized row at the primitive physical root and
summing equal values produces exactly the geometric one-sided row budget.
The fixed-order block and the variable-order block may occur in either order. -/
theorem budget_eq (n m p fixed : ℕ) (hn : 2 ≤ n) (hp : p ≤ 1)
    (df : fixed∣n) (dv : (if fixed=n then m else n) ∣ n)
    (r w : ℝ) (a : Sector) (value : a.magnitude (zeta n) (r:ℂ)=(w:ℂ)) :
    actualBudget a (sectors n m p fixed) (zeta n) (r:ℂ) = blockTotal n m p fixed r w := by
  classical
  change ((sectors n m p fixed).map (fun s => if a.magnitude (zeta n) (r:ℂ) = s.magnitude (zeta n) (r:ℂ)
    then s.weight else 0)).sum = _
  rw [value]
  change ((sectors n m p fixed).map (term (zeta n) r w)).sum = _
  simp only [sectors,List.map_append,List.sum_append,List.map_map,Function.comp_def,blockTotal]
  rw [fixed_sum n fixed (by omega) df,variable_sum n _ (by omega) dv,cross_sum n m p hn hp] <;> omega

theorem fixed_inner (n m p : ℕ) (r w : ℝ) : blockTotal n m p m r w = total n m p r w := by
  by_cases eq : m=n
  · subst m
    simp [blockTotal,total,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · simp [blockTotal,total,eq,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem fixed_outer (n m p : ℕ) (r w : ℝ) : blockTotal n m p n r w = inverseTotal n m p r w := by
  simp [blockTotal,inverseTotal]

end Erdos132.SectorActualBudget
#print axioms Erdos132.SectorActualBudget.budget_eq
#print axioms Erdos132.SectorActualBudget.fixed_inner
#print axioms Erdos132.SectorActualBudget.fixed_outer
