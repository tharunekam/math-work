import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace VegaTransfers

def unitCoord {n : Nat} (i k : Fin n) : ℝ := if i=k then 1 else 0

def transferAtom {n : Nat} (u : Fin n → ℝ) (t : ℝ) (i j k : Fin n) : ℝ :=
  u k + t * (unitCoord i k - unitCoord j k)

private theorem pick {n : Nat} (c : Fin n → ℝ) (k : Fin n) :
    ∑ i, c i * unitCoord i k = c k := by
  simp [unitCoord,mul_ite]

private theorem transferred_mean {n : Nat} (u x y : Fin n → ℝ) (t : ℝ)
    (hx : ∑ i, x i = 1) (hy : ∑ j,y j = 1) (k : Fin n) :
    ∑ i, ∑ j, (x i*y j)*transferAtom u t i j k = u k+t*(x k-y k) := by
  have inner (i : Fin n) : ∑ j, (x i*y j)*transferAtom u t i j k =
      x i*(u k+t*unitCoord i k-t*y k) := by
    calc
      _ = ∑ j, ((x i*(u k+t*unitCoord i k))*y j - (x i*t)*(y j*unitCoord j k)) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold transferAtom
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy, pick]
        ring
  calc
    _ = ∑ i, x i*(u k+t*unitCoord i k-t*y k) := by simp_rw [inner]
    _ = ∑ i, ((u k-t*y k)*x i+t*(x i*unitCoord i k)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, pick]
      ring

/-- The equal-mass slice of the closed L1 ball of radius 2t about u lies in the
convex hull of its elementary transfers.  The coefficients are an explicit
product of two probability distributions. -/
theorem l1_transfer_convex_combination {n : Nat} (hn : 0<n) (u w : Fin n → ℝ) (t : ℝ)
    (ht : 0<t) (hu : ∑ i,u i=1) (hw : ∑ i,w i=1)
    (hl1 : ∑ i, |w i-u i| ≤ 2*t) :
    ∃ x y : Fin n → ℝ,
      (∀ i, 0≤x i) ∧ (∀ j, 0≤y j) ∧ (∑ i,x i)=1 ∧ (∑ j,y j)=1 ∧
      (∀ i j, 0≤x i*y j) ∧ (∑ i, ∑ j, x i*y j)=1 ∧
      ∀ k, (∑ i, ∑ j, (x i*y j)*transferAtom u t i j k)=w k := by
  let P (i : Fin n) := (|w i-u i|+(w i-u i))/2
  let N (i : Fin n) := (|w i-u i|-(w i-u i))/2
  have p0 (i : Fin n) : 0≤P i := by
    dsimp [P]; linarith [neg_abs_le (w i-u i)]
  have n0 (i : Fin n) : 0≤N i := by
    dsimp [N]; linarith [le_abs_self (w i-u i)]
  have delta (i : Fin n) : P i-N i=w i-u i := by dsimp [P,N]; ring
  have mag (i : Fin n) : P i+N i=|w i-u i| := by dsimp [P,N]; ring
  have balance : (∑ i,P i)-(∑ i,N i)=0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [delta]
    rw [Finset.sum_sub_distrib,hw,hu]; ring
  have mass : (∑ i,P i)+(∑ i,N i) ≤ 2*t := by
    rw [← Finset.sum_add_distrib]
    simpa only [mag] using hl1
  let slack := t - ∑ i,P i
  have s0 : 0≤slack := by dsimp [slack]; linarith
  let base : Fin n := ⟨0,hn⟩
  let pad (i : Fin n) := if i=base then slack else 0
  have pad0 (i : Fin n) : 0≤pad i := by unfold pad; split; exact s0; exact le_rfl
  have totalPad : ∑ i,pad i=slack := by simp [pad]
  let x (i : Fin n) := (P i+pad i)/t
  let y (j : Fin n) := (N j+pad j)/t
  have x0 (i : Fin n) : 0≤x i := div_nonneg (add_nonneg (p0 i) (pad0 i)) ht.le
  have y0 (j : Fin n) : 0≤y j := div_nonneg (add_nonneg (n0 j) (pad0 j)) ht.le
  have sx : ∑ i,x i=1 := by
    simp only [x,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,totalPad]
    have tt : (∑ i,P i)+slack=t := by dsimp [slack]; ring
    rw [tt,mul_inv_cancel₀ ht.ne']
  have sy : ∑ j,y j=1 := by
    simp only [y,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,totalPad]
    have tt : (∑ i,N i)+slack=t := by dsimp [slack]; linarith
    rw [tt,mul_inv_cancel₀ ht.ne']
  refine ⟨x,y,x0,y0,sx,sy,fun i j => mul_nonneg (x0 i) (y0 j),?_,?_⟩
  · simp_rw [← Finset.mul_sum,sy,mul_one]
    exact sx
  · intro k
    rw [transferred_mean u x y t sx sy]
    have diff : t*(x k-y k)=P k-N k := by
      dsimp only [x,y]
      rw [← sub_div, mul_comm t, div_mul_cancel₀ _ ht.ne']
      ring
    rw [diff,delta]
    ring

end VegaTransfers
#print axioms VegaTransfers.l1_transfer_convex_combination
