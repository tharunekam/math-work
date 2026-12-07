import CircleGapCount

open Finset Set
open scoped BigOperators

namespace Erdos132.CircleGridWalk

noncomputable section

def width {n : ℕ} (v : Fin (n+1) → ℕ) (i : Fin n) : ℕ := v i.succ - v i.castSucc

/-- The sum of all successive positive grid increments is exactly the span. -/
theorem telescope {n : ℕ} (v : Fin (n+1) → ℕ) (inc : Monotone v) :
    (∑ i : Fin n, width v i) + v 0 = v (Fin.last n) := by
  have left := Fin.sum_univ_succ v
  have right := Fin.sum_univ_castSucc v
  have steps : (∑ i : Fin n, width v i)+(∑ i : Fin n, v i.castSucc)=∑ i : Fin n, v i.succ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact Nat.sub_add_cancel (inc (by change i.val ≤ i.val+1; omega))
  omega

theorem width_positive {n : ℕ} (v : Fin (n+1) → ℕ) (inc : StrictMono v) (i : Fin n) :
    0 < width v i := Nat.sub_pos_of_lt (inc (by change i.val < i.val+1; omega))

/-- A strictly convex sample with increasing grid coordinates has injective absolute slopes,
including the case where the real ordinate runs in reverse grid order. -/
theorem convex_grid_walk {n : ℕ} (u v : Fin (n+1) → ℕ) (up : StrictMono u) (vp : StrictMono v)
    (x : Fin (n+1) → ℝ) (xp : StrictMono x) (f : ℝ → ℝ) (D : Set ℝ)
    (inside : ∀ i, x i ∈ D) (convex : StrictConvexOn ℝ D f) (sign : ℝ)
    (align : ∀ i : Fin n, (f (x i.succ)-f (x i.castSucc))/(x i.succ-x i.castSucc) =
      sign * Erdos132.CircleGapCount.ratio (width u i,width v i)) :
    6*n + u 0 + v 0 ≤ u (Fin.last n) + v (Fin.last n) + 18 := by
  classical
  let step := fun i : Fin n => (width u i,width v i)
  have ordered (i j : Fin n) (lt : i<j) :
      (f (x i.succ)-f (x i.castSucc))/(x i.succ-x i.castSucc) <
      (f (x j.succ)-f (x j.castSucc))/(x j.succ-x j.castSucc) := by
    apply Erdos132.CircleGapCount.separated_secants convex (inside _) (inside _) (inside _) (inside _)
    · apply xp
      change i.val < i.val+1
      omega
    · apply xp.monotone
      change i.val+1 ≤ j.val
      exact lt
    · apply xp
      change j.val < j.val+1
      omega
  have unique : Function.Injective (fun i => Erdos132.CircleGapCount.ratio (step i)) := by
    intro i j eq
    by_contra ne
    have same : sign*Erdos132.CircleGapCount.ratio (step i)=
        sign*Erdos132.CircleGapCount.ratio (step j) := congrArg (fun z : ℝ => sign*z) eq
    rcases lt_or_gt_of_ne ne with hij | hji
    · have h := ordered i j hij
      rw [align i,align j] at h
      exact (ne_of_lt h) same
    · have h := ordered j i hji
      rw [align j,align i] at h
      exact (ne_of_lt h) same.symm
  have h := Erdos132.CircleGapCount.outer_walk step
    (fun i => ⟨width_positive u up i,width_positive v vp i⟩) unique
  simp only [step,Fintype.card_fin,Finset.sum_add_distrib] at h
  have xmass := telescope u up.monotone
  have ymass := telescope v vp.monotone
  omega

theorem disjoint_spans {t a b x y z w : ℕ} (ordered : y≤z) (last : w≤t)
    (left : a+x=y) (right : b+z=w) : a+b≤t := by omega

#print axioms telescope
#print axioms width_positive
#print axioms convex_grid_walk
#print axioms disjoint_spans

end

end Erdos132.CircleGridWalk
