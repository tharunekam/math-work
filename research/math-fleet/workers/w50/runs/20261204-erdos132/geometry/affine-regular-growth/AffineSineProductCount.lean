import AffineRankCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Erdos132.AffineGrowth
open Finset Real

noncomputable def distanceRank (C : Finset ℝ) (x : ℝ) : ℕ := (C.filter (fun z => z<x)).card

private theorem add_rank_point (C : Finset ℝ) (x : ℝ) :
    (insert x (C.filter (fun z => z<x))).card=distanceRank C x+1 :=
  Finset.card_insert_of_notMem (by simp)

theorem distanceRank_strict {C : Finset ℝ} {x y : ℝ} (hx : x∈C) (xy : x<y) :
    distanceRank C x < distanceRank C y := by
  classical
  have sub : insert x (C.filter (fun z => z<x)) ⊆ C.filter (fun z => z<y) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|before
    · exact Finset.mem_filter.mpr ⟨hx,xy⟩
    · obtain ⟨hpoint,hlt⟩ := Finset.mem_filter.mp before
      exact Finset.mem_filter.mpr ⟨hpoint,hlt.trans xy⟩
  have sizes := Finset.card_le_card sub
  rw [add_rank_point] at sizes
  exact sizes

theorem distanceRank_below {C : Finset ℝ} {x : ℝ} (hx : x∈C) : distanceRank C x<C.card := by
  classical
  have sub : insert x (C.filter (fun z => z<x)) ⊆ C := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|before
    · exact hx
    · exact (Finset.mem_filter.mp before).1
  have sizes := Finset.card_le_card sub
  rw [add_rank_point] at sizes
  exact sizes

private theorem distanceRank_identifies {C : Finset ℝ} {x y : ℝ} (hx : x∈C) (hy : y∈C)
    (eq : distanceRank C x=distanceRank C y) : x=y := by
  rcases lt_trichotomy x y with lt|same|gt
  · exact False.elim ((distanceRank_strict hx lt).ne eq)
  · exact same
  · exact False.elim ((distanceRank_strict hy gt).ne eq.symm)

/-- Any finite superset of all positive products inherits the integer distance-count bound. -/
theorem positive_product_count (C b : Finset ℝ) (m : ℕ) (a : ℕ → ℝ)
    (positive : ∀ j≤m, 0<a j) (increasing : ∀ j<m, a j<a (j+1))
    (ratios : ∀ i<m, ∀ j<m, a (i+1)/a i=a (j+1)/a j → i=j)
    (stretches : ∀ x ∈ b, 0<x) (realized : ∀ x ∈ b, ∀ j≤m, a j*x∈C) :
    (b.card*m)*(b.card*m+1) ≤ 2*C.card*(b.card*(C.card-1)) := by
  classical
  let rank (x : ℝ) (j : ℕ) := distanceRank C (a j*x)
  apply translated_rank_count b m C.card rank
  · intro x hx j hj
    exact distanceRank_strict (realized x hx j hj.le) (mul_lt_mul_of_pos_right (increasing j hj) (stretches x hx))
  · intro x hx j hj
    exact distanceRank_below (realized x hx j hj)
  · intro x hx y hy i hi j hj first second
    have e0 := distanceRank_identifies (realized x hx i hi.le) (realized y hy j hj.le) first
    have e1 := distanceRank_identifies (realized x hx (i+1) hi) (realized y hy (j+1) hj) second
    have cross : a (i+1)*a j=a (j+1)*a i := by
      apply mul_right_cancel₀ (mul_ne_zero (stretches x hx).ne' (stretches y hy).ne')
      calc (a (i+1)*a j)*(x*y) = (a (i+1)*x)*(a j*y) := by ring
           _ = (a (j+1)*y)*(a i*x) := by rw [e1,e0]
           _ = (a (j+1)*a i)*(x*y) := by ring
    have indices := ratios i hi j hj ((div_eq_div_iff (positive i hi.le).ne' (positive j hj.le).ne').mpr cross)
    subst j
    exact ⟨mul_left_cancel₀ (positive i hi.le).ne' e0,rfl⟩

/-- The ratio comparison is a sine difference, so no estimates are needed. -/
theorem sine_successive_ratio_lt {x y t : ℝ} (hx : 0<sin x) (hy : 0<sin y)
    (ht : 0<sin t) (hgap : 0<sin (y-x)) :
    sin (y+t)/sin y < sin (x+t)/sin x := by
  apply (div_lt_div_iff₀ hy hx).mpr
  have identity : sin (x+t)*sin y - sin (y+t)*sin x=sin t*sin (y-x) := by
    rw [sin_add,sin_add,sin_sub]
    ring
  apply sub_pos.mp
  rw [identity]
  exact mul_pos ht hgap

/-- All equally spaced sine scales through π/2 have distinct consecutive ratios.
Here m+1 is the number of scales sin δ through sin ((m+1)δ). -/
theorem sine_product_distance_count (C b : Finset ℝ) (m : ℕ) (δ : ℝ) (step : 0<δ)
    (cap : ((m : ℝ)+1)*δ ≤ π/2) (stretches : ∀ x ∈ b, 0<x)
    (realized : ∀ x ∈ b, ∀ j≤m, sin (((j : ℝ)+1)*δ)*x ∈ C) :
    (b.card*m)*(b.card*m+1) ≤ 2*C.card*(b.card*(C.card-1)) := by
  let phase (j : ℕ) := ((j : ℝ)+1)*δ
  have pos (j : ℕ) : 0<phase j := mul_pos (by positivity) step
  have upper {j : ℕ} (hj : j≤m) : phase j ≤ π/2 := by
    have h : (j : ℝ) ≤ m := by exact_mod_cast hj
    exact (mul_le_mul_of_nonneg_right (add_le_add_right h 1) step.le).trans cap
  have increasing {i j : ℕ} (ij : i<j) : phase i<phase j := by
    have h : (i : ℝ)<j := by exact_mod_cast ij
    exact mul_lt_mul_of_pos_right (add_lt_add_right h 1) step
  have positive (j : ℕ) (hj : j≤m) : 0<sin (phase j) :=
    sin_pos_of_pos_of_lt_pi (pos j) (by linarith [upper hj,pi_pos])
  have next (j : ℕ) : phase (j+1)=phase j+δ := by simp [phase]; ring
  have deltaSmall : δ<π := by
    have first := upper (Nat.zero_le m)
    simp only [phase,Nat.cast_zero,zero_add,one_mul] at first
    linarith [pi_pos]
  have decreasing (i j : ℕ) (ij : i<j) (hm : j<m) :
      sin (phase (j+1))/sin (phase j) < sin (phase (i+1))/sin (phase i) := by
    rw [next,next]
    apply sine_successive_ratio_lt (positive i (ij.trans hm).le) (positive j hm.le)
      (sin_pos_of_pos_of_lt_pi step deltaSmall)
    apply sin_pos_of_pos_of_lt_pi (sub_pos.mpr (increasing ij))
    linarith [upper hm.le,pos i,pi_pos]
  apply positive_product_count C b m (fun j => sin (phase j)) positive
  · intro j hj
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pos j,pi_pos]) (upper hj)
      (increasing (Nat.lt_succ_self _))
  · intro i hi j hj eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim ((decreasing i j lt hj).ne eq.symm)
    · exact same
    · exact False.elim ((decreasing j i gt hi).ne eq)
  · exact stretches
  · exact realized

end Erdos132.AffineGrowth
#print axioms Erdos132.AffineGrowth.distanceRank_strict
#print axioms Erdos132.AffineGrowth.distanceRank_below
#print axioms Erdos132.AffineGrowth.positive_product_count
#print axioms Erdos132.AffineGrowth.sine_successive_ratio_lt
#print axioms Erdos132.AffineGrowth.sine_product_distance_count
