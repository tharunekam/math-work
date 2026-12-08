import SaturatedStarOrder
import Mathlib

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

private theorem height_error {y w : ℝ} (hy : 0≤y) (hw : 0≤w) :
    (y-w)^2≤|y^2-w^2| := by
  rcases le_total w y with h|h
  · nlinarith [le_abs_self (y^2-w^2),mul_nonneg hw (sub_nonneg.mpr h)]
  · nlinarith [neg_le_abs (y^2-w^2),mul_nonneg hy (sub_nonneg.mpr h)]

private theorem horizontal_error {x z : ℝ}
    (hx : -1/2≤x ∧ x≤1/2) (hz : -1/2≤z ∧ z≤1/2) :
    (x-z)^2+|x^2-z^2|≤|x-z| := by
  rcases le_total z x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total (z^2) (x^2) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/2+z by linarith [hz.1])]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total (z^2) (x^2) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/2+x by linarith [hx.1])]
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.2)]

private theorem error_sum (N H : ℝ) : |N|+|H|≤|N+H|+|N-H| := by
  have a := le_abs_self (N+H)
  have b := le_abs_self (N-H)
  have c := neg_le_abs (N+H)
  have d := neg_le_abs (N-H)
  have n : |N|≤(|N+H|+|N-H|)/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h : |H|≤(|N+H|+|N-H|)/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

/-- Upper half-slab coordinates are stable under perturbing the two squared
ranges to the endpoints of its normalized horizontal diameter. -/
theorem position_error (p q : Point) (py : 0≤p.2) (qy : 0≤q.2)
    (px : -1/2≤p.1 ∧ p.1≤1/2) (qx : -1/2≤q.1 ∧ q.1≤1/2) :
    squareDist p q≤|leftRange p-leftRange q|+|rightRange p-rightRange q| := by
  let N := normSq p-normSq q
  let H := p.1-q.1
  have l : leftRange p-leftRange q=N+H := by
    dsimp [leftRange,squareDist,leftPin,N,H,normSq]
    ring
  have r : rightRange p-rightRange q=N-H := by
    dsimp [rightRange,squareDist,rightPin,N,H,normSq]
    ring
  have eq : p.2^2-q.2^2=N-(p.1^2-q.1^2) := by dsimp [N,normSq]; ring
  have y := height_error py qy
  have x := horizontal_error px qx
  have bound : |p.2^2-q.2^2|≤|N|+|p.1^2-q.1^2| := by
    rw [eq]
    exact abs_le.mpr ⟨by linarith [neg_le_abs N,le_abs_self (p.1^2-q.1^2)],
      by linarith [le_abs_self N,neg_le_abs (p.1^2-q.1^2)]⟩
  rw [l,r]
  refine le_trans ?_ (error_sum N H)
  dsimp [squareDist,H]
  linarith

/-- Sum of errors when two increasing k-element subpalettes are matched at the
same rank. Their two index maps lie between i and i+e, where e entries are missing. -/
theorem range_error (k e : ℕ) (f : ℕ→ℝ) (a b : ℕ→ℕ) (mono : Monotone f)
    (lo : ∀i,0≤f i) (D : ℝ) (hi : ∀i,f i≤D)
    (al : ∀i<k,i≤a i) (ah : ∀i<k,a i≤i+e)
    (bl : ∀i<k,i≤b i) (bh : ∀i<k,b i≤i+e) :
    (∑ i ∈ range k, |f (a i)-f (b i)|) ≤ e*D := by
  have part (i : ℕ) (ik : i<k) : |f (a i)-f (b i)| ≤ f (e+i)-f i := by
    have a₁ := mono (al i ik)
    have a₂ := mono (ah i ik)
    have b₁ := mono (bl i ik)
    have b₂ := mono (bh i ik)
    rw [Nat.add_comm e i]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ ∑ i ∈ range k, (f (e+i)-f i) := sum_le_sum (fun i hi' => part i (mem_range.mp hi'))
    _ = ∑ i ∈ range e, (f (k+i)-f i) := by
      simp only [sum_sub_distrib]
      have h := (sum_range_add f e k).symm.trans
        ((congrArg (fun n=>∑ i ∈ range n,f i) (Nat.add_comm e k)).trans (sum_range_add f k e))
      linarith only [h]
    _ ≤ ∑ _i ∈ range e,D := sum_le_sum (fun i _=>by linarith [hi (k+i),lo i])
    _ = _ := by simp

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.position_error
#print axioms Erdos132.SaturatedDiameterStar.range_error
