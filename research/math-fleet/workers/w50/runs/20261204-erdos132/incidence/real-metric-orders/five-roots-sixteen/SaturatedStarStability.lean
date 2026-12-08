import SaturatedStarFiniteRanks
import SaturatedStarMidpoints

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

theorem sumSq_dist (u m : Point) : sumSq u m=squareDist u (turn m) := by
  dsimp [sumSq,squareDist,turn]
  ring

private theorem parallelogram (u m : Point) :
    sumSq u m+squareDist u m=2*normSq u+2*normSq m := by
  dsimp [sumSq,squareDist,normSq]
  ring

private theorem aggregate {k : ℕ} (u m : Fin k→Point) (p q : Fin k ≃ Fin k) :
    (∑i,sumSq (u (p i)) (m (q i)))+(∑i,squareDist (u (p i)) (m (q i)))=
    (∑i,2*normSq (u i))+(∑i,2*normSq (m i)) := by
  calc
    _ = ∑i,(sumSq (u (p i)) (m (q i))+squareDist (u (p i)) (m (q i))) :=
      (sum_add_distrib ..).symm
    _ = ∑i,(2*normSq (u (p i))+2*normSq (m (q i))) := by
      apply sum_congr rfl
      intro i _
      exact parallelogram _ _
    _ = _ := by
      rw [sum_add_distrib,p.sum_comp (fun i=>2*normSq (u i)),q.sum_comp (fun i=>2*normSq (m i))]

/-- Four times the sum of squared midpoint offsets in diameter-one coordinates
is at most twice the number of extra squared ranges in the common palette. -/
theorem coordinate_stability {k e : ℕ} {u m : Fin k→Point} (U : Facing u m)
    (mi : Function.Injective m) (edge : ∀i,squareDist (u i) (m i)=1)
    (cap : ∀i j,squareDist (u i) (m j)≤1) (P : Finset ℝ) (size : P.card≤k+e)
    (bounds : ∀w∈P,0≤w ∧ w≤1)
    (ul : ∀i,leftRange (u i)∈P) (ur : ∀i,rightRange (u i)∈P)
    (ml : ∀i,leftRange (m i)∈P) (mr : ∀i,rightRange (m i)∈P) :
    (∑i,sumSq (u i) (m i)) ≤ 2*(e:ℝ) := by
  classical
  let v (i : Fin k) := turn (m i)
  have V := swap_facing U mi edge cap
  have vl (i) : leftRange (v i)∈P := by simpa only [v,turn_left] using mr i
  have vr (i) : rightRange (v i)∈P := by simpa only [v,turn_right] using ml i
  obtain ⟨p,pmono⟩ := sorted (fun i=>leftRange (u i)) U.left_inj
  obtain ⟨q,qmono⟩ := sorted (fun i=>leftRange (v i)) V.left_inj
  have left := subpalette_error P size 1 (by norm_num) bounds
    (fun i=>leftRange (u (p i))) (fun i=>leftRange (v (q i))) pmono qmono
    (fun i=>ul (p i)) (fun i=>vl (q i))
  have panti : StrictMono (fun i : Fin k => rightRange (u (p i.rev))) := by
    intro i j h
    exact (U.opposite_orders _ _).mp (pmono (Fin.rev_lt_rev.mpr h))
  have qanti : StrictMono (fun i : Fin k => rightRange (v (q i.rev))) := by
    intro i j h
    exact (V.opposite_orders _ _).mp (qmono (Fin.rev_lt_rev.mpr h))
  have right := subpalette_error P size 1 (by norm_num) bounds _ _ panti qanti
    (fun i=>ur (p i.rev)) (fun i=>vr (q i.rev))
  have reversed := (Fin.revPerm : Fin k ≃ Fin k).sum_comp
    (fun i=>|rightRange (u (p i))-rightRange (v (q i))|)
  change (∑i, |rightRange (u (p i.rev))-rightRange (v (q i.rev))|)=_ at reversed
  rw [reversed] at right
  have total : (∑i,sumSq (u (p i)) (m (q i))) ≤ 2*(e:ℝ) := by
    calc
      _ ≤ ∑i,(|leftRange (u (p i))-leftRange (v (q i))|+
             |rightRange (u (p i))-rightRange (v (q i))|) := by
        apply sum_le_sum
        intro i _
        rw [sumSq_dist]
        exact position_error _ _ (U.up _).le (V.up _).le
          ⟨(U.lens _).1.le,(U.lens _).2.le⟩ ⟨(V.lens _).1.le,(V.lens _).2.le⟩
      _ ≤ _ := by rw [sum_add_distrib]; linarith
  have reordered := aggregate u m p q
  have actual := aggregate u m (Equiv.refl _) (Equiv.refl _)
  simp only [Equiv.refl_apply,edge,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at actual
  have diameter : (∑i,squareDist (u (p i)) (m (q i))) ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin k, (1:ℝ) := sum_le_sum (fun i _=>cap (p i) (q i))
      _ = _ := by simp
  linarith only [reordered,actual,diameter,total]

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.coordinate_stability
