import CircleInnerWalk

open Set
open scoped BigOperators

namespace Erdos132.CircleHalfPeriod

open Erdos132.CircleCalculus Erdos132.CircleGridWalk Erdos132.CircleInnerWalk

noncomputable section

/-- A sample from one angular half-period, ordered by its horizontal coordinate.
The reflected half is parametrized from zero to π in the same direction. -/
theorem sample_budget {m t : ℕ} (u v : Fin (m+1) → ℕ) (up : StrictMono u)
    (b scale offset : ℝ) (hb : 0<b) (hs : 0<scale) (period : scale*(t:ℝ)=2*Real.pi)
    (timeRange : ∀ i, offset+scale*(u i:ℝ) ∈ Set.Icc 0 Real.pi)
    (old : ∀ i, 2*v i ≤ t)
    (matched : ∀ i, Real.cos (scale*(v i:ℝ)) =
      argument ((1-b^2)/2) b (offset+scale*(u i:ℝ))) :
    (b<1 → 6*(m+1) ≤ t+10) ∧ (1<b → b<3 → 6*(m+1) ≤ t+24) := by
  let A := (1-b^2)/2
  let time := fun i : Fin (m+1) => offset+scale*(u i:ℝ)
  have tp : StrictMono time := by
    intro i j lt
    have realLt : (u i:ℝ)<(u j:ℝ) := by exact_mod_cast up lt
    exact add_lt_add_left (mul_lt_mul_of_pos_left realLt hs) _
  have theta (i : Fin (m+1)) : scale*(v i:ℝ) ∈ Set.Icc 0 Real.pi := by
    have hr : 2*(v i:ℝ)≤(t:ℝ) := by exact_mod_cast old i
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hr hs.le]⟩
  have anti : StrictAntiOn (argument A b) (Set.Icc 0 Real.pi) := by
    intro x hx y hy hxy
    exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos hx hy hxy) hb) _
  have vp : StrictMono v := by
    intro i j hij
    by_contra! rev
    have vr : (v j:ℝ) ≤ (v i:ℝ) := by exact_mod_cast rev
    have opp := Real.antitoneOn_cos (theta j) (theta i) (mul_le_mul_of_nonneg_left vr hs.le)
    have strict := anti (timeRange i) (timeRange j) (tp hij)
    rw [←matched j,←matched i] at strict
    exact (not_lt_of_ge opp) strict
  have angles (i : Fin (m+1)) : angle A b (time i)=scale*(v i:ℝ) :=
    Real.arccos_eq_of_eq_cos (theta i).1 (theta i).2 (matched i).symm
  have deltaTime (i : Fin m) : time i.succ-time i.castSucc=scale*(width u i:ℝ) := by
    have h : u i.castSucc≤u i.succ := up.monotone (by change i.val≤i.val+1; omega)
    simp only [time,width,Nat.cast_sub h]
    ring
  have deltaAngle (i : Fin m) : angle A b (time i.succ)-angle A b (time i.castSucc)=
      scale*(width v i:ℝ) := by
    have h : v i.castSucc≤v i.succ := vp.monotone (by change i.val≤i.val+1; omega)
    rw [angles,angles,width,Nat.cast_sub h]
    ring
  have global : Set.Icc (time 0) (time (Fin.last m)) ⊆ Set.Icc 0 Real.pi := by
    intro x hx
    exact ⟨(timeRange 0).1.trans hx.1,hx.2.trans (timeRange (Fin.last m)).2⟩
  have realSpan : 2*(u (Fin.last m):ℝ) ≤ (t:ℝ)+2*(u 0:ℝ) := by
    apply (mul_le_mul_left hs).mp
    have first := (timeRange 0).1
    have last := (timeRange (Fin.last m)).2
    nlinarith only [first,last,period]
  have span : 2*u (Fin.last m) ≤ t+2*u 0 := by exact_mod_cast realSpan
  constructor
  · intro hinner
    have absDelta (i : Fin m) : |angle A b (time i.succ)-angle A b (time i.castSucc)|=
        scale*(width v i:ℝ) := by rw [deltaAngle,abs_of_nonneg (by positivity)]
    have budget := inner_grid_walk u v up vp time tp b scale hb hinner hs deltaTime absDelta
      (Real.strictAntiOn_cos.injOn.mono global)
    omega
  · intro houter hthree
    let D := Set.Icc (time 0) (time (Fin.last m))
    have inD (i : Fin (m+1)) : time i∈D := ⟨tp.monotone (Fin.zero_le i),tp.monotone (Fin.le_last i)⟩
    have regular : ∀ x∈interior D, argument A b x ∈ Set.Ioo (-1) 1 := by
      intro x hx
      change x ∈ interior (Set.Icc (time 0) (time (Fin.last m))) at hx
      rw [interior_Icc] at hx
      have hxhalf := global (show x∈Set.Icc (time 0) (time (Fin.last m)) from ⟨hx.1.le,hx.2.le⟩)
      have upper := anti (timeRange 0) hxhalf hx.1
      have lower := anti hxhalf (timeRange (Fin.last m)) hx.2
      have a : argument A b (time 0)≤1 := by rw [←matched]; exact Real.cos_le_one _
      have z : -1≤argument A b (time (Fin.last m)) := by rw [←matched]; exact Real.neg_one_le_cos _
      exact ⟨z.trans_lt lower,upper.trans_le a⟩
    have convex := outer_strict_convex b D (convex_Icc _ _) houter hthree regular
    have align (i : Fin m) : (angle A b (time i.succ)-angle A b (time i.castSucc))/
        (time i.succ-time i.castSucc) = 1*Erdos132.CircleGapCount.ratio (width u i,width v i) := by
      rw [deltaAngle,deltaTime]
      unfold Erdos132.CircleGapCount.ratio
      dsimp only
      rw [one_mul,mul_div_mul_left _ _ hs.ne']
    have budget := convex_grid_walk u v up vp time tp (angle A b) D inD convex 1 align
    have ymax := old (Fin.last m)
    omega

#print axioms sample_budget

end

end Erdos132.CircleHalfPeriod
