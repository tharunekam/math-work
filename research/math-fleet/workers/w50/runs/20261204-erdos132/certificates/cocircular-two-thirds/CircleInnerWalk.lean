import CircleGridWalk

open Finset Set
open scoped BigOperators

namespace Erdos132.CircleInnerWalk

open Erdos132.CircleCalculus Erdos132.CircleGridWalk Erdos132.CircleHalfSlope

noncomputable section

theorem short_gap_root (b left right scale : ℝ) (bpos : 0<b) (inner : b<1)
    (ordered : left<right) (positive : 0<scale) (span : right-left=2*scale)
    (rise : |angle ((1-b^2)/2) b right - angle ((1-b^2)/2) b left|=scale) :
    ∃ z ∈ Set.Ioo left right, quad ((1-b^2)/2) b (Real.cos z)=0 := by
  let A := (1-b^2)/2
  have cont : Continuous (angle A b) := Real.continuous_arccos.comp
    (show Continuous (argument A b) by unfold argument; fun_prop)
  obtain ⟨z,hz,der⟩ := exists_hasDerivAt_eq_slope (angle A b) (speed A b) ordered
    cont.continuousOn (fun x _ => angle_derivative A b x
      (inner_regular b x bpos inner).1 (inner_regular b x bpos inner).2)
  have m : |speed A b z|=(1:ℝ)/2 := by
    rw [der,abs_div,abs_of_pos (sub_pos.mpr ordered),rise,span]
    field_simp [positive.ne'] <;> ring
  have square : 4*(speed A b z)^2=1 := by
    have e := congrArg (fun t : ℝ => t^2) m
    dsimp at e
    rw [sq_abs] at e
    nlinarith
  exact ⟨z,hz,half_speed_root A b z (inner_regular b z bpos inner).1
    (inner_regular b z bpos inner).2 square⟩

/-- In a monotone half-period of the rotated polygon, the total horizontal span
pays for all but two of the cost-three grid increments. -/
theorem inner_grid_walk {m : ℕ} (u v : Fin (m+1) → ℕ) (up : StrictMono u) (vp : StrictMono v)
    (time : Fin (m+1) → ℝ) (tp : StrictMono time) (b scale : ℝ)
    (hb : 0<b) (inner : b<1) (hs : 0<scale)
    (deltaTime : ∀ i : Fin m, time i.succ-time i.castSucc=scale*(width u i : ℝ))
    (deltaHeight : ∀ i : Fin m,
      |angle ((1-b^2)/2) b (time i.succ) - angle ((1-b^2)/2) b (time i.castSucc)| =
        scale*(width v i : ℝ))
    (cosine : Set.InjOn Real.cos (Set.Icc (time 0) (time (Fin.last m)))) :
    3*m+u 0 ≤ u (Fin.last m)+2 := by
  classical
  let A := (1-b^2)/2
  have timeLt (i : Fin m) : time i.castSucc < time i.succ := tp (by change i.val<i.val+1; omega)
  have stepLt (i : Fin m) : width v i < width u i := by
    have sec := inner_secant_lt b (time i.castSucc) (time i.succ) hb inner (timeLt i)
    rw [deltaHeight i,deltaTime i] at sec
    have e := (mul_lt_mul_left hs).mp sec
    exact_mod_cast e
  have low (i : Fin m) : 2 ≤ width u i := by
    have h := width_positive v vp i
    have d := stepLt i
    omega
  have root (i : Fin m) (hi : width u i=2) :
      ∃ z ∈ Set.Ioo (time i.castSucc) (time i.succ), quad A b (Real.cos z)=0 := by
    have hv : width v i=1 := by have p:=width_positive v vp i; have q:=stepLt i; omega
    apply short_gap_root b _ _ scale hb inner (timeLt i) hs
    · rw [deltaTime,hi]
      push_cast
      ring
    · simpa [hv] using deltaHeight i
  let S := (Finset.univ : Finset (Fin m)).filter (fun i => width u i=2)
  let witness := fun i : Fin m => if h : width u i=2 then (root i h).choose else time i.castSucc
  have spec {i : Fin m} (hi : i ∈ S) :
      witness i ∈ Set.Ioo (time i.castSucc) (time i.succ) ∧ quad A b (Real.cos (witness i))=0 := by
    have h : width u i=2 := (Finset.mem_filter.mp hi).2
    simpa only [witness,dif_pos h] using (root i h).choose_spec
  have global {i : Fin m} (hi : i∈S) : witness i ∈ Set.Icc (time 0) (time (Fin.last m)) := by
    exact ⟨(tp.monotone (Fin.zero_le i.castSucc)).trans (spec hi).1.1.le,
      (spec hi).1.2.le.trans (tp.monotone (Fin.le_last i.succ))⟩
  have ordered {i j : Fin m} (hi : i∈S) (hj : j∈S) (hij : i<j) : witness i < witness j := by
    have mid : time i.succ ≤ time j.castSucc := tp.monotone (by exact hij)
    exact ((spec hi).1.2.trans_le mid).trans (spec hj).1.1
  have inj : Set.InjOn (fun i => Real.cos (witness i)) (↑S : Set (Fin m)) := by
    intro i hi j hj eq
    have weq := cosine (global hi) (global hj) eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (ne_of_lt (ordered hi hj lt)) weq
    · exact (ne_of_lt (ordered hj hi gt)) weq.symm
  have count := Erdos132.CircleGapCount.at_most_two_witnesses S _ A b hb.ne'
    (fun i hi => (spec hi).2) inj
  have budget := Erdos132.CircleGapCount.inner_walk (width u) low count
  simp only [Fintype.card_fin] at budget
  have telescoped := telescope u up.monotone
  omega

#print axioms short_gap_root
#print axioms inner_grid_walk

end

end Erdos132.CircleInnerWalk
