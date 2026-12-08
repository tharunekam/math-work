import AffineChordPhase
import AffineStretchLevel
import AffineOddDirections
import AffineEvenDirections

namespace Erdos132.AffineHull
open Real

/-- For a nontrivial fixed cyclic step, the length scale is strictly positive. -/
theorem half_step_sine_pos {h : ℕ} {s : ℤ} (lo : 0 < s) (hi : s < (h : ℤ)) :
    0 < sin (π*(s : ℝ)/(h : ℝ)) := by
  have pos : 0<(s : ℝ) := by exact_mod_cast lo
  have lt : (s : ℝ)<(h : ℝ) := by exact_mod_cast hi
  have den := pos.trans lt
  apply sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos pos) den)
  exact (div_lt_iff₀ den).mpr (mul_lt_mul_of_pos_left lt pi_pos)

/-- Each length of a fixed nontrivial step contributes at most twice the
maximum number of starting indices with a common residue 2i+s. -/
theorem fixed_step_card_le {h : ℕ} [NeZero h] (β A B D : ℝ) (s : ℤ)
    (lo : 0<s) (hi : s<(h : ℤ)) (gap : A^2 ≠ B^2)
    (points : Finset (ZMod h))
    (lengths : ∀ i ∈ points, ellipseVertexChordSq A B h β s i=D)
    (k : ℕ) (fiber : ∀ v : ZMod h, (points.filter (fun i => 2*i+(s : ZMod h)=v)).card ≤ k) :
    points.card ≤ 2*k := by
  classical
  let scale := (2*sin (π*(s : ℝ)/(h : ℝ)))^2
  have positive : 0<scale := sq_pos_of_pos (mul_pos (by norm_num) (half_step_sine_pos lo hi))
  apply count_one_angular_stretch points (cyclicChordPhase h (β+π/2) s) gap
    (D := D/scale) (k := k)
  · intro i hi'
    apply (eq_div_iff positive.ne').mpr
    rw [mul_comm,← ellipse_vertex_chord_sq]
    exact lengths i hi'
  · intro w
    let t (i : ZMod h) := cyclicChordPhase h (β+π/2) s i
    let bucket := points.filter (fun i => (cos (2*t i),sin (2*t i))=w)
    change bucket.card ≤ k
    by_cases nonempty : bucket.Nonempty
    · obtain ⟨i,hi'⟩ := nonempty
      have ei : (cos (2*t i),sin (2*t i))=w := (Finset.mem_filter.mp hi').2
      have sub : bucket ⊆ points.filter (fun j => 2*j+(s : ZMod h)=2*i+(s : ZMod h)) := by
        intro j hj
        obtain ⟨hpoint,ej⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hpoint,
          (cyclic_chord_label_iff h (β+π/2) s j i).mp (ej.trans ei.symm)⟩
      exact (Finset.card_le_card sub).trans (fiber _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simp

/-- In an affine image of the regular odd polygon, a fixed chord step gives
at most two edges of every squared length whenever the two semiaxes differ. -/
theorem odd_ellipse_step_card (m : ℕ) (β A B D : ℝ) (s : ℤ)
    (lo : 0<s) (hi : s<((2*m+1 : ℕ) : ℤ)) (gap : A^2 ≠ B^2)
    (points : Finset (ZMod (2*m+1)))
    (lengths : ∀ i ∈ points, ellipseVertexChordSq A B (2*m+1) β s i=D) :
    points.card ≤ 2 := by
  classical
  letI : NeZero (2*m+1) := ⟨by omega⟩
  apply fixed_step_card_le β A B D s lo hi gap points lengths 1
  intro v
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (odd_one_edge_per_direction m (s : ZMod (2*m+1)) v).unique
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-- In an affine image of the regular even polygon, a fixed chord step gives
at most four starts of any squared length whenever the two semiaxes differ. -/
theorem even_ellipse_step_card (m : ℕ) (hm : 0<m) (β A B D : ℝ) (s : ℤ)
    (lo : 0<s) (hi : s<((2*m : ℕ) : ℤ)) (gap : A^2 ≠ B^2)
    (points : Finset (ZMod (2*m)))
    (lengths : ∀ i ∈ points, ellipseVertexChordSq A B (2*m) β s i=D) :
    points.card ≤ 4 := by
  classical
  letI : NeZero (2*m) := ⟨by omega⟩
  apply fixed_step_card_le β A B D s lo hi gap points lengths 2
  intro v
  let bucket := points.filter (fun i => 2*i+(s : ZMod (2*m))=v)
  change bucket.card ≤ 2
  by_cases nonempty : bucket.Nonempty
  · obtain ⟨i,hi'⟩ := nonempty
    have ei : 2*i+(s : ZMod (2*m))=v := (Finset.mem_filter.mp hi').2
    have sub : bucket ⊆ {i,i+m} := by
      intro j hj
      have ej : 2*j+(s : ZMod (2*m))=v := (Finset.mem_filter.mp hj).2
      rcases (even_direction_fiber hm i j (s : ZMod (2*m))).mp (ej.trans ei.symm) with eq|eq
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr eq))
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
    simp

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.half_step_sine_pos
#print axioms Erdos132.AffineHull.fixed_step_card_le
#print axioms Erdos132.AffineHull.odd_ellipse_step_card
#print axioms Erdos132.AffineHull.even_ellipse_step_card
