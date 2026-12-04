import TwoTripleBudget
import ScaledMoments
import CenteredTriangleCode

namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/-- If the anchors are an equilateral triangle together with its center,
three additional sites cannot make the triangle side frequent. All distances
are normalized by the single positive squared scale a. -/
theorem centered_triple_bound (A E : Finset Plane) (o u v w : Plane) {a y : ℝ}
    (ha : 0 < a) (hy : 3 < y)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (how : sqDist o w = a)
    (huv : sqDist u v = 3*a) (huw : sqDist u w = 3*a) (hvw : sqDist v w = 3*a)
    (cover : A = insert o ({u,v,w} ∪ E)) (hE : E.card = 3)
    (codes : ∀ z ∈ E, ∀ q ∈ ({o,u,v,w} : Finset Plane),
      sqDist q z/a = 1 ∨ sqDist q z/a = 3 ∨ sqDist q z/a = y) :
    pairMultiplicity A (Real.sqrt (3*a)) ≤ 6 := by
  classical
  have separate {p q : Plane} (h : sqDist p q = 3*a) : p ≠ q := by
    rintro rfl
    simp [sqDist] at h
    linarith
  have hT : ({u,v,w} : Finset Plane).card = 3 := by
    simp [separate huv,separate huw,separate hvw]
  have no_side {p q : Plane} (h : sqDist p q/a ≠ 3) : dist p q ≠ Real.sqrt (3*a) := by
    intro bad
    apply h
    rw [sqDist,bad,Real.sq_sqrt (by positivity)]
    exact (div_eq_iff ha.ne').2 rfl
  have ext_sites (z : Plane) (hz : z ∈ E) :
      sqDist o z/a ≠ 3 ∧ sqDist u z/a ≠ 3 ∧ sqDist v z/a ≠ 3 ∧ sqDist w z/a ≠ 3 := by
    have moments := scaled_centered_triangle_moments o u v w z ha hou hov how huv huw hvw
    have values := centered_triangle_code y _ _ _ _ hy (codes z hz o (by simp))
      (codes z hz u (by simp)) (codes z hz v (by simp)) (codes z hz w (by simp))
      moments.1 moments.2
    rcases values with ⟨ht,hy4,h⟩
    rcases h with h | h | h <;> obtain ⟨hd,he,hf⟩ := h <;> norm_num [ht,hd,he,hf,hy4]
  apply two_triple_budget A {u,v,w} E o _ cover hT hE
  · intro q hq z hz _
    have h := ext_sites z hz
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact no_side h.2.1
    · exact no_side h.2.2.1
    · exact no_side h.2.2.2
  · intro z hz hne
    rw [cover] at hz
    simp only [mem_insert,mem_union,mem_singleton] at hz
    rcases hz with rfl | (rfl | rfl | rfl) | he
    · exact (hne rfl).elim
    · apply no_side; rw [hou,div_self ha.ne']; norm_num
    · apply no_side; rw [hov,div_self ha.ne']; norm_num
    · apply no_side; rw [how,div_self ha.ne']; norm_num
    · exact no_side (ext_sites z he).1

/-- The bounded triangle side is realized, so it belongs to the upstream
rare-distance finset whenever the ambient set has at least six sites. -/
theorem centered_side_rare_of_bound {A : Finset Plane} {u v : Plane} {a : ℝ}
    (ha : 0 < a) (hu : u ∈ A) (hv : v ∈ A) (huv : sqDist u v = 3*a)
    (hn : 6 ≤ A.card) (bound : pairMultiplicity A (Real.sqrt (3*a)) ≤ 6) :
    Real.sqrt (3*a) ∈ OMA.S_erdos_132.rareDistances A := by
  classical
  have ne : u ≠ v := by
    rintro rfl
    simp [sqDist] at huv
    linarith
  have side : dist u v = Real.sqrt (3*a) := by
    simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt huv
  have fwd : (u,v) ∈ A.offDiag := mem_offDiag.mpr ⟨hu,hv,ne⟩
  have rev : (v,u) ∈ A.offDiag := mem_offDiag.mpr ⟨hv,hu,ne.symm⟩
  have pairs : 1 < (A.offDiag.filter (fun p => dist p.1 p.2 = Real.sqrt (3*a))).card := by
    apply one_lt_card.mpr
    exact ⟨(u,v),mem_filter.mpr ⟨fwd,side⟩,(v,u),mem_filter.mpr
      ⟨rev,(dist_comm v u).trans side⟩,fun eq => ne (congrArg Prod.fst eq)⟩
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(u,v),fwd,side⟩,?_,bound.trans hn⟩
  unfold pairMultiplicity
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr pairs

end Erdos132.Seven
#print axioms Erdos132.Seven.centered_triple_bound

#print axioms Erdos132.Seven.centered_side_rare_of_bound
