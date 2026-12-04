import SquareArms
import SquareChart
import ReindexSquare

namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- A square in an arbitrary position, orientation and scale cannot extend
to seven planar sites with two frequent squared lengths a,2a and a single
larger rare squared length a*y. The three other sites need only the
indicated corner lengths and an upper bound on mutual distances. -/
theorem scaled_square_seven_impossible (o u v w : Plane) {a y : ℝ} (ha : 0 < a) (hy : 2 < y)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (how : sqDist o w = 2*a) (huw : sqDist u w = a) (hvw : sqDist v w = a)
    (p : Fin 3 → Plane) (hinj : Function.Injective p)
    (lengths : ∀ i, ∀ z ∈ ([o,u,v,w] : List Plane),
      sqDist (p i) z = a ∨ sqDist (p i) z = 2*a ∨ sqDist (p i) z = a*y)
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ a*y) : False := by
  let chart (z : Plane) : Plane :=
    WithLp.toLp 2 ![squareChart o u a z, squareChart o v a z]
  have metric (z t : Plane) : a * sqDist (chart z) (chart t) = sqDist z t := by
    rw [sqDist_coords]
    exact square_chart_distance o u v ha hou hov huv z t
  have inj : Function.Injective chart := by
    intro z t he
    have hh := metric z t
    rw [he] at hh
    have hzt : dist z t ^ 2 = 0 := by simpa [sqDist] using hh.symm
    exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hzt)
  obtain ⟨⟨xo,yo⟩,⟨xu,yu⟩,⟨xv,yv⟩,⟨xw,yw⟩⟩ :=
    square_chart_corners o u v w ha hou hov huv how huw hvw
  have allowed (i : Fin 3) (z : Plane) (hz : z ∈ ([o,u,v,w] : List Plane)) :
      SquareAllowed y ((squareChart o u a (p i) - squareChart o u a z)^2 +
        (squareChart o v a (p i) - squareChart o v a z)^2) := by
    have met := square_chart_distance o u v ha hou hov huv (p i) z
    rcases lengths i z hz with h | h | h
    · left
      apply mul_left_cancel₀ ha.ne'
      simpa [h] using met
    · right; left
      apply mul_left_cancel₀ ha.ne'
      simpa [h,mul_comm] using met
    · exact Or.inr (Or.inr (mul_left_cancel₀ ha.ne' (met.trans h)))
  apply square_seven_impossible y hy (chart ∘ p) (inj.comp hinj)
  · intro i
    change squareSees y (squareChart o u a (p i)) (squareChart o v a (p i))
    exact ⟨by simpa only [xo,yo,sub_neg_eq_add] using allowed i o (by simp),
      by simpa only [xu,yu,sub_neg_eq_add] using allowed i u (by simp),
      by simpa only [xv,yv,sub_neg_eq_add] using allowed i v (by simp),
      by simpa only [xw,yw,sub_neg_eq_add] using allowed i w (by simp)⟩
  · intro i j hij
    apply (mul_le_mul_iff_right₀ ha).mp
    exact (metric (p i) (p j)).le.trans (diam i j hij)

open Erdos132.FiveColors

/-- Exclusion of the whole ratio-two branch with any ordering of the four
anchors, any positive common scale, and the diameter as third length. -/
theorem ratio_two_seven_impossible (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    {a y : ℝ} (ha : 0 < a) (hy : 2 < y) (hinj : Function.Injective p)
    (anchor : ∀ i j, i ≠ j → sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = 2*a)
    (crossing : ∀ i j, sqDist (p i) (q j) = a ∨ sqDist (p i) (q j) = 2*a ∨
                        sqDist (p i) (q j) = a*y)
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ a*y) : False := by
  classical
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j) ≠ a)
  have labels (i j) (hij : i ≠ j) : sqDist (q i) (q j) = a * weight (lab i j) 2 := by
    rcases anchor i j hij with h | h
    · simp [lab,h,weight]
    · have ne : sqDist (q i) (q j) ≠ a := by linarith
      simpa [lab,ne,weight,mul_comm] using h
  obtain ⟨σ,h⟩ := reindex_ratio_two q lab ha labels
  obtain ⟨ou,ov,uw,vw,ow,uv⟩ := h
  apply scaled_square_seven_impossible _ _ _ _ ha hy ou ov uv ow uw vw p hinj _ diam
  intro i z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h | h | h | h <;> subst z <;> exact crossing _ _

end Erdos132.Seven

#print axioms Erdos132.Seven.scaled_square_seven_impossible
#print axioms Erdos132.Seven.ratio_two_seven_impossible
