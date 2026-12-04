module

public import PlanarGram
public import Mathlib.Geometry.Euclidean.Sphere.Basic

public section
namespace Erdos132.PlanarGram
open EuclideanGeometry

theorem not_three_common {ι : Type*} (p : ι → Plane) (hp : Function.Injective p)
    {a b c d e : ι} (hab : a ≠ b) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    {R S : ℝ}
    (hac : sqDist (p a) (p c) = R) (had : sqDist (p a) (p d) = R)
    (hae : sqDist (p a) (p e) = R) (hbc : sqDist (p b) (p c) = S)
    (hbd : sqDist (p b) (p d) = S) (hbe : sqDist (p b) (p e) = S) : False := by
  have compare {x y z : Plane} {q : ℝ} (hy : sqDist x y = q) (hz : sqDist x z = q) :
      dist y x = dist z x := by
    rw [dist_comm y x, dist_comm z x]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hy.trans hz.symm)
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have out := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim
    (hp.ne hab) (hp.ne hcd) rfl (compare had hac) (compare hae hac)
    rfl (compare hbd hbc) (compare hbe hbc)
  exact out.elim (fun h => hce (hp h).symm) (fun h => hde (hp h).symm)

theorem gramPolynomial_scale (A x y z u v w : ℝ) :
    gramPolynomial (A*x) (A*y) (A*z) (A*u) (A*v) (A*w) =
      A^3 * gramPolynomial x y z u v w := by
  unfold gramPolynomial
  ring

theorem gram_at_scale {ι : Type*} (p : ι → Plane) (w : ι → ι → ℝ)
    {A : ℝ} (hA : 0 < A) (hw : ∀ i j, i ≠ j → sqDist (p i) (p j) = A * w i j)
    (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    gramPolynomial (w a b) (w a c) (w a d) (w b c) (w b d) (w c d) = 0 := by
  have h := gram_eq_zero (p a) (p b) (p c) (p d)
  rw [hw a b hab, hw a c hac, hw a d had, hw b c hbc, hw b d hbd, hw c d hcd,
    gramPolynomial_scale] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hA.ne')

end Erdos132.PlanarGram

#print axioms Erdos132.PlanarGram.not_three_common
#print axioms Erdos132.PlanarGram.gramPolynomial_scale
#print axioms Erdos132.PlanarGram.gram_at_scale
