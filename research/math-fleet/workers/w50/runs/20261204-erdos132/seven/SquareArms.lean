import SquareExtension
import SquareDirections

namespace Erdos132.Seven

/-- Allowed squared distances in a seven-site counterexample with a unit
square as its four frequent-only anchors. -/
abbrev SquareAllowed (y d : ℝ) := d = 1 ∨ d = 2 ∨ d = y

/-- The square is centered at zero and has side length one. -/
def squareSees (y u v : ℝ) : Prop :=
  SquareAllowed y ((u+1/2)^2+(v+1/2)^2) ∧
  SquareAllowed y ((u-1/2)^2+(v+1/2)^2) ∧
  SquareAllowed y ((u+1/2)^2+(v-1/2)^2) ∧
  SquareAllowed y ((u-1/2)^2+(v-1/2)^2)

private theorem radius_bounds (y r : ℝ) (hy : 2 < y) (hr : 0 ≤ r)
    (lo : SquareAllowed y (r^2-r+1/2)) (hi : SquareAllowed y (r^2+r+1/2)) :
    1 < r ∧ y = r^2+r+1/2 := by
  have low : 1 ≤ r^2-r+1/2 := by rcases lo with h | h | h <;> linarith
  have big : 1 < r := by
    by_contra! h
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
  refine ⟨big, ?_⟩
  rcases hi with h | h | h
  · nlinarith [sq_nonneg (r-1)]
  · nlinarith [sq_nonneg (r-1)]
  · exact h.symm

private theorem signed_radius (y t : ℝ) (hy : 2 < y)
    (lo : SquareAllowed y (t^2-t+1/2)) (hi : SquareAllowed y (t^2+t+1/2)) :
    1 < |t| ∧ y = |t|^2+|t|+1/2 := by
  rcases le_total 0 t with pos | neg
  · rw [abs_of_nonneg pos]
    exact radius_bounds y t hy pos lo hi
  · rw [abs_of_nonpos neg]
    apply radius_bounds y (-t) hy (by linarith)
    · convert hi using 1; ring
    · convert lo using 1; ring

/-- The points lie on the two bisectors and all occupy the same radius,
which the largest squared length y determines. -/
theorem square_bisector_radius (y u v : ℝ) (hy : 2 < y) (h : squareSees y u v) :
    (u=0 ∧ 1 < |v| ∧ y= |v|^2+|v|+1/2) ∨ (v=0 ∧ 1 < |u| ∧ y= |u|^2+|u|+1/2) := by
  obtain ⟨hd,he,hf,hg⟩ := h
  have equations := square_code_equations (u+1/2) (v+1/2)
  dsimp only at equations
  rw [show u+1/2-1 = u-1/2 by ring, show v+1/2-1 = v-1/2 by ring] at equations
  rcases square_code_bisector y _ _ _ _ hy hd he hf hg equations.1 equations.2 with h | h
  · have hu : u=0 := by linarith only [h.1]
    subst u
    left
    refine ⟨rfl,signed_radius y v hy ?_ ?_⟩
    · convert hf using 1; ring
    · convert hd using 1; ring
  · have hv : v=0 := by linarith only [h.1]
    subst v
    right
    refine ⟨rfl,signed_radius y u hy ?_ ?_⟩
    · convert he using 1; ring
    · convert hd using 1; ring

private theorem same_radius {r s : ℝ} (hr : 1<r) (hs : 1<s)
    (h : r^2+r+1/2 = s^2+s+1/2) : r=s := by
  have fact : (r-s)*(r+s+1)=0 := by linarith only [h]
  rcases mul_eq_zero.mp fact with h | h <;> linarith

private theorem square_arm_coordinates (y u v : ℝ) (hy : 2 < y) (h : squareSees y u v) :
    ∃ (r : ℝ) (a : Fin 4), 1 < r ∧ y=r^2+r+1/2 ∧ u=squareX a r ∧ v=squareY a r := by
  rcases square_bisector_radius y u v hy h with ⟨hu,hr,eq⟩ | ⟨hv,hr,eq⟩
  · rcases le_total 0 v with hp | hn
    · refine ⟨|v|,1,hr,eq,hu,?_⟩
      change v = |v|
      rw [abs_of_nonneg hp]
    · refine ⟨|v|,3,hr,eq,hu,?_⟩
      change v = -|v|
      simp [abs_of_nonpos hn]
  · rcases le_total 0 u with hp | hn
    · refine ⟨|u|,0,hr,eq,?_,hv⟩
      change u = |u|
      rw [abs_of_nonneg hp]
    · refine ⟨|u|,2,hr,eq,?_,hv⟩
      change u = -|u|
      simp [abs_of_nonpos hn]

open Erdos132.PlanarGram

/-- The four vertices of a centered side-one square cannot be extended by
three distinct planar sites with all squared lengths in {1,2,y} and y>2
the diameter squared. The three mutual distances only need the upper bound. -/
theorem square_seven_impossible (y : ℝ) (hy : 2<y) (p : Fin 3 → Plane)
    (distinct : Function.Injective p)
    (codes : ∀ i, squareSees y (p i 0) (p i 1))
    (diam : ∀ i j, i ≠ j → sqDist (p i) (p j) ≤ y) : False := by
  choose r a hr he hx hv using fun i => square_arm_coordinates y (p i 0) (p i 1) hy (codes i)
  have same (i : Fin 3) : r i = r 0 := same_radius (hr i) (hr 0) ((he i).symm.trans (he 0))
  have fx (i) : p i 0 = squareX (a i) (r 0) := (hx i).trans (congrArg _ (same i))
  have fy (i) : p i 1 = squareY (a i) (r 0) := (hv i).trans (congrArg _ (same i))
  have injective : Function.Injective a := by
    intro i j h
    apply distinct
    ext k
    fin_cases k
    · exact (fx i).trans ((congrArg (fun k => squareX k (r 0)) h).trans (fx j).symm)
    · exact (fy i).trans ((congrArg (fun k => squareY k (r 0)) h).trans (fy j).symm)
  obtain ⟨i,j,ne,far⟩ := three_arms_opposite_sq p a injective 0 0 (r 0)
    (fun i => by simpa using fx i) (fun i => by simpa using fy i)
  have bound := diam i j ne
  have tooFar := square_opposite_arms (r 0) (r 0) (hr 0) (hr 0)
  rw [far,he 0] at bound
  linarith only [bound,tooFar]

end Erdos132.Seven
#print axioms Erdos132.Seven.square_bisector_radius

#print axioms Erdos132.Seven.square_seven_impossible
