import Mathlib

namespace Erdos132.SquareSpokeSharpness
open scoped ComplexConjugate

private theorem coords (x z : ℂ) :
    (dist x z)^2=(x.re-z.re)^2+(x.im-z.im)^2 := by
  rw [Complex.dist_eq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [pow_two]

private theorem of_sq {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (eq : a^2=b^2) : a=b := by
  have zero : (a-b)*(a+b)=0 := by nlinarith
  rcases mul_eq_zero.mp zero with h|h <;> linarith

private theorem unit_square {u : ℂ} (h : ‖u‖=1) : u.re^2+u.im^2=1 := by
  have s:=Complex.normSq_eq_norm_sq u
  rw [Complex.normSq_apply,h] at s
  nlinarith

private theorem double_real {u : ℂ} (h : ‖u‖=1) : (u^2).re=2*u.re^2-1 := by
  have s:=unit_square h
  simp only [pow_two,Complex.mul_re]
  nlinarith

theorem unit_quadratic {u : ℂ} (h : ‖u‖=1) : u^2+5*u+1≠0 := by
  intro bad
  have eq : u^2+1= -(5:ℂ)*u := by linear_combination bad
  have bound:=norm_add_le (u^2) (1:ℂ)
  rw [eq,norm_mul,norm_pow,h] at bound
  norm_num at bound

/-- The first-polygon observer obstruction really can fail at order four.
Every spoke to the displayed square is either an internal side length or
one of its distances to a second, genuinely misaligned square. -/
theorem sharp :
    ∃ w p : ℂ, ‖w‖=1 ∧ w^8≠1 ∧ p≠0 ∧ ‖p‖≠1 ∧
      (∀z∈({1,Complex.I,-1,-Complex.I}:Finset ℂ),
        dist p z=dist (1:ℂ) Complex.I ∨ dist p z=dist 1 w) := by
  classical
  let a : ℝ:=Real.sqrt 3-1
  let b : ℝ:=Real.sqrt (1-a^2)
  have rt := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have rt0:=Real.sqrt_nonneg (3:ℝ)
  have poly : a^2+2*a=2 := by dsimp [a];nlinarith
  have pos : 0<a := by dsimp [a];nlinarith
  have lt : a<1 := by dsimp [a];nlinarith
  have lb : 1/2<a^2 := by
    have upper : a<3/4 := by dsimp [a];nlinarith
    linarith
  have ub : a^2<1 := by nlinarith [mul_pos (sub_pos.mpr lt) (show 0<1+a by linarith)]
  have bb : b^2=1-a^2 := Real.sq_sqrt (by linarith)
  let w : ℂ:=⟨a,b⟩
  let p : ℂ:=⟨a/2,-a/2⟩
  have wunit : ‖w‖=1 := by
    apply of_sq (norm_nonneg _) (by norm_num)
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change a*a+b*b=(1:ℝ)^2
    nlinarith
  have eight : w^8≠1 := by
    intro e
    have four : (w^4-1)*(w^4+1)=0 := by linear_combination e
    have s := double_real wunit
    have squnit : ‖w^2‖=1 := by rw [norm_pow,wunit,one_pow]
    have t:=double_real squnit
    have two : (w^2).re=2*a^2-1 := s
    have fourre : (w^4).re=2*((w^2).re)^2-1 := by simpa only [←pow_mul] using t
    have lo : 0<(w^2).re := by linarith
    have hi : (w^2).re<1 := by linarith
    have l : -1<(w^4).re := by nlinarith [sq_pos_of_pos lo]
    have h : (w^4).re<1 := by
      nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+(w^2).re by linarith)]
    rcases mul_eq_zero.mp four with d|d
    · have r:=congrArg Complex.re d
      simp at r
      linarith
    · have r:=congrArg Complex.re d
      simp at r
      linarith
  have np : p≠0 := by
    intro e
    have z:=congrArg Complex.re e
    change a/2=0 at z
    linarith
  have op : ‖p‖≠1 := by
    intro e
    have r:=unit_square e
    change (a/2)^2+(-a/2)^2=1 at r
    nlinarith
  refine ⟨w,p,wunit,eight,np,op,?_⟩
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · right
    apply of_sq dist_nonneg dist_nonneg
    rw [coords,coords]
    simp [p,w]
    nlinarith
  · left
    apply of_sq dist_nonneg dist_nonneg
    rw [coords,coords]
    simp [p]
    nlinarith
  · left
    apply of_sq dist_nonneg dist_nonneg
    rw [coords,coords]
    simp [p]
    nlinarith
  · right
    apply of_sq dist_nonneg dist_nonneg
    rw [coords,coords]
    simp [p,w]
    nlinarith

end Erdos132.SquareSpokeSharpness
#print axioms Erdos132.SquareSpokeSharpness.unit_quadratic
#print axioms Erdos132.SquareSpokeSharpness.sharp
