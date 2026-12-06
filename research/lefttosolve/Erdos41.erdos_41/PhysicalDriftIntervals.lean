module

prelude
public import BilateralDriftIntervals
public import PhysicalCountModulus

@[expose] public section
namespace Erdos41.PhysicalDriftIntervals
open Set CubicLimitBins CubicCountInterpolation CubicDilationObstruction CubicSlowVariation
open BilateralCountingEquivalence

private theorem cube_value (A : Set ℕ) (u : ℕ) : normalized A (u^3)=density A u := by
  unfold normalized density
  rw [Nat.cast_pow,cubert,←card_prefix]
  rfl

/-- An excursion under the third power of a multiplier yields a
same-sign excursion under the multiplier at one of three explicit starts. -/
theorem step (f : ℕ→ℝ) (q x : ℕ) (qp : 0<q) (δ : ℝ) (large : δ≤f (q^3*x)-f x) :
    ∃b : ℕ,1≤b ∧ b≤q^2 ∧ δ/3≤f (q*(b*x))-f (b*x) := by
  have one : 1≤q^2 := Nat.pow_pos qp
  have mid : q≤q^2 := Nat.le_self_pow (by decide) q
  by_cases first : δ/3≤f (q*x)-f x
  · exact ⟨1,by decide,one,by simpa using first⟩
  by_cases second : δ/3≤f (q*(q*x))-f (q*x)
  · exact ⟨q,qp,mid,second⟩
  have a : q*(q*x)=q^2*x := by ring
  have b : q*(q^2*x)=q^3*x := by ring
  refine ⟨q^2,one,le_rfl,?_⟩
  rw [a] at second
  rw [b]
  push_neg at first second
  linarith

private theorem geometry (v H k C b u : ℕ) (hp : 0<H) (bp : 0<b) (bsmall : b≤9)
    (vu : v≤H*u) (uv : u≤H*v) (start : H*(k+2)≤v) (width : H^3*k^3≤C)
    (cover : 9*H^3≤C) :
    1<b*u^3 ∧ k^3≤b*u^3 ∧ v^3≤C*(b*u^3) ∧ b*u^3≤C*v^3 ∧
    ∀h : ℕ,C*h≤v^3 → k^3*h≤b*u^3 := by
  have ku : k+2≤u := by
    by_contra! bad
    have e := Nat.mul_lt_mul_of_pos_left bad hp
    omega
  have ub : u^3≤b*u^3 := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (u^3) (show 1≤b by omega)
  have up : 1<u^3 := by
    have e := Nat.pow_le_pow_left (show 2≤u by omega) 3
    norm_num at e
    omega
  have small : k^3≤u^3 := Nat.pow_le_pow_left (by omega) 3
  have l := Nat.pow_le_pow_left vu 3
  have r := Nat.pow_le_pow_left uv 3
  rw [Nat.mul_pow] at l r
  have l' : v^3≤H^3*(b*u^3) := l.trans (Nat.mul_le_mul_left (H^3) ub)
  have hc : H^3≤C := by omega
  have end' : b*u^3≤C*v^3 := calc
    b*u^3 ≤ 9*u^3 := Nat.mul_le_mul_right _ bsmall
    _ ≤ 9*(H^3*v^3) := Nat.mul_le_mul_left _ r
    _ = (9*H^3)*v^3 := by rw [Nat.mul_assoc]
    _ ≤ C*v^3 := Nat.mul_le_mul_right _ cover
  refine ⟨up.trans_le ub,small.trans ub,l'.trans (Nat.mul_le_mul_right _ hc),end',?_⟩
  intro h hh
  have e := (Nat.mul_le_mul_right h width).trans (hh.trans l')
  rw [Nat.mul_assoc] at e
  by_contra! bad
  have t := Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos hp : 0<H^3)
  omega

/-- A dense cube cutoff yields two intervals of consecutive ORIGINAL
integer radii carrying opposite excursions under the same physical
multiplier 2 or 3. Both intervals have macroscopic physical length. -/
theorem intervals (P : ℕ) (pp : 0<P) :
    ∃C : ℕ,∃ε : ℝ,0<C ∧ 0<ε ∧ ∀ A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,C≤v →
      v≤P*count A v → ∃q x y : ℕ,(q=2 ∨ q=3) ∧
      v^3≤C*x ∧ x≤C*v^3 ∧ v^3≤C*y ∧ y≤C*v^3 ∧
      ∀h : ℕ,C*h≤v^3 →
        ε≤normalized A (q*(x+h))-normalized A (x+h) ∧
        normalized A (q*(y+h))-normalized A (y+h)≤ -ε := by
  obtain ⟨H,δ,hp,dp,all⟩ := BilateralDriftIntervals.intervals P pp
  obtain ⟨k,chosen⟩ := exists_nat_gt (144/δ)
  have kreal := (div_lt_iff₀ dp).mp chosen
  have kp : 0<k := by
    by_contra! z
    have e : k=0 := by omega
    simp [e] at kreal
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have noise : 24/(k:ℝ)≤δ/6 := (div_le_iff₀ kr).mpr (by linarith)
  let C := H+H*(k+2)+H^3*k^3+9*H^3+1
  have width : H^3*k^3≤C := by unfold C; omega
  have cover : 9*H^3≤C := by unfold C; omega
  have start : H*(k+2)≤C := by unfold C; omega
  have old : H≤C := by unfold C; omega
  refine ⟨C,δ/6,by omega,by positivity,?_⟩
  intro A B3 v late dense
  obtain ⟨q,u,w,prime,vu,uv,vw,wv,blocks⟩ := all A B3 v (old.trans late) dense
  have qp : 0<q := by rcases prime with rfl|rfl <;> decide
  have cap : q^2≤9 := by rcases prime with rfl|rfl <;> decide
  have a := blocks 0 (by simp)
  simp only [Nat.add_zero] at a
  have cube (z : ℕ) : normalized A (q^3*z^3)=density A (q*z) := by
    rw [←Nat.mul_pow,cube_value]
  have up : δ≤normalized A (q^3*u^3)-normalized A (u^3) := by
    rw [cube,cube_value]
    exact a.1
  have down : δ≤(-normalized A (q^3*w^3))-(-normalized A (w^3)) := by
    rw [cube,cube_value]
    linarith [a.2]
  obtain ⟨b,bp,bc,high⟩ := step (normalized A) q (u^3) qp δ up
  obtain ⟨d,de,dc,low⟩ := step (fun n => -normalized A n) q (w^3) qp δ down
  obtain ⟨xp,kx,vx,xv,lx⟩ := geometry v H k C b u hp bp (bc.trans cap) vu uv (start.trans late) width cover
  obtain ⟨yp,ky,vy,yv,ly⟩ := geometry v H k C d w hp de (dc.trans cap) vw wv (start.trans late) width cover
  refine ⟨q,b*u^3,d*w^3,prime,vx,xv,vy,yv,?_⟩
  intro h hh
  have X := abs_le.mp (PhysicalCountModulus.drift A B3 q (b*u^3) h k qp xp kp kx (lx h hh))
  have Y := abs_le.mp (PhysicalCountModulus.drift A B3 q (d*w^3) h k qp yp kp ky (ly h hh))
  change δ/3≤(-normalized A (q*(d*w^3)))-(-normalized A (d*w^3)) at low
  exact ⟨by linarith [X.1],by linarith [Y.2]⟩

end Erdos41.PhysicalDriftIntervals
#print axioms Erdos41.PhysicalDriftIntervals.step
#print axioms Erdos41.PhysicalDriftIntervals.intervals
