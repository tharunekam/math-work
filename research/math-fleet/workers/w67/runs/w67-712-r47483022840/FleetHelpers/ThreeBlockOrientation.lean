import FleetHelpers.BlockOrientation
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace FleetHelpers.ThreeBlockOrientation
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I : Type*} [Fintype I]

/-- Weighted variance about a specified number dominates the squared displacement
of the mean. Zero individual weights are allowed. -/
theorem mean_square (x o : I → ℝ) (t : ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    ((∑ i,x i*o i)-t)^2 ≤ ∑ i,x i*(o i-t)^2 := by
  let m : ℝ := ∑ i,x i*o i
  have point (i : I) : x i*(o i-t)^2 = x i*(o i-m)^2+
      (2*(m-t))*(x i*o i)+(t^2-m^2)*x i := by ring
  have id := congrArg (fun f : I → ℝ => ∑ i,f i) (funext point)
  simp only [sum_add_distrib,← mul_sum,hx,mul_one] at id
  change (m-t)^2 ≤ _
  change (∑ i,x i*(o i-t)^2) = (∑ i,x i*(o i-m)^2)+ 2*(m-t)*m+(t^2-m^2) at id
  have pos := sum_nonneg (s := (univ : Finset I)) (fun i _ => mul_nonneg (xn i) (sq_nonneg (o i-m)))
  nlinarith only [pos,id]

theorem residual (s : Fin 3 → ℝ) (unit : ∑ b,s b=1) :
    (∑ b,s b*(1/3-s b)*(2/3-s b)) = 3*(s 0-1/3)*(s 1-1/3)*(s 2-1/3) := by
  simp only [Fin.sum_univ_three] at unit ⊢
  have h : s 2=1-s 0-s 1 := by linarith only [unit]
  rw [h]
  ring

theorem exact_gap (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (x : I → ℝ) (hx : ∑ i,x i=1) :
    5/9-score (entry c r) x = 3*(∑ i,x i*(outMass r x i-1/3)^2)+
      3*(mass c x 0-1/3)*(mass c x 1-1/3)*(mass c x 2-1/3) := by
  have h := BlockOrientation.exact_gap c r asym inside across x hx
  rw [residual _ (BlockOrientation.mass_sum c x hx)] at h
  exact h.symm

/-- In the three sectors with two small blocks the signed cubic is nonnegative.
The orientations between individual vertices are arbitrary. -/
theorem cap (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1)
    (sector : 0 ≤ (mass c x 0-1/3)*(mass c x 1-1/3)*(mass c x 2-1/3)) :
    score (entry c r) x ≤ 5/9 := by
  have pos := sum_nonneg (s := (univ : Finset I))
    (fun i _ => mul_nonneg (xn i) (sq_nonneg (outMass r x i-1/3)))
  nlinarith only [exact_gap c r asym inside across x hx, pos, sector]

/-- A mass-only test extending the signed-cubic sectors. -/
theorem quartic_lower (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    3/4*((mass c x 0-1/3)^2+(mass c x 1-1/3)^2+(mass c x 2-1/3)^2)^2+
      3*(mass c x 0-1/3)*(mass c x 1-1/3)*(mass c x 2-1/3) ≤ 5/9-score (entry c r) x := by
  have hp := BlockOrientation.pair_identity c r asym inside across x hx
  have ht := BlockOrientation.mass_sum c x hx
  simp only [Fin.sum_univ_three] at hp ht
  have hm : (∑ i,x i*outMass r x i)-1/3 =
      -((mass c x 0-1/3)^2+(mass c x 1-1/3)^2+(mass c x 2-1/3)^2)/2 := by
    nlinarith only [hp,ht]
  have h := mean_square x (outMass r x) (1/3) xn hx
  rw [hm] at h
  rw [exact_gap c r asym inside across x hx]
  nlinarith only [h]

#print axioms exact_gap
#print axioms cap
#print axioms quartic_lower
end FleetHelpers.ThreeBlockOrientation
