import FleetHelpers.MultipartiteStability

noncomputable section
namespace FleetHelpers.MultipartiteMassError
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

theorem scalar (H d V m : ℝ) (nz : 0≤V) (identity : H+3*V+(2/3)*(m-1/3)=d)
    (mean : (m-1/3)^2≤V) (gap : (3/4)*V≤d) : 27*(max (H-d) 0)^2≤16*d := by
  by_cases h : H≤d
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [gap,nz]
  · have pos := sub_pos.mpr (lt_of_not_ge h)
    rw [max_eq_left pos.le]
    have lo : H-d≤(2/3)*(1/3-m) := by linarith only [identity,nz]
    have hi : 0≤(2/3)*(1/3-m)+(H-d) := by linarith only [lo,pos]
    have cmp := mul_nonneg (sub_nonneg.mpr lo) hi
    nlinarith only [cmp,mean,gap]

/-- The weighted squared distance of the class masses from one third
is at most the score deficit plus a term of order its square root,
in a division-free formulation. -/
theorem block_mass_stability (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    27*(max ((∑ b,mass c x b*(mass c x b-1/3)^2)-(5/9-score (entry c r) x)) 0)^2 ≤
      16*(5/9-score (entry c r) x) := by
  let s := mass c x
  let o := outMass r x
  let V := ∑ i,x i*(o i-1/3)^2
  have pair : 2*(∑ i,x i*o i)=1-∑ b,(s b)^2 := BlockOrientation.pair_identity c r asym inside across x hx
  have exactGap := (BlockOrientation.exact_gap c r asym inside across x hx).symm
  change 5/9-score (entry c r) x = 3*V+∑ b,s b*(1/3-s b)*(2/3-s b) at exactGap
  have sm : ∑ b,s b=1 := BlockOrientation.mass_sum c x hx
  have point (b : B) : s b*(1/3-s b)*(2/3-s b) = s b*(s b-1/3)^2+(1/9)*s b-(1/3)*(s b)^2 := by ring
  simp only [point,sum_sub_distrib,sum_add_distrib,← mul_sum,sm,mul_one] at exactGap
  apply scalar _ _ V (∑ i,x i*o i)
  · exact sum_nonneg fun i _=>mul_nonneg (xn i) (sq_nonneg _)
  · change (∑ b,s b*(s b-1/3)^2)+3*V+(2/3)*((∑ i,x i*o i)-1/3)=_
    linarith only [exactGap,pair]
  · exact ThreeBlockOrientation.mean_square x o (1/3) xn hx
  · exact MultipartiteStability.variance_gap c r asym inside across free x xn hx

#print axioms block_mass_stability
end FleetHelpers.MultipartiteMassError
