import FleetHelpers.MultipartiteAdmissible

noncomputable section
namespace FleetHelpers.MultipartiteStability
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I B X : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

theorem variance_gap (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    (3/4)*(∑ i,x i*(outMass r x i-1/3)^2) ≤ 5/9-score (entry c r) x := by
  have gap := (BlockOrientation.exact_gap c r asym inside across x hx).symm
  have vn := sum_nonneg (s:=(univ : Finset I))
    (fun i _=>mul_nonneg (xn i) (sq_nonneg (outMass r x i-1/3)))
  exact MultipartiteDeficit.variance_gap (mass c x) (BlockOrientation.mass_nonneg c x xn)
    (BlockOrientation.mass_sum c x hx) _ _ vn gap
    (MultipartiteOrientation.two_heavy c r asym inside across free x xn hx)

theorem moment [Fintype X] (w z : X → ℝ) (t : ℝ) (wn : ∀ i,0≤w i) (wt : ∑ i,w i=1)
    (support : ∀ i,0<w i → z i=t) (F : ℝ → ℝ) : ∑ i,w i*F (z i)=F t := by
  calc
    (∑ i,w i*F (z i)) = ∑ i,w i*F t := by
      apply sum_congr rfl
      intro i _
      by_cases h : 0<w i
      · rw [support i h]
      · rw [le_antisymm (le_of_not_gt h) (wn i)]
        simp only [zero_mul]
    _ = F t := by rw [← sum_mul,wt,one_mul]

theorem zero_square [Fintype X] (w z : X → ℝ) (t : ℝ) (wn : ∀ i,0≤w i)
    (zero : ∑ i,w i*(z i-t)^2 = 0) : ∀ i,0<w i → z i=t := by
  intro i hi
  have nonneg (j : X) : 0≤w j*(z j-t)^2 := mul_nonneg (wn j) (sq_nonneg _)
  have le := single_le_sum (f:=fun j=>w j*(z j-t)^2) (fun j _=>nonneg j) (mem_univ i)
  rw [zero] at le
  have e := le_antisymm le (nonneg i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hi.ne'))

theorem equality_iff (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) :
    score (entry c r) x=5/9 ↔
      (∀ b,0<mass c x b → mass c x b=1/3) ∧ (∀ i,0<x i → outMass r x i=1/3) := by
  let s := mass c x
  let o := outMass r x
  have sn : ∀ b,0≤s b := BlockOrientation.mass_nonneg c x xn
  have sm : ∑ b,s b=1 := BlockOrientation.mass_sum c x hx
  have score : TournamentPattern.score (entry c r) x=1-(∑ b,(s b)^3)-3*(∑ i,x i*(o i)^2) :=
    BlockOrientation.score_identity c r asym inside x hx
  constructor
  · intro sat
    have positive := sum_nonneg (s:=(univ : Finset I))
      (fun i _=>mul_nonneg (xn i) (sq_nonneg (o i-1/3)))
    have bound := variance_gap c r asym inside across free x xn hx
    rw [sat] at bound
    change (3/4)*(∑ i,x i*(o i-1/3)^2)≤_ at bound
    have zo : ∑ i,x i*(o i-1/3)^2=0 := by linarith only [bound,positive]
    have reg := zero_square x o (1/3) xn zo
    have one := moment x o (1/3) xn hx reg (fun z=>z)
    have two := moment x o (1/3) xn hx reg (fun z=>z^2)
    have pairs : 2*(∑ i,x i*o i)=1-∑ b,(s b)^2 := BlockOrientation.pair_identity c r asym inside across x hx
    have h₂ : ∑ b,(s b)^2=1/3 := by linarith only [pairs,one]
    have h₃ : ∑ b,(s b)^3=1/9 := by linarith only [score,sat,two]
    have point (b : B) : s b*(s b-1/3)^2=(s b)^3-(2/3)*(s b)^2+(1/9)*s b := by ring
    have zs : ∑ b,s b*(s b-1/3)^2=0 := by
      simp only [point,sum_sub_distrib,sum_add_distrib,← mul_sum,h₂,h₃,sm]
      norm_num
    exact ⟨zero_square s s (1/3) sn zs,reg⟩
  · rintro ⟨weights,reg⟩
    have atoms := moment x o (1/3) xn hx reg (fun z=>z^2)
    have blocks := moment s s (1/3) sn sm weights (fun z=>z^2)
    have poweq : ∑ b,(s b)^3=∑ b,s b*(s b)^2 := sum_congr rfl fun b _=>by ring
    linarith only [atoms,blocks,score,poweq]

#print axioms variance_gap
#print axioms equality_iff
end FleetHelpers.MultipartiteStability
