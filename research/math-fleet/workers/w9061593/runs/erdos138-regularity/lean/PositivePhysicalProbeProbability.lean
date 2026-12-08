import ActualCommonProbeMoments

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Lower-tail removal and Markov's inequality keep positive probability of a
literal sample with both large mass and small relative poor-pair mass. -/
theorem positive_good_probe_probability {S : Type*} [Fintype S]
    (P b U : S → ℝ) {β ε : ℝ} (bp : 0 < β) (ep : 0 < ε)
    (prob : (∑ s, P s)=1) (np : ∀ s, 0 ≤ P s)
    (cap : ∀ s, b s ≤ 1) (nu : ∀ s, 0 ≤ U s)
    (first : β ≤ ∑ s, P s*b s)
    (second : (∑ s, P s*U s) ≤ ε^2*β^3/16) :
    β/4 ≤ ∑ s : S, if β/2 ≤ b s ∧ U s ≤ ε^2*(b s)^2 then P s else 0 := by
  classical
  let good (s : S) := β/2 ≤ b s ∧ U s ≤ ε^2*(b s)^2
  let c := 4/(ε^2*β^2)
  have cp : 0 ≤ c := by dsimp only [c]; positivity
  have unit : c*(ε^2*(β/2)^2)=1 := by dsimp only [c]; field_simp; ring
  have point (s : S) : b s ≤ β/2+(if good s then 1 else 0)+c*U s := by
    have nonneg := mul_nonneg cp (nu s)
    by_cases valid : good s
    · rw [if_pos valid]
      linarith [cap s]
    · rw [if_neg valid,add_zero]
      by_cases high : β/2 ≤ b s
      · have large : ε^2*(b s)^2 < U s := lt_of_not_ge (fun h => valid ⟨high,h⟩)
        have sq := pow_le_pow_left₀ (show 0 ≤ β/2 by positivity) high 2
        have h := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left sq (sq_nonneg ε)).trans large.le) cp
        rw [unit] at h
        linarith [cap s]
      · linarith [le_of_not_ge high]
  have aggregate := first.trans (sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (point s) (np s)))
  have goodSum : (∑ s : S, P s*(if good s then 1 else 0)) =
      ∑ s : S, if good s then P s else 0 := by
    apply sum_congr rfl
    intro s _
    by_cases hs : good s <;> simp [hs]
  have expr : (∑ s, P s*(β/2+(if good s then 1 else 0)+c*U s)) =
      β/2+(∑ s : S, if good s then P s else 0)+c*(∑ s, P s*U s) := by
    simp only [mul_add,sum_add_distrib,goodSum]
    rw [←sum_mul,prob,one_mul,mul_sum]
    congr 1
    apply sum_congr rfl
    intro s _
    ring
  rw [expr] at aggregate
  have bound : c*(∑ s, P s*U s) ≤ β/4 := by
    calc
      _ ≤ c*(ε^2*β^3/16) := mul_le_mul_of_nonneg_left second cp
      _ = _ := by dsimp only [c]; field_simp; ring
  change β/4 ≤ ∑ s : S, if good s then P s else 0
  linarith

/-- For the fixed 4096-sample choice, the available second moment pays the
absolute good-probe probability at every physical row. -/
theorem fixed_4096_probe_budget (δ : ℝ) (hd : 0 < δ) (small : δ ≤ 1/32) :
    (δ^4096)^4096 ≤ (δ^4194304)^2*(δ^4096)^3/16 := by
  have hd1 : δ ≤ 1 := by linarith
  have h16 : 16*δ ≤ 1 := by linarith
  have reduce : δ^16777216 ≤ δ^8400897 :=
    pow_le_pow_of_le_one hd.le hd1 (by norm_num)
  have shift : δ^8400897 = δ^8400896*δ := pow_succ _ _
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add]
  norm_num only [Nat.reduceMul,Nat.reduceAdd]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
  calc
    _ ≤ δ^8400897*16 := mul_le_mul_of_nonneg_right reduce (by norm_num)
    _ = δ^8400896*(16*δ) := by rw [shift]; ring
    _ ≤ δ^8400896*1 := mul_le_mul_of_nonneg_left h16 (pow_nonneg hd.le _)
    _ = _ := mul_one _

end E138Regularity.PhysicalProbeSampling
