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
  have unit : c*(ε^2*(β/2)^2)=1 := by dsimp only [c]; field_simp [ep.ne', bp.ne'] <;> ring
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
      _ = _ := by dsimp only [c]; field_simp [ep.ne', bp.ne'] <;> ring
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

/-- The tuple event is literal and shared by all right vertices. The retained
probability applies to the original left distribution, including any zero weights. -/
theorem actual_4096_common_probes {I X : Type*} [Fintype I] [Fintype X]
    (P : I → ℝ) (V : X → ℝ) (R : I → X → ℝ) {δ : ℝ}
    (np : ∀ i, 0 ≤ P i) (nv : ∀ x, 0 ≤ V x) (nr : ∀ i x, 0 ≤ R i x)
    (cap : ∀ i x, R i x ≤ 1) (p1 : (∑ i, P i)=1) (v1 : (∑ x, V x)=1)
    (dp : 0 < δ) (small : δ ≤ 1/32) (density : δ ≤ ∑ x, V x*∑ i, P i*R i x) :
    let t := 4096
    let β := δ^t
    let ε := δ^4194304
    let bad (q : X × X) := (∑ i, P i*(R i q.1*R i q.2)) < δ^4096
    let W (q : X × X) := if bad q then V q.1*V q.2 else 0
    let b (s : Fin t → I) := ∑ x, V x*tupleHit R s x
    let U (s : Fin t → I) := ∑ q : X × X, W q*(tupleHit R s q.1*tupleHit R s q.2)
    β/4 ≤ ∑ s : Fin t → I, if β/2 ≤ b s ∧ U s ≤ ε^2*(b s)^2 then tupleWeight P s else 0 := by
  classical
  intro t β ε bad W b U
  have total : (∑ s : Fin t → I, tupleWeight P s)=1 := by
    simpa [p1,tupleWeight] using
      (Fintype.prod_sum (fun (_ : Fin t) (i : I) => P i)).symm
  have pos (s : Fin t → I) : 0 ≤ tupleWeight P s := prod_nonneg (fun j _ => np (s j))
  have hitPos (s : Fin t → I) (x : X) : 0 ≤ tupleHit R s x :=
    prod_nonneg (fun j _ => nr (s j) x)
  have live (s : Fin t → I) : b s ≤ 1 := by
    apply le_trans _ v1.le
    apply sum_le_sum
    intro x _
    have hhit : tupleHit R s x ≤ 1 :=
      prod_le_one (fun j _ => nr (s j) x) (fun j _ => cap (s j) x)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hhit (nv x)
  have nonneg (s : Fin t → I) : 0 ≤ U s := by
    apply sum_nonneg
    intro q _
    have hw : 0 ≤ W q := by
      dsimp only [W]; split_ifs <;> first | exact mul_nonneg (nv _) (nv _) | norm_num
    exact mul_nonneg hw (mul_nonneg (hitPos _ _) (hitPos _ _))
  have one := common_tuple_first_moment P V R t np nv nr v1 dp.le density
  have two := common_tuple_bad_pair_moment P V R t np nv nr v1 (pow_nonneg dp.le 4096)
  exact positive_good_probe_probability (fun s : Fin t → I => tupleWeight P s) b U
    (pow_pos dp t) (pow_pos dp 4194304) total pos live nonneg one
    (two.trans (fixed_4096_probe_budget δ dp small))

end E138Regularity.PhysicalProbeSampling
