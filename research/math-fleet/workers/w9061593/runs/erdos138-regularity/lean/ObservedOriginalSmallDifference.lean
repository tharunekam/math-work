import NormalizedOriginalProbeRow
import WeightedSmallDifferenceCore

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open E138Regularity.OriginalWeightedNeighborhood

/-- The uncensored observed right weight after choosing a literal physical
probe with its actual hidden outputs. -/
noncomputable def observedOriginalWeight {Z V : Type*} [Fintype Z] [Fintype V]
    [AddCommGroup Z] [AddCommGroup V] (μ : Z × V → ℝ) (s : Fin 4096 → Z × V) (x : Z × V) : ℝ :=
  (μ x)^2*tupleHit (fun i y => normalizedPairSums (Fintype.card Z:ℝ) μ (i+y)) s x

theorem weighted_core_on_shared_probe {Z V : Type*} [Fintype Z] [Fintype V]
    [AddCommGroup Z] [AddCommGroup V] [DecidableEq Z] [DecidableEq V]
    (μ : Z × V → ℝ) (s : Fin 4096 → Z × V) {e : ℝ} (ep : 0 < e) (ecap : e ≤ 1)
    (np : ∀ i, 0 ≤ μ i) (cp : ∀ i, μ i ≤ 1) (tot : (∑ i, μ i) ≤ Fintype.card Z)
    (good : goodRawProbe μ e s)
    (leftMass : (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, probeLeft μ (e/16) i)
    (rightMass : (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, (μ i)^2) :
    let p := (Fintype.card Z:ℝ)
    let δ := e^2/32
    let θ := δ^4096
    let ε := δ^4194304
    let Y := observedOriginalWeight μ s
    let b := ∑ x, Y x
    δ*p*θ/2 ≤ b ∧ (∀ x, 0 ≤ Y x ∧ Y x ≤ μ x) ∧
      ∃ C : Finset (Z × V), (∀ x ∈ C, 0 < Y x) ∧
        (∑ x : Z × V, if x ∈ C then 0 else Y x) ≤ ε*b ∧
        ((C-C).card:ℝ)*((b/2)*(θ*δ*p/2)^2) ≤ (4*p/(θ*δ))^4 := by
  classical
  intro p δ θ ε Y b
  have pp : 0 < p := by exact_mod_cast Fintype.card_pos
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have ds : δ ≤ 1/32 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using pow_le_pow_left₀ ep.le ecap 2
  have θp : 0 < θ := pow_pos dp _
  have εp : 0 < ε := pow_pos dp _
  have εs : ε ≤ 1/4 := by
    have d1 : δ ≤ 1 := by linarith
    have h := pow_le_pow_of_le_one dp.le d1 (show (1:ℕ) ≤ 4194304 by decide)
    dsimp only [ε]
    rw [pow_one] at h
    linarith
  let L := probeLeft μ (e/16)
  let l := ∑ i, L i
  let v := ∑ i, (μ i)^2
  let R := normalizedPairSums p μ
  let hit (x : Z × V) := tupleHit (fun i y => R (i+y)) s x
  let P := probWeight L
  let V₀ := probWeight (fun x => (μ x)^2)
  let deg (x y : Z × V) := ∑ i, P i*(R (i+x)*R (i+y))
  let poor (x y : Z × V) := deg x y < θ
  have lp : 0 < l := (mul_pos dp pp).trans_le leftMass
  have vp : 0 < v := (mul_pos dp pp).trans_le rightMass
  have left (i : Z × V) : 0 ≤ L i ∧ L i ≤ μ i := by
    dsimp only [L,probeLeft]; split_ifs <;> simp [np]
  obtain ⟨range,rt⟩ := pair_sums_probability_cap p pp μ np cp tot
  have hp (x : Z × V) : 0 ≤ hit x := prod_nonneg (fun j _ => (range _).1)
  have hc (x : Z × V) : hit x ≤ 1 := prod_le_one (fun j _ => (range _).1) (fun j _ => (range _).2)
  have ycap (x : Z × V) : 0 ≤ Y x ∧ Y x ≤ μ x := by
    refine ⟨mul_nonneg (sq_nonneg _) (hp x),?_⟩
    calc
      _ ≤ (μ x)^2*1 := mul_le_mul_of_nonneg_left (hc x) (sq_nonneg _)
      _ ≤ _ := by simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left (cp x) (np x)
  have scale (x : Z × V) : Y x=v*(V₀ x*hit x) := by
    change (μ x)^2*hit x=v*((μ x)^2/v*hit x)
    field_simp [vp.ne']
  let B₀ := probeMass V₀ (fun i y => R (i+y)) s
  have bscale : b=v*B₀ := by
    dsimp only [b,B₀,probeMass]
    rw [mul_sum]
    exact sum_congr rfl (fun x _ => scale x)
  have gb : θ/2 ≤ B₀ := good.1
  have bnd : δ*p*θ/2 ≤ b := by
    rw [bscale]
    calc
      _ = (δ*p)*(θ/2) := by ring
      _ ≤ _ := mul_le_mul rightMass gb (by positivity) vp.le
  have bp : 0 < b := (by positivity : 0 < δ*p*θ/2).trans_le bnd
  refine ⟨bnd,ycap,?_⟩
  apply dense_weighted_popular_sum_core pp dp θp εp εs L Y R
    (fun i => (left i).1) (fun i => (left i).2.trans (cp i))
    (fun i => (ycap i).1) (fun i => (ycap i).2.trans (cp i))
    (fun i => (range i).1) (fun i => (range i).2) leftMass
    ((sum_le_sum (fun i _ => (left i).2)).trans tot) rt bp poor
  · intro x w hw
    have h : θ ≤ deg x w := le_of_not_gt hw
    have eq : deg x w=(∑ i, L i*(R (i+x)*R (i+w)))/l := by
      dsimp only [deg,P,probWeight,l]
      rw [sum_div]
      exact sum_congr rfl (fun i _ => by ring)
    rw [eq] at h
    exact (le_div_iff₀ lp).mp h
  · let U := poorPairMass P V₀ (fun i y => R (i+y)) θ s
    have identity : (∑ x,∑ y, if poor x y then Y x*Y y else 0)=v^2*U := by
      dsimp only [U,poorPairMass]
      rw [Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases yes : poor x y
      · rw [if_pos yes,scale x,scale y]
        change _ = v^2*((if poor x y then V₀ x*V₀ y else 0)*(hit x*hit y))
        rw [if_pos yes]
        ring
      · rw [if_neg yes]
        change _ = v^2*((if poor x y then V₀ x*V₀ y else 0)*(hit x*hit y))
        simp [yes]
    have gu : U ≤ ε^2*B₀^2 := good.2
    rw [identity,bscale]
    calc
      _ ≤ v^2*(ε^2*B₀^2) := mul_le_mul_of_nonneg_left gu (sq_nonneg _)
      _ = _ := by ring

end E138Regularity.PhysicalProbeSampling
