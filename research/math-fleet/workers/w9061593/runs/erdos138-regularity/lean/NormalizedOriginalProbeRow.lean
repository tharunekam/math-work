import OriginalGraphWeight
import NormalizePhysicalNeighborhood
import SharedPhysicalProbes

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open E138Regularity.OriginalWeightedNeighborhood

variable {Z V : Type*} [AddCommGroup Z] [AddCommGroup V] [Fintype Z] [Fintype V]

noncomputable def probeLeft {K : Type*} (μ : K → ℝ) (u : ℝ) (i : K) : ℝ :=
  if u ≤ μ i then μ i else 0

noncomputable def probWeight {K : Type*} [Fintype K] (L : K → ℝ) (i : K) : ℝ :=
  L i/(∑ k : K, L k)

noncomputable def probeMass {K : Type*} [Fintype K] (V₀ : K → ℝ)
    (R : K → K → ℝ) {t : ℕ} (s : Fin t → K) : ℝ :=
  ∑ x : K, V₀ x*tupleHit R s x

noncomputable def poorPairMass {K : Type*} [Fintype K] (P V₀ : K → ℝ)
    (R : K → K → ℝ) (θ : ℝ) {t : ℕ} (s : Fin t → K) : ℝ := by
  classical
  let poor (q : K × K) := (∑ i, P i*(R i q.1*R i q.2)) < θ
  exact ∑ q : K × K, (if poor q then V₀ q.1*V₀ q.2 else 0)*
    (tupleHit R s q.1*tupleHit R s q.2)

noncomputable def goodRawProbe (μ : Z × V → ℝ) (e : ℝ) (s : Fin 4096 → Z × V) : Prop :=
  let δ := e^2/32
  let P := probWeight (probeLeft μ (e/16))
  let V₀ := probWeight (fun x => (μ x)^2)
  let R (i x : Z × V) := normalizedPairSums (Fintype.card Z:ℝ) μ (i+x)
  let b := probeMass V₀ R s
  δ^4096/2 ≤ b ∧ poorPairMass P V₀ R (δ^4096) s ≤ (δ^4194304)^2*b^2

/-- On every physical row with the visible-neighborhood lower bound, the
actual normalized left sampling law gives positive mass to the shared-probe
event and has uniformly small physical marginals. -/
theorem observable_row_shares_actual_probes (μ : Z × V → ℝ) {e : ℝ} (ep : 0 < e) (ecap : e ≤ 1)
    (np : ∀ k, 0 ≤ μ k) (cap : ∀ k, μ k ≤ 1)
    (fiber : ∀ z, (∑ v : V, μ (z,v)) ≤ 1)
    (total : (∑ k, μ k) ≤ Fintype.card Z)
    (visible : (e^2/32)*(Fintype.card Z:ℝ)^2 ≤
      interaction (probeLeft μ (e/16)) (fun x => (μ x)^2)
        (normalizedPairSums (Fintype.card Z:ℝ) μ)) :
    let p := (Fintype.card Z:ℝ)
    let δ := e^2/32
    let P := probWeight (probeLeft μ (e/16))
    (∀ i, 0 ≤ P i) ∧ (∀ z, (∑ v : V, P (z,v)) ≤ 1/(δ*p)) ∧
      δ^4096/4 ≤ ∑ s : Fin 4096 → Z × V, if goodRawProbe μ e s then tupleWeight P s else 0 := by
  classical
  intro p δ P
  have pp : 0 < p := by exact_mod_cast Fintype.card_pos
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have small : δ ≤ 1/32 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using pow_le_pow_left₀ ep.le ecap 2
  let L := probeLeft μ (e/16)
  let Vt (x : Z × V) := (μ x)^2
  let R (i x : Z × V) := normalizedPairSums p μ (i+x)
  have luv (i : Z × V) : 0 ≤ L i ∧ L i ≤ μ i := by
    dsimp only [L,probeLeft]
    split_ifs <;> simp [np]
  have vuv (x : Z × V) : 0 ≤ Vt x ∧ Vt x ≤ μ x :=
    ⟨sq_nonneg _,by simpa only [Vt,pow_two,mul_one] using mul_le_mul_of_nonneg_left (cap x) (np x)⟩
  obtain ⟨range,_⟩ := pair_sums_probability_cap p pp μ np cap total
  obtain ⟨lm,vm,p1,v1,den⟩ := normalize_original_neighborhood pp dp L Vt R
    (fun i => (luv i).1) (fun x => (vuv x).1) (fun i x => (range (i+x)).2)
    ((sum_le_sum (fun i _ => (luv i).2)).trans total) ((sum_le_sum (fun x _ => (vuv x).2)).trans total) visible
  have lp : 0 < ∑ i : Z × V, L i := (mul_pos dp pp).trans_le lm
  have vp : 0 < ∑ i : Z × V, Vt i := (mul_pos dp pp).trans_le vm
  have ppos (i : Z × V) : 0 ≤ P i := div_nonneg (luv i).1 lp.le
  refine ⟨ppos,?_,?_⟩
  · intro z
    change (∑ v : V, L (z,v)/(∑ i, L i)) ≤ 1/(δ*p)
    rw [←sum_div]
    calc
      _ ≤ 1/(∑ i, L i) := div_le_div_of_nonneg_right
        ((sum_le_sum (fun v _ => (luv (z,v)).2)).trans (fiber z)) lp.le
      _ ≤ _ := one_div_le_one_div_of_le (mul_pos dp pp) lm
  · exact actual_4096_common_probes P (probWeight Vt) R ppos
      (fun x => div_nonneg (vuv x).1 vp.le) (fun i x => (range (i+x)).1)
      (fun i x => (range (i+x)).2) p1 v1 dp small den

/-- A positive shared probability makes each individual hidden mark one of
the genuine large atoms of the original empirical distribution. -/
theorem all_probe_marks_authentic {K : Type*} [Fintype K] (μ : K → ℝ) (u : ℝ)
    {t : ℕ} (s : Fin t → K) (positive : 0 < tupleWeight (probWeight (probeLeft μ u)) s) :
    ∀ j, u ≤ μ (s j) := by
  classical
  intro j
  by_contra! hj
  have zero : probWeight (probeLeft μ u) (s j)=0 := by
    simp [probWeight,probeLeft,not_le.mpr hj]
  have vanishes : tupleWeight (probWeight (probeLeft μ u)) s=0 :=
    prod_eq_zero (mem_univ j) zero
  exact positive.ne' vanishes

/-- The two unnormalized masses survive with the original physical normalization. -/
theorem observable_row_raw_masses (μ : Z × V → ℝ) {e : ℝ} (ep : 0 < e) (_ecap : e ≤ 1)
    (np : ∀ i, 0 ≤ μ i) (cap : ∀ i, μ i ≤ 1) (total : (∑ i, μ i) ≤ Fintype.card Z)
    (visible : (e^2/32)*(Fintype.card Z:ℝ)^2 ≤ interaction (probeLeft μ (e/16))
      (fun i => (μ i)^2) (normalizedPairSums (Fintype.card Z:ℝ) μ)) :
    (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, probeLeft μ (e/16) i ∧
    (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, (μ i)^2 := by
  classical
  have pp : 0 < (Fintype.card Z:ℝ) := by exact_mod_cast Fintype.card_pos
  have dp : 0 < e^2/32 := by positivity
  have left (i : Z × V) : 0 ≤ probeLeft μ (e/16) i ∧ probeLeft μ (e/16) i ≤ μ i := by
    dsimp only [probeLeft]; split_ifs <;> simp [np]
  obtain ⟨range,_⟩ := pair_sums_probability_cap (Fintype.card Z:ℝ) pp μ np cap total
  have raw := normalize_original_neighborhood pp dp (probeLeft μ (e/16)) (fun i => (μ i)^2)
    (fun i x => normalizedPairSums (Fintype.card Z:ℝ) μ (i+x))
    (fun i => (left i).1) (fun i => sq_nonneg _) (fun i x => (range (i+x)).2)
    ((sum_le_sum (fun i _ => (left i).2)).trans total)
    ((sum_le_sum (fun i _ => by simpa only [pow_two,mul_one] using
      mul_le_mul_of_nonneg_left (cap i) (np i))).trans total) visible
  exact ⟨raw.1,raw.2.1⟩

end E138Regularity.PhysicalProbeSampling
