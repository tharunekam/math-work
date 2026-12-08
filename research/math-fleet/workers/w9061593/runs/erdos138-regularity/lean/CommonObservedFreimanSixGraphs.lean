import ActualObservedVerticalDefects
import CommonOriginalFreimanSixBand
import RetainedOriginalBandMass

open scoped BigOperators Pointwise
open Finset Classical
open OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

/-- A common set of actual physical probes, with arbitrary direction-dependent
hidden output labels, yields one common scalar filter. Its surviving original
marks sit on a single Freiman-six graph in each retained direction. -/
theorem common_observed_freiman_six_graphs {H Z I : Type*} [Fintype Z] [AddCommGroup Z]
    [DecidableEq Z] [Fintype I] {p : ℕ} [Fact p.Prime] (D : Finset H)
    (μ : H → Z × (I → ZMod p) → ℝ) (s : H → Fin 4096 → Z × (I → ZMod p))
    {e : ℝ} (ep : 0 < e) (ecap : e ≤ 1)
    (np : ∀ h i, 0 ≤ μ h i) (cap : ∀ h i, μ h i ≤ 1)
    (total : ∀ h, (∑ i, μ h i) ≤ Fintype.card Z)
    (marg : ∀ h z, (∑ v, μ h (z,v)) ≤ 1)
    (good : ∀ h, goodRawProbe (μ h) e (s h))
    (left : ∀ h, (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, probeLeft (μ h) (e/16) i)
    (right : ∀ h, (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, (μ h i)^2)
    (L : ℕ) (lp : 0 < L) (short : L ≤ p) :
    let δ := e^2/32
    let τ := δ^4096*δ
    let ε := δ^4194304
    let N := ⌈16384/τ^8⌉₊
    let κ := (L:ℝ)/p
    4*N^14*(24*L+1) ≤ p →
    ∃ (a : I → ZMod p) (b : ZMod p) (B : Finset H), B ⊆ D ∧ 3*κ*(D.card:ℝ)/8 ≤ B.card ∧
      ∀ h ∈ B, ∃ S : Finset (Z × (I → ZMod p)),
        (1-8*ε)*((κ/4)*(τ*Fintype.card Z/2)) ≤ ∑ x ∈ S, μ h x ∧
        (let obs (x : Z × (I → ZMod p)) := observedOriginalWeight (μ h) (s h) x *
          bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)
         (κ/4)*(τ*Fintype.card Z/2) ≤ ∑ x, obs x) ∧
        (let obs (x : Z × (I → ZMod p)) := observedOriginalWeight (μ h) (s h) x *
          bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)
         (∑ x, if x ∈ S then 0 else obs x) ≤ 8*ε*(∑ x, obs x)) ∧
        (∀ x ∈ S, 0 < observedOriginalWeight (μ h) (s h) x ∧
          0 < bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)) ∧
        ∃ f : Z → (I → ZMod p), IsAddFreimanHom 6 (S.image Prod.fst : Set Z) Set.univ f ∧
          ∀ x ∈ S, f x.1=x.2 := by
  classical
  intro δ τ ε N κ scale
  let W := scalarWindow p L
  let Y (h : H) := observedOriginalWeight (μ h) (s h)
  let mass (h : H) := ∑ x, Y h x
  have dw : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have dc : δ ≤ 1/32 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using pow_le_pow_left₀ ep.le ecap 2
  have ew : 0 < ε := pow_pos dw _
  have tiny : 8*ε ≤ 1 := by
    have t := pow_le_pow_of_le_one dw.le (show δ ≤ 1 by linarith)
      (show (1:ℕ) ≤ 4194304 by decide)
    rw [pow_one] at t
    dsimp only [ε]
    linarith
  have k0 : 0 ≤ κ := by dsimp only [κ]; positivity
  have tw : 0 < τ := mul_pos (pow_pos dw _) dw
  have zw : 0 < (Fintype.card Z:ℝ) := by exact_mod_cast Fintype.card_pos
  have stats (h : H) := weighted_core_on_shared_probe (μ h) (s h) ep ecap (np h) (cap h)
    (total h) (good h) (left h) (right h)
  have floorMass (h : H) : τ*(Fintype.card Z:ℝ)/2 ≤ mass h := by
    have bound := (stats h).1
    change δ*(Fintype.card Z:ℝ)*δ^4096/2 ≤ mass h at bound
    dsimp only [τ]
    calc
      _ = δ*(Fintype.card Z:ℝ)*δ^4096/2 := by ring
      _ ≤ _ := bound
  have mp (h : H) : 0 < mass h := (div_pos (mul_pos tw zw) (by norm_num)).trans_le (floorMass h)
  have cores (h : H) := actual_observed_vertical_defects (μ h) (s h) ep ecap (np h) (cap h)
    (total h) (marg h) (good h) (left h) (right h)
  let C (h : H) := Classical.choose (cores h)
  have cs (h : H) := Classical.choose_spec (cores h)
  let prob (h : H) (x : Z × (I → ZMod p)) := Y h x/mass h
  have norm (h : H) := original_weighted_normalization (Y h) (fun _ => 1) (C h) (mp h) rfl
  have near (h : H) : (∑ x, if x ∈ C h then 0 else prob h x) ≤ ε := by
    have ident := (norm h).2.2
    simp only [mul_one] at ident
    rw [show (∑ x, if x ∈ C h then 0 else prob h x)=_ from ident]
    exact (div_le_iff₀ (mp h)).mpr (cs h).2.1
  obtain ⟨a,b,B,sub,size,selected⟩ := common_original_freiman_six_band D C prob short lp scale
    (fun h => (cs h).2.2.2.2.2) ew
    (fun h _ x => div_nonneg ((stats h).2.1 x).1 (mp h).le)
    (fun h _ => (norm h).1) (fun h _ => near h)
  have wne : W.Nonempty := card_pos.mp (by simpa only [W,scalar_window_size short] using lp)
  refine ⟨a,b,B,sub,size,?_⟩
  intro h hh
  let k (x : Z × (I → ZMod p)) := bandTriangle W (markProbeEval a x.2-b)
  let S := (C h).filter (fun x => 0 < k x)
  obtain ⟨hi,lo,graph⟩ := selected h hh
  have n := original_weighted_normalization (Y h) k (C h) (mp h) rfl
  change κ/4 ≤ ∑ x, (Y h x/mass h)*k x at hi
  change (∑ x, (if x ∈ C h then 0 else Y h x/mass h)*k x) ≤
    8*ε*(∑ x, (Y h x/mass h)*k x) at lo
  rw [n.2.1] at hi
  rw [n.2.2,n.2.1] at lo
  have massCut : κ/4*(τ*Fintype.card Z/2) ≤ ∑ x, Y h x*k x :=
    (mul_le_mul_of_nonneg_left (floorMass h) (by positivity)).trans ((le_div_iff₀ (mp h)).mp hi)
  have bad : (∑ x, (if x ∈ C h then 0 else Y h x)*k x) ≤ 8*ε*(∑ x, Y h x*k x) := by
    rw [←mul_div_assoc] at lo
    exact (div_le_div_iff_of_pos_right (mp h)).mp lo
  refine ⟨S,positive_original_freiman_graph_mass (Y h) (μ h) k (C h) tiny
    (fun x => ((stats h).2.1 x).1) (fun x => ((stats h).2.1 x).2)
    (fun x => band_triangle_range W wne _) massCut bad,massCut,?_,?_,graph⟩
  · exact (actual_band_outside_support (Y h) k (C h) (fun x => (band_triangle_range W wne _).1)).le.trans bad
  · intro x hx
    obtain ⟨inC,hit⟩ := mem_filter.mp hx
    exact ⟨(cs h).1 x inC,hit⟩

end E138Regularity.PhysicalProbeSampling
