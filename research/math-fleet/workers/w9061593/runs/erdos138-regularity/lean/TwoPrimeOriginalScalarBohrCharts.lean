import TrueOriginalCommonFreimanSix
import TrueBandDefectGrowthBudget
import FilteredObservedOriginalPointwise
import ObservableOriginalLocalFreimanExtension

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalFilteredPhysicalRowOver {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (s : Fin 4096 → ZMod p × (I → ZMod q))
    (a : I → ZMod q) (b : ZMod q) (L : ℕ) (z : ZMod p) : ℝ :=
  physicalMarkMarginal (fun x => observedOriginalWeight μ s x *
    bandTriangle (scalarWindow q L) (markProbeEval a x.2-b)) z

set_option maxHeartbeats 1600000 in
/-- The input prime sets the physical Fourier characters and the genuine
mass scale. The independent output prime sets the scalar projection
window and its separation threshold. This remains applicable after a
rebasing step that changes only the domain prime. -/
theorem two_prime_original_scalar_bohr_charts {G I : Type*} {m p q : ℕ}
    [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (hm : 0 < m) (A : Finset ((Fin m → G) × ZMod p))
    (F : (Fin m → G) → ZMod p → (I → ZMod q)) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : ZMod p, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^m)
    let α := μ₀/4
    let η := (α/(m:ℝ))^m
    let e := α^4*η^4
    let δ := e^2/32
    let τ := δ^4096*δ
    let ε := δ^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := q/(512*N^14)
    let κ := (L:ℝ)/q
    let r := (κ/4)*(τ/2)
    1024*N^14 ≤ q →
    ∃ (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (B : Finset (Fin m → G)),
      δ^463100 ≤ r ∧ (3*κ/8)*((δ^8192/4)*(μ₀/2)*Fintype.card (Fin m → G)) ≤ B.card ∧
      ∀ h ∈ B, ∃ (w : Fin 4096 → (I → ZMod q)) (S : Finset (ZMod p × (I → ZMod q)))
          (Λ : Finset (AddChar (ZMod p) ℂ)) (g : ZMod p → (I → ZMod q)),
        (∀ j, e/16 ≤ originalMarkWeight A F h (u j,w j)) ∧
        (1-8*ε)*r*p ≤ ∑ x ∈ S, originalMarkWeight A F h x ∧
        (Λ.card:ℝ)*r^2 ≤ 1024 ∧ g 0=0 ∧
        (∀ χ ∈ Λ, r^2/128 ≤ ‖fourierCoeff (fun z =>
          (originalFilteredPhysicalRowOver (originalMarkWeight A F h) (zipProbe u w) a b L z:ℂ)) χ‖) ∧
        (∀ x ∈ complexBohr Λ 1, ∀ y ∈ complexBohr Λ 1, x+y ∈ complexBohr Λ 1 →
          g (x+y)=g x+g y) ∧
        ∀ x ∈ S, ∀ y ∈ S, g (x.1-y.1)=x.2-y.2 := by
  classical
  intro μ₀ α η e δ τ ε N L κ r large
  obtain ⟨u,a,b,B,mean,dirs,rows⟩ := true_original_common_freiman_six hm A F hd density horizontal vertical large
  have coeff := genuine_original_mark_energy_range hm hd (physical_domain_density_le_one A density)
  have ep : 0 < e := coeff.1
  have e1 : e ≤ 1 := coeff.2
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have ds : δ ≤ 1/32 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using pow_le_pow_left₀ ep.le e1 2
  have tp : 0 < τ := mul_pos (pow_pos dp _) dp
  have npos : 0 < N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos tp _))
  obtain ⟨lp,short,_,_⟩ := choose_original_scalar_window (pow_pos npos 14) large
  have wn : (scalarWindow q L).Nonempty := card_pos.mp (by simpa only [scalar_window_size short] using lp)
  obtain ⟨_,rf,tiny⟩ := true_band_fourier_loss_budget dp ds mean
  have rp : 0 < r := (pow_pos dp 463100).trans_le rf
  refine ⟨u,a,b,B,rf,dirs,?_⟩
  intro h hh
  obtain ⟨w,S,probe,mass,raw,loss,_,f,law,agree⟩ := rows h hh
  let μ := originalMarkWeight A F h
  let obs (x : ZMod p × (I → ZMod q)) := observedOriginalWeight μ (zipProbe u w) x*
    bandTriangle (scalarWindow q L) (markProbeEval a x.2-b)
  have caps := original_weight_caps A F h
  have bound (x : ZMod p × (I → ZMod q)) : 0 ≤ obs x ∧ obs x ≤ μ x :=
    filtered_observed_original_pointwise μ (zipProbe u w) (markProbeEval a) b
      (scalarWindow q L) wn (fun j => (caps.1 j).1) (fun j => (caps.1 j).2) caps.2 x
  have marg (z : ZMod p) : physicalMarkMarginal obs z ≤ 1 :=
    (sum_le_sum (fun v _ => (bound (z,v)).2)).trans (original_weight_marginal_le_one A F h z)
  have size : (κ/4)*(τ*(Fintype.card (ZMod p):ℝ)/2)=r*(p:ℝ) := by
    rw [ZMod.card]
    dsimp only [r]
    ring
  have raw' : r*(p:ℝ) ≤ ∑ x, obs x := by rw [←size]; exact raw
  obtain ⟨Λ,g,n,g0,amp,add,marks⟩ := observable_original_local_freiman_extension S f law agree obs
    (fun x => (bound x).1) marg rp (pow_nonneg dp.le _) tiny raw' loss
  refine ⟨w,S,Λ,g,probe,?_,n,g0,amp,add,marks⟩
  calc
    _ = (1-8*ε)*((κ/4)*(τ*(Fintype.card (ZMod p):ℝ)/2)) := by rw [size]; ring
    _ ≤ _ := mass

end E138Regularity.PhysicalProbeSampling
