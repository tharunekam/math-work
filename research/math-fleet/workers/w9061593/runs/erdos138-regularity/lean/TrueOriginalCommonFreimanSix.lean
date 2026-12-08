import CommonObservedFreimanSixGraphs
import OriginalSharedPhysicalProbes
import ChooseOriginalScalarWindow

open scoped BigOperators
open Finset Classical
open E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- Starting from the actual separately Freiman original function, choose one
physical probe list, output form and intercept. On each retained direction a
genuine positive mass of the original all-corner output atoms agrees with a
Freiman-six map on the entire observed support. -/
theorem true_original_common_freiman_six {G Z I : Type*} {m p : ℕ}
    [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype Z] [AddCommGroup Z]
    [DecidableEq Z] [Fintype I] [Fact p.Prime] (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → (I → ZMod p))
    {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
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
    let L := p/(512*N^14)
    let κ := (L:ℝ)/p
    1024*N^14 ≤ p →
    ∃ (u : Fin 4096 → Z) (a : I → ZMod p) (b : ZMod p) (B : Finset (Fin m → G)),
      (1:ℝ)/(1024*(N^14:ℕ)) ≤ κ ∧
      (3*κ/8)*((δ^8192/4)*(μ₀/2)*Fintype.card (Fin m → G)) ≤ B.card ∧
      ∀ h ∈ B, ∃ (w : Fin 4096 → (I → ZMod p)) (S : Finset (Z × (I → ZMod p))),
        (∀ j, e/16 ≤ originalMarkWeight A F h (u j,w j)) ∧
        (1-8*ε)*((κ/4)*(τ*Fintype.card Z/2)) ≤ ∑ x ∈ S, originalMarkWeight A F h x ∧
        (let obs (x : Z × (I → ZMod p)) := observedOriginalWeight (originalMarkWeight A F h) (zipProbe u w) x *
          bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)
         (κ/4)*(τ*Fintype.card Z/2) ≤ ∑ x, obs x) ∧
        (let obs (x : Z × (I → ZMod p)) := observedOriginalWeight (originalMarkWeight A F h) (zipProbe u w) x *
          bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)
         (∑ x, if x ∈ S then 0 else obs x) ≤ 8*ε*(∑ x, obs x)) ∧
        (∀ x ∈ S, 0 < observedOriginalWeight (originalMarkWeight A F h) (zipProbe u w) x ∧
          0 < bandTriangle (scalarWindow p L) (markProbeEval a x.2-b)) ∧
        ∃ f : Z → (I → ZMod p), IsAddFreimanHom 6 (S.image Prod.fst : Set Z) Set.univ f ∧
          ∀ x ∈ S, f x.1=x.2 := by
  classical
  intro μ₀ α η e δ τ ε N L κ large
  have coeff := genuine_original_mark_energy_range hm hd (physical_domain_density_le_one A density)
  have ep : 0 < e := coeff.1
  have ecap : e ≤ 1 := coeff.2
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have tp : 0 < τ := mul_pos (pow_pos dp _) dp
  have np : 0 < N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos tp _))
  obtain ⟨lp,short,scale,mean⟩ := choose_original_scalar_window (pow_pos np 14) large
  obtain ⟨u,T,tSize,models⟩ := original_shared_physical_probes hm A F hd density horizontal vertical
  let w (h : T) := Classical.choose (models h.val h.property)
  have lifted (h : T) := Classical.choose_spec (models h.val h.property)
  let μ (h : T) := originalMarkWeight A F h.val
  let samples (h : T) := zipProbe u (w h)
  have caps (h : T) := original_weight_caps A F h.val
  obtain ⟨a,b,R,_,rSize,graphs⟩ := common_observed_freiman_six_graphs (univ : Finset T) μ samples ep ecap
    (fun h i => ((caps h).1 i).1) (fun h i => ((caps h).1 i).2) (fun h => (caps h).2)
    (fun h => original_weight_marginal_le_one A F h.val) (fun h => (lifted h).1)
    (fun h => (lifted h).2.2.1) (fun h => (lifted h).2.2.2) L lp short scale
  let B := R.image Subtype.val
  have card : B.card=R.card := card_image_of_injective _ Subtype.val_injective
  have reach : (3*κ/8)*(T.card:ℝ) ≤ R.card := by
    calc
      _ = 3*κ*(T.card:ℝ)/8 := by ring
      _ ≤ _ := by simpa only [card_univ,Fintype.card_coe] using rSize
  have kp : 0 ≤ κ := by dsimp only [κ]; positivity
  refine ⟨u,a,b,B,mean,?_,?_⟩
  · rw [card]
    exact (mul_le_mul_of_nonneg_left tSize (by positivity)).trans reach
  · intro h hh
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    obtain ⟨S,mass,raw,loss,marks,f,law,every⟩ := graphs i hi
    exact ⟨w i,S,(lifted i).2.1,mass,raw,loss,marks,f,law,every⟩

end E138Regularity.PhysicalProbeSampling
