import VectorSingleOriginalPlanarPackage

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- A genuinely positive registered two-dimensional model follows
from a dense original sparse set and its two separate six-term Freiman
laws. All remaining assumptions are explicit scalar host inequalities.
There are no assumed boxes, models, actual frequency lists, rows,
anchors, or original marked subdomains. -/
theorem vector_chart_from_original_separate_freiman {I : Type} [Fintype I] {p out l B : ℕ}
    [Fact p.Prime] [Fact out.Prime] [Fact l.Prime] (compat : p≤out) (A : Finset (Fin 2 → ZMod p))
    (ξ : (Fin 2 → ZMod p) → I → ZMod out) {d η : ℝ} (dp : 0<d) (ep : 0<η)
    (dense : d*((p:ℝ)*p)≤A.card)
    (horizontal : ∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,z]))
    (vertical : ∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun z => ξ ![x,z])) :
    let μ := d^2
    let α := μ/4
    let e := α^4*α^4
    let β := e^2/32
    let τ := β^4096*β
    let ε := β^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := out/(512*N^14)
    let κ := (L:ℝ)/out
    let radius := (κ/4)*(τ/2)
    let b := (1-8*ε)*radius*p
    let a := (3*κ/8)*((β^8192/4)*(μ/2)*(p:ℝ))
    ∀ (T v u : ℕ), 1024*N^14≤out → 0<T → 0<v → 0<u →
      (v:ℝ)≤trueGeneratorMass ((e/16)^4096*(radius^2/128)^2) ((T:ℝ)/p) 1*p →
      0≤b → (u:ℝ)≤b*(a-T) → η*(p:ℝ)≤v → η*(p:ℝ)*p≤u →
      (∀ m : ℕ, (m:ℝ)*v*radius^2≤1024*(p:ℝ) → Nonempty (OriginalPlanarNumericBudget p l B m η η)) →
      ∃ Γ : OriginalChartCertificate p 2 B A ξ (η/192),
        Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*η^3≤8192 := by
  classical
  intro μ α e β τ ε N L κ radius b a T v u large tp vp up modelFloor bpos massFloor hz vz budgets
  let D := originalPlanarSites A
  let F := fun (x : Fin 1 → ZMod p) (z : ZMod p) => ξ ![x 0,z]
  let axes := [Equiv.swap (0 : Fin 1) 0]
  have oriented (i : Fin 1) : Equiv.swap 0 i ∈ axes := by
    rw [Subsingleton.elim i 0]
    exact List.mem_cons_self
  obtain ⟨cardD,hor,ver,_⟩ := vector_original_planar_site_laws A ξ horizontal vertical
  have input := original_dense_input_yields_true_package (n:=0) D F dp hor ver
  simp only [Nat.zero_add,pow_one,Nat.cast_one,div_one,Fintype.card_fun,Fintype.card_fin,ZMod.card] at input
  have actual : d*((p:ℝ)*p)≤D.card := by rw [cardD]; exact dense
  obtain ⟨c,genu,size,_⟩ := input axes T v u large tp vp up modelFloor actual bpos massFloor
  have spectral : (c.models.length:ℝ)*v*radius^2≤1024*(p:ℝ) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.zero_add,pow_one,ZMod.card] using genu.1
  obtain ⟨cfg⟩ := budgets c.models.length spectral
  exact vector_single_original_planar_package compat A ξ axes oriented horizontal vertical ep ep c genu size
    hz vz (by simpa only [Nat.cast_mul,mul_assoc] using vz) cfg

end E138Regularity.PhysicalProbeSampling
