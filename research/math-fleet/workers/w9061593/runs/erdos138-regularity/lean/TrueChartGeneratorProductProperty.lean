import TrueOriginalHereditaryGeneratorGraph

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

set_option maxHeartbeats 2200000 in
/-- Every row dictionary and local Freiman extension arises from the same
original separate-law dataset. Every finite list of generator selectors,
at arbitrary transverse contexts, obeys the stated hereditary product
inequality on every weighted restriction. -/
theorem common_true_charts_with_hereditary_generators {G I : Type*} {m p q : ℕ}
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
    ∃ (B : Finset (Fin m → G)) (Λ : (Fin m → G) → Finset (AddChar (ZMod p) ℂ)),
      δ^463100 ≤ r ∧ (3*κ/8)*((δ^8192/4)*(μ₀/2)*Fintype.card (Fin m → G)) ≤ B.card ∧
      (∀ h ∈ B, ∃ (S : Finset (ZMod p × (I → ZMod q))) (g : ZMod p → (I → ZMod q)),
        (1-8*ε)*r*p ≤ ∑ x ∈ S, originalMarkWeight A F h x ∧ ((Λ h).card:ℝ)*r^2 ≤ 1024 ∧ g 0=0 ∧
        (∀ x ∈ complexBohr (Λ h) 1, ∀ y ∈ complexBohr (Λ h) 1, x+y ∈ complexBohr (Λ h) 1 →
          g (x+y)=g x+g y) ∧ ∀ x ∈ S, ∀ y ∈ S, g (x.1-y.1)=x.2-y.2) ∧
      ∀ (n : ℕ) (base : Fin n → Fin m → G) (axis : Fin n → Fin m)
        (ξ : Fin n → G → AddChar (ZMod p) ℂ) (θ : G → ℝ), (∀ x, 0 ≤ θ x) →
        (∀ x, θ x ≠ 0 → ∀ j, ξ j x ∈ Λ (Function.update (base j) (axis j) x)) →
        (((e/16)^4096*(r^2/128)^2)^n*(𝔼 x : G, θ x))^4 ≤
          𝔼 v : G, 𝔼 x : G, 𝔼 y : G, if ∀ j, ξ j (x+v)-ξ j x=ξ j (y+v)-ξ j y
            then θ x*θ (x+v)*θ y*θ (y+v) else 0 := by
  classical
  intro μ₀ α η e δ τ ε N L κ r large
  obtain ⟨u,a,b,B,rf,dirs,data⟩ := true_original_scalar_bohr_charts hm A F hd density horizontal vertical large
  have original (h : B) := data h.val h.property
  choose w S Λ g facts using original
  let dict (h : Fin m → G) := if mem : h ∈ B then Λ ⟨h,mem⟩ else ∅
  have same (h : B) : dict h.val=Λ h := by simp [dict,h.property]
  have coeff := genuine_original_mark_energy_range hm hd (physical_domain_density_le_one A density)
  have ep : 0 < e := coeff.1
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have tp : 0 < τ := mul_pos (pow_pos dp _) dp
  have np : 0 < N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos tp _))
  obtain ⟨lp,short,_,_⟩ := choose_original_scalar_window (pow_pos np 14) large
  have hit : (scalarWindow q L).Nonempty := card_pos.mp (by simpa only [scalar_window_size short] using lp)
  refine ⟨B,dict,rf,dirs,?_,?_⟩
  · intro h hh
    let j : B := ⟨h,hh⟩
    obtain ⟨_,mass,rank,zero,_,add,all⟩ := facts j
    rw [show dict h=Λ j from same j]
    exact ⟨S j,g j,mass,rank,zero,add,all⟩
  · intro n base axis ξ θ θp selectors
    have visible (x : G) (hx : θ x ≠ 0) (j : Fin n) :
        let μ := originalMarkWeight A F (Function.update (base j) (axis j) x)
        ∃ v : Fin 4096 → (I → ZMod q), (∀ k, e/16 ≤ μ (u k,v k)) ∧
          r^2/128 ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u v) a b L z:ℂ)) (ξ j x)‖ := by
      let h := Function.update (base j) (axis j) x
      have selected : ξ j x ∈ dict h := selectors x hx j
      have mem : h ∈ B := by
        by_contra miss
        simp [dict,miss] at selected
      let i : B := ⟨h,mem⟩
      have originalMem : ξ j x ∈ Λ i := (same i) ▸ selected
      obtain ⟨probes,_,_,_,spectral,_,_⟩ := facts i
      exact ⟨w i,probes,spectral _ originalMem⟩
    simpa only [Fintype.card_fin] using true_original_hereditary_generator_graph A F base axis u a b L hit
      ξ θ θp (div_nonneg ep.le (by norm_num)) (div_nonneg (sq_nonneg r) (by norm_num)) visible

end E138Regularity.PhysicalProbeSampling
