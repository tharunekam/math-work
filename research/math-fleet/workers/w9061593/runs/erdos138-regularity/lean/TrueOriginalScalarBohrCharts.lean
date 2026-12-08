import TwoPrimeOriginalScalarBohrCharts

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

noncomputable def originalFilteredPhysicalRow {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type*} [Fintype I]
    (μ : ZMod p × (I → ZMod q) → ℝ) (s : Fin 4096 → ZMod p × (I → ZMod q))
    (a : I → ZMod q) (b : ZMod q) (L : ℕ) (z : ZMod p) : ℝ :=
  originalFilteredPhysicalRowOver μ s a b L z

set_option maxHeartbeats 1600000 in
/-- The input prime sets the physical Fourier characters and the genuine
mass scale. The independent output prime sets the scalar projection
window and its separation threshold. This remains applicable after a
rebasing step that changes only the domain prime. -/
theorem true_original_scalar_bohr_charts {G I : Type*} {m p q : ℕ}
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
          (originalFilteredPhysicalRow (originalMarkWeight A F h) (zipProbe u w) a b L z:ℂ)) χ‖) ∧
        (∀ x ∈ complexBohr Λ 1, ∀ y ∈ complexBohr Λ 1, x+y ∈ complexBohr Λ 1 →
          g (x+y)=g x+g y) ∧
        ∀ x ∈ S, ∀ y ∈ S, g (x.1-y.1)=x.2-y.2 := by
  exact two_prime_original_scalar_bohr_charts hm A F hd density horizontal vertical

end E138Regularity.PhysicalProbeSampling
