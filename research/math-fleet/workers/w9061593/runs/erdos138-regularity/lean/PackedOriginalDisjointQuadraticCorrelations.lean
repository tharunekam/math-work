import FourthCubePackedOriginalQuadraticWindows
import DisjointTerminalQuadraticWindows

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- Every terminal parent uses a fixed actual grid of disjoint quadratic
windows. A different terminal direction and phase pair may be selected
for each parent, just as in the genuine local cubic inverse theorem. -/
def PackedOriginalDisjointQuadraticCorrelations {p : ℕ} [Fact p.Prime] (p' L : ℕ) (pr : p'.Prime)
    (f : ZMod p → ℝ) (b : Fin 2 → ZMod p) (q : ZMod p) (β : ℝ) : Prop :=
    letI : Fact p'.Prime := ⟨pr⟩
    let K := 3*(2*L)
    let δ := β/(2:ℝ)^28
    let η := (δ^8/2)*(δ/2)^10000/2
    ∃ (P : Finset (Option (Fin 2)) → (ZMod p)[X]) (v : Fin 3 → Bool) (a : ZMod p)
      (J : Finset (Fin (p/K))),
      (∀ U, (P U).natDegree≤3) ∧
      (β/(4:ℝ)^2)*(p:ℝ)≤4*(2:ℝ)^3*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun z : Fin (p/K) × Fin K => a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j ∈ J, ∃ π : ℂ → ℝ, (π=Complex.re ∨ π=Complex.im) ∧
        let t := a+q*((j.val*K:ℕ):ZMod p)
        let g : ZMod p' → ℂ := windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v)
        ∃ (N : ℕ) (r a' : ZMod p') (θ φ : ZMod p' → ℝ), r≠0 ∧
          Real.exp (Real.log (p':ℝ)/((2:ℝ)^104*Real.log (3/δ)^5))≤(N:ℝ) ∧ N≤p' ∧
          Function.Injective (fun u : Fin (p'/N) × Fin N => a'+r*((u.1.val*N+u.2.val:ℕ):ZMod p')) ∧
          (p':ℝ)*η/2≤∑ j' : Fin (p'/N),
            let s := a'+r*((j'.val*N:ℕ):ZMod p')
            ‖∑ i ∈ range N, ((π (g (s+i • r))):ℂ)*quadraticPhase (θ s) (φ s) i‖

theorem disjointify_actual_terminal_windows {p p' L : ℕ} [Fact p.Prime] (pr : p'.Prime)
    (f : ZMod p → ℝ) (b : Fin 2 → ZMod p) (q : ZMod p) {β : ℝ} (bp : 0<β)
    (incoming : PackedOriginalQuadraticCorrelations p' L pr f b q β) :
    PackedOriginalDisjointQuadraticCorrelations p' L pr f b q β := by
  classical
  letI : Fact p'.Prime := ⟨pr⟩
  let δ := β/(2:ℝ)^28
  let η := (δ^8/2)*(δ/2)^10000/2
  let K := 3*(2*L)
  obtain ⟨P,v,a,J,degree,cover,inj,old⟩ := incoming
  refine ⟨P,v,a,J,degree,cover,inj,?_⟩
  intro j hj
  obtain ⟨π,component,N,r,θ,φ,rn,large,fit,corr⟩ := old j hj
  let t := a+q*((j.val*K:ℕ):ZMod p)
  let g : ZMod p' → ℂ := windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v)
  let score (s : ZMod p') := ‖∑ i ∈ range N, ((π (g (s+i • r))):ℂ)*quadraticPhase (θ s) (φ s) i‖
  have np : 0<N := by
    have positive : 0<(N:ℝ) := (Real.exp_pos _).trans_le large
    exact_mod_cast positive
  have ep : 0≤η := by dsimp only [η,δ]; positivity
  obtain ⟨a',strict,mass⟩ := original_weighted_grid np fit r rn score ep corr
  exact ⟨π,component,N,r,a',θ,φ,rn,large,fit,strict,mass⟩

end E138Regularity.Higher
