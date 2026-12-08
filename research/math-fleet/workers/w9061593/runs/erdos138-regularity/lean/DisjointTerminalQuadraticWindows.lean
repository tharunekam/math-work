import CyclicGridIndexLaw
import OrdinaryEnergyToTerminalCubic

namespace E138Regularity.Higher
open Finset Complex OMA.AP4Counting
open scoped BigOperators

/-- Averaging over translations of complete grids retains half the
ambient weighted correlation on a disjoint family of actual windows. -/
theorem original_weighted_grid {p N:ℕ} [Fact p.Prime] (side:0<N) (fit:N≤p)
    (q:ZMod p) (nonzero:q≠0) (score:ZMod p→ℝ) {η:ℝ} (pos:0≤η)
    (mass:(p:ℝ)*(N:ℝ)*η≤∑ z,score z) :
    ∃ a:ZMod p,
      Function.Injective (fun (z:Fin (p/N)×Fin N)=>a+q*((z.1.val*N+z.2.val:ℕ):ZMod p)) ∧
      (p:ℝ)*η/2≤∑ j:Fin (p/N),score (a+q*((j.val*N:ℕ):ZMod p)) := by
  let shift (j:Fin (p/N)):=Equiv.addRight (q*((j.val*N:ℕ):ZMod p))
  obtain ⟨a,grid⟩:=some_grid_retains_total_score (univ:Finset (Fin (p/N))) shift score
  refine ⟨a,original_grid_index_injective a q nonzero,?_⟩
  change ((univ:Finset (Fin (p/N))).card:ℝ)*(∑ z,score z) ≤
    (Fintype.card (ZMod p):ℝ)*(∑ j:Fin (p/N),score (a+q*((j.val*N:ℕ):ZMod p))) at grid
  simp only [card_univ,Fintype.card_fin,ZMod.card] at grid
  have lo:=mul_le_mul_of_nonneg_left mass (by positivity:(0:ℝ)≤((p/N:ℕ):ℝ))
  have half:(p:ℝ)≤2*((N:ℝ)*((p/N:ℕ):ℝ)):=by exact_mod_cast true_grid_half_cover side fit
  have factor:=mul_le_mul_of_nonneg_right half (by positivity:0≤(p:ℝ)*η)
  have hp:0<(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).pos
  by_contra! bad
  have strict:=mul_lt_mul_of_pos_left bad hp
  nlinarith only [strict,factor,lo,grid]

/-- The stock cubic inverse feeds an actual disjoint family with a
polynomial total of absolute quadratic correlations on its original
coordinates and a single shared nonzero cyclic step. -/
theorem disjoint_terminal_quadratic_windows {p:ℕ} [Fact p.Prime] (f:ZMod p→ℝ)
    (hf:∀ x,|f x|≤1) (δ:ℝ) (positive:0<δ) (unit:δ≤1)
    (size:(2:ℝ)^220*Real.log (3/δ)^12≤Real.log (p:ℝ))
    (energy:δ^8≤‖𝔼 x:ZMod p,𝔼 h:Fin 3→ZMod p,
      physicalCubeProduct (fun (_:Fin 3→Bool) z=>(f z:ℂ)) x h‖) :
    ∃ (N:ℕ) (q a:ZMod p) (θ φ:ZMod p→ℝ), q≠0 ∧
      Real.exp (Real.log (p:ℝ)/((2:ℝ)^104*Real.log (3/δ)^5))≤(N:ℝ) ∧ N≤p ∧
      Function.Injective (fun (z:Fin (p/N)×Fin N)=>a+q*((z.1.val*N+z.2.val:ℕ):ZMod p)) ∧
      (p:ℝ)*((δ^8/2)*(δ/2)^10000/2)/2≤
        ∑ j:Fin (p/N),let t:=a+q*((j.val*N:ℕ):ZMod p);
          ‖∑ i∈range N,(f (t+i•q):ℂ)*quadraticPhase (θ t) (φ t) i‖ := by
  obtain ⟨N,q,θ,φ,nz,len,fit,corr⟩:=quadratic_windows_of_ordinary_energy f hf δ positive unit size energy
  have side:0<N:=by
    have n:(0:ℝ)<N:=(Real.exp_pos _).trans_le len
    exact_mod_cast n
  let score:=fun t:ZMod p=>‖∑ i∈range N,(f (t+i•q):ℂ)*quadraticPhase (θ t) (φ t) i‖
  obtain ⟨a,inj,mass⟩:=original_weighted_grid side fit q nz score (by positivity) corr
  exact ⟨N,q,a,θ,φ,nz,len,fit,inj,mass⟩

end E138Regularity.Higher
