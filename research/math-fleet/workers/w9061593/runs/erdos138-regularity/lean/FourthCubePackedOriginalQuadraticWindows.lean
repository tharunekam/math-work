import PolynomialFourthCubeOriginalEndpoint
import BiaffinePackedTerminalInverse
import Mathlib.NumberTheory.Bertrand

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- Disjoint outer windows, on every one of which a genuine real component
of the original cubically twisted signal has polynomial-mass quadratic
correlations on long, nonzero-stride progressions of the common new prime. -/
def PackedOriginalQuadraticCorrelations {p : ℕ} [Fact p.Prime] (p' L : ℕ) (pr : p'.Prime)
    (f : ZMod p → ℝ) (b : Fin 2 → ZMod p) (q : ZMod p) (β : ℝ) : Prop :=
    letI : Fact p'.Prime := ⟨pr⟩
    let K:=3*(2*L);
    let δ:=β/(2:ℝ)^28;
    ∃ (P:Finset (Option (Fin 2))→(ZMod p)[X]) (v:Fin 3→Bool) (a:ZMod p)
      (J:Finset (Fin (p/K))),
      (∀ U,(P U).natDegree≤3) ∧
      (β/(4:ℝ)^2)*(p:ℝ)≤4*(2:ℝ)^3*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun (z:Fin (p/K)×Fin K)=>a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j∈J,∃ π:ℂ→ℝ,(π=Complex.re ∨ π=Complex.im) ∧
        let t:=a+q*((j.val*K:ℕ):ZMod p);
        let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v);
        ∃ (N:ℕ) (r:ZMod p') (θ φ:ZMod p'→ℝ),r≠0 ∧
          Real.exp (Real.log (p':ℝ)/((2:ℝ)^104*Real.log (3/δ)^5))≤(N:ℝ) ∧ N≤p' ∧
          (p':ℝ)*(N:ℝ)*((δ^8/2)*(δ/2)^10000/2)≤
            ∑ z:ZMod p',‖∑ i∈range N,((π (g (z+i•r))):ℂ)*quadraticPhase (θ z) (φ z) i‖

/-- The ordinary fourth-cube mass itself suffices for a positive packed
family of terminal quadratic windows. The new prime is selected after the
original physical box, with change of scale at most a factor of two. -/
theorem quantitative_fourth_cube_packed_rebased_windows (α : ℝ) (ap : 0<α) (a : ℕ) (a₁ : 1≤a) (a₂ : a≤2) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ (α≤1 → (α/2)^938402940405061582≤β) ∧ ∃ C E B₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(max B B₀+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        ∃ pr : p'.Prime, a*(3*(2*L))<p' ∧ p'≤2*(a*(3*(2*L))) ∧
          PackedOriginalQuadraticCorrelations p' L pr f b q β := by
  classical
  obtain ⟨γ,gp,gain,C,E,cp,ep,all⟩ := quantitative_polynomial_fourth_cube_original_endpoint α ap
  let β := min 1 γ
  have bp : 0<β := lt_min zero_lt_one gp
  have bu : β≤1 := min_le_left _ _
  let S : ℝ := (2:ℝ)^220*Real.log (3/(β/(2:ℝ)^28))^12
  let B₀ := ⌈Real.exp S⌉₊
  have floor (au : α≤1) : (α/2)^938402940405061582≤β :=
    le_min (pow_le_one₀ (by positivity) (by linarith only [au] : α/2≤1)) (gain au)
  refine ⟨β,bp,bu,floor,C,E,B₀,cp,ep,?_⟩
  intro B p inst room f hf mass
  letI : Fact p.Prime := inst
  obtain ⟨L,b,q,c,wide,side,qn,oldFit,drift,signal,_⟩ := all (max B B₀) p room f hf mass
  obtain ⟨p',pr,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (a*(3*(2*L))) (Nat.mul_ne_zero (by omega) (by omega))
  letI : Fact p'.Prime := ⟨pr⟩
  have minHost : 3*(2*L)≤a*(3*(2*L)) := by simpa only [one_mul] using Nat.mul_le_mul_right (3*(2*L)) a₁
  have maxHost : a*(3*(2*L))≤2*(3*(2*L)) := Nat.mul_le_mul_right _ a₂
  have near : B₀≤p' := by
    have small : B₀≤L := (le_max_right _ _).trans wide
    omega
  have expRoom : Real.exp S≤(p':ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast near)
  have logRoom : S≤Real.log (p':ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos S) expRoom
  refine ⟨L,p',b,q,(le_max_left _ _).trans wide,side,qn,oldFit,drift,pr,lower,upper,?_⟩
  exact biaffine_packed_terminal_inverse (by omega) side oldFit (minHost.trans lower.le) (by omega)
    c f hf ZMod.stdAddChar b q qn bp bu logRoom ((min_le_right 1 γ).trans signal)

theorem quantitative_fourth_cube_packed_original_windows (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ (α≤1 → (α/2)^938402940405061582≤β) ∧ ∃ C E B₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(max B B₀+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        ∃ pr : p'.Prime, 3*(2*L)<p' ∧ p'≤2*(3*(2*L)) ∧
          PackedOriginalQuadraticCorrelations p' L pr f b q β := by
  simpa only [one_mul] using quantitative_fourth_cube_packed_rebased_windows α ap 1 le_rfl (by decide)

/-- Positive-density packed terminal statement without recording the explicit input power. -/
theorem fourth_cube_packed_original_quadratic_windows (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ ∃ C E B₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(max B B₀+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        ∃ pr : p'.Prime, 3*(2*L)<p' ∧ p'≤2*(3*(2*L)) ∧
          PackedOriginalQuadraticCorrelations p' L pr f b q β := by
  obtain ⟨β,bp,bu,_,rest⟩ := quantitative_fourth_cube_packed_original_windows α ap
  exact ⟨β,bp,bu,rest⟩

end E138Regularity.Higher
