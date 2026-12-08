import PackedOriginalDisjointQuadraticCorrelations
import StraightenablePowerSizedFifthCubeWindows
import NestedOriginalWindowCorrelationMass

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

noncomputable def terminalCorrelationGain (β : ℝ) : ℝ :=
  let δ := β/(2:ℝ)^28
  (δ^8/2)*(δ/2)^10000/2

/-- Exact score of a disjoint terminal grid on the real or imaginary part of its
original, twice twisted, zero-extended signal. -/
noncomputable def actualTerminalGridScore {p : ℕ} (g : ZMod p → ℂ) (π : ℂ → ℝ)
    (N : ℕ) (a r : ZMod p) (θ φ : ZMod p → ℝ) : ℝ :=
  ∑ j : Fin (p/N), let s := a+r*((j.val*N:ℕ):ZMod p)
    ‖∑ i ∈ range N, (π (g (s+i • r)) : ℂ)*quadraticPhase (θ s) (φ s) i‖

structure OriginalTerminalGrid {p : ℕ} (g : ZMod p → ℂ) (β : ℝ) where
  component : ℂ → ℝ
  re_or_im : component=Complex.re ∨ component=Complex.im
  N : ℕ
  r : ZMod p
  a : ZMod p
  θ : ZMod p → ℝ
  φ : ZMod p → ℝ
  step_ne : r≠0
  length_lower : Real.exp (Real.log (p:ℝ)/((2:ℝ)^104*Real.log (3/(β/(2:ℝ)^28))^5))≤(N:ℝ)
  fit : N≤p
  disjoint : Function.Injective (fun u : Fin (p/N) × Fin N => a+r*((u.1.val*N+u.2.val:ℕ):ZMod p))
  retained : (p:ℝ)*terminalCorrelationGain β/2≤actualTerminalGridScore g component N a r θ φ

noncomputable def OriginalTerminalGrid.score {p : ℕ} {g : ZMod p → ℂ} {β : ℝ}
    (D : OriginalTerminalGrid g β) : ℝ := actualTerminalGridScore g D.component D.N D.a D.r D.θ D.φ

/-- A single cubic parent, including a concrete terminal grid for each of its
active blocks. The block signal is specified in the parent coordinates. -/
structure OriginalCubicGridFamily {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (C E : ℕ) (β : ℝ) where
  L : ℕ
  child : ℕ
  child_prime : child.Prime
  b : Fin 2 → ZMod p
  q : ZMod p
  power : p<C*(L+2)^E
  positive : 0<L
  step_ne : q≠0
  fit : 3*(2*L)≤p
  drift : 8*(3*(2*L))*q.val≤p
  child_lower : 2*(3*(2*L))<child
  child_upper : child≤4*(3*(2*L))
  P : Finset (Option (Fin 2)) → (ZMod p)[X]
  v : Fin 3 → Bool
  a : ZMod p
  J : Finset (Fin (p/(3*(2*L))))
  degree : ∀ U, (P U).natDegree≤3
  cover : (β/(4:ℝ)^2)*(p:ℝ)≤4*(2:ℝ)^3*((3*(2*L):ℕ):ℝ)*(J.card:ℝ)
  disjoint : Function.Injective (fun z : Fin (p/(3*(2*L))) × Fin (3*(2*L)) =>
    a+q*((z.1.val*(3*(2*L))+z.2.val:ℕ):ZMod p))
  leaf : (j : ↥J) → OriginalTerminalGrid (p:=child)
    (windowExtension (3*(2*L)) (originalWindowSignal P f ZMod.stdAddChar q
      (a+q*((j.val.val*(3*(2*L)):ℕ):ZMod p)) b v)) β

theorem realize_original_cubic_grid_family {p : ℕ} [Fact p.Prime] {C E : ℕ} {β : ℝ}
    (f : ZMod p → ℝ) (bp : 0<β) (incoming : WideOriginalFourthCubePowerConclusion C E β f) :
    Nonempty (OriginalCubicGridFamily f C E β) := by
  classical
  obtain ⟨L,p',b,q,lower,pos,nz,fit,drift,pr,lo,hi,old⟩ := incoming
  obtain ⟨P,v,a,J,degree,cover,inj,windows⟩ := disjointify_actual_terminal_windows pr f b q bp old
  let leaf (j : ↥J) : Nonempty (OriginalTerminalGrid (p:=p')
      (windowExtension (3*(2*L)) (originalWindowSignal P f ZMod.stdAddChar q
        (a+q*((j.val.val*(3*(2*L)):ℕ):ZMod p)) b v)) β) := by
    obtain ⟨π,comp,N,r,a',θ,φ,rn,len,nfit,sep,mass⟩ := windows j.val j.property
    exact ⟨⟨π,comp,N,r,a',θ,φ,rn,len,nfit,sep,mass⟩⟩
  exact ⟨⟨L,p',pr,b,q,lower,pos,nz,fit,drift,lo,hi,P,v,a,J,degree,cover,inj,
    fun j => Classical.choice (leaf j)⟩⟩

/-- Sum the actual quadratic correlations over every original cubic block.
No auxiliary weight or witness independent of the actual signal occurs. -/
theorem OriginalCubicGridFamily.total {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E : ℕ} {β : ℝ} (D : OriginalCubicGridFamily f C E β) (bp : 0<β) :
    (β*terminalCorrelationGain β/(2:ℝ)^10)*(p:ℝ)≤∑ j : ↥D.J, (D.leaf j).score ∧
      (∑ _j : ↥D.J, D.child)≤4*p := by
  classical
  let K := 3*(2*D.L)
  have ep : 0≤terminalCorrelationGain β := by unfold terminalCorrelationGain; positivity
  have realCover : (β/512)*(p:ℝ)≤(D.J.card:ℝ)*(K:ℝ) := by
    have h := D.cover
    change (β/(4:ℝ)^2)*(p:ℝ)≤4*(2:ℝ)^3*(K:ℝ)*(D.J.card:ℝ) at h
    nlinarith only [h]
  have leChild : K≤D.child := by have h := D.child_lower; dsimp only [K]; omega
  have hc : (β/512)*(p:ℝ)≤(D.J.card:ℝ)*(D.child:ℝ) :=
    realCover.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast leChild) (by positivity))
  have score : (∑ _j : ↥D.J, (D.child:ℝ)*terminalCorrelationGain β/2)≤∑ j : ↥D.J, (D.leaf j).score :=
    Finset.sum_le_sum (fun j _ => (D.leaf j).retained)
  have fit : K*D.J.card≤p := original_active_grid_volume D.J
  refine ⟨?_,?_⟩
  · calc
      _ = (terminalCorrelationGain β/2)*((β/512)*(p:ℝ)) := by ring
      _ ≤ (terminalCorrelationGain β/2)*((D.J.card:ℝ)*(D.child:ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (∑ _j : ↥D.J, (D.child:ℝ)*terminalCorrelationGain β/2) := by simp; ring
      _ ≤ _ := score
  · calc
      _ = D.J.card*D.child := by simp
      _ ≤ D.J.card*(4*K) := Nat.mul_le_mul_left _ D.child_upper
      _ = 4*(K*D.J.card) := by ring
      _ ≤ 4*p := Nat.mul_le_mul_left _ fit

end E138Regularity.Higher
