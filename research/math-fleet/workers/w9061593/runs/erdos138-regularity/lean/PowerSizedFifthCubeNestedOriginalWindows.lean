import PolynomialFifthCubeOriginalQuarticEndpoint
import TrilinearPacksOriginalFourthCubeConsequences

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- A single quartically twisted window has a full packed family of
original cubic windows, with power-sized physical lengths, and each of
those has genuine long quadratic correlations. -/
def OriginalFourthCubePowerConclusion {p : ℕ} [Fact p.Prime] (C E : ℕ) (β : ℝ)
    (g : ZMod p → ℝ) : Prop :=
  ∃ (L p' : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p),
    p<C*(L+2)^E ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
    ∃ pr : p'.Prime, 3*(2*L)<p' ∧ p'≤2*(3*(2*L)) ∧
      PackedOriginalQuadraticCorrelations p' L pr g b q β

/-- Every bounded real function with an ordinary U5 signal has genuine
packed quartic, cubic, and quadratic windows. The first two levels are
power-sized in their parent prime, while the last level carries the
explicit quadratic power bound in PackedOriginalQuadraticCorrelations. -/
theorem power_sized_fifth_cube_nested_original_windows (α : ℝ) (ap : 0<α) :
    ∃ β β' : ℝ, 0<β ∧ β≤1 ∧ 0<β' ∧ β'≤1 ∧
      ∃ C E C' E' p₀ : ℕ, 0<C ∧ 0<E ∧ 0<C' ∧ 0<E' ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L p' : ℕ) (b : Fin 3 → ZMod p) (q : ZMod p), p<C*(L+2)^E ∧ 0<L ∧ q≠0 ∧ 4*(2*L)≤p ∧
        ∃ pr : p'.Prime, 4*(2*L)<p' ∧ p'≤2*(4*(2*L)) ∧
        letI : Fact p'.Prime := ⟨pr⟩
        let K := 4*(2*L)
        ∃ (P : Finset (Option (Fin 3)) → (ZMod p)[X]) (v : Fin 4 → Bool) (a : ZMod p)
          (J : Finset (Fin (p/K))),
          (∀ U, (P U).natDegree≤4) ∧
          (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*(K:ℝ)*(J.card:ℝ) ∧
          Function.Injective (fun z : Fin (p/K) × Fin K => a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
          ∀ j ∈ J, ∃ π : ℂ → ℝ, (π=Complex.re ∨ π=Complex.im) ∧
            let t := a+q*((j.val*K:ℕ):ZMod p)
            let g : ZMod p' → ℝ := fun z => π (windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v) z)
            OriginalFourthCubePowerConclusion C' E' β' g := by
  classical
  obtain ⟨β,bp,bu,C,E,cp,ep,outer⟩ := polynomial_fifth_cube_original_quartic_endpoint α ap
  let μ := β^16/(2:ℝ)^640
  have mp : 0<μ := by dsimp only [μ]; positivity
  obtain ⟨β',b'p,b'u,_,C',E',t,cp',ep',inner⟩ := power_sized_fourth_cube_packed_original_windows μ mp
  refine ⟨β,β',bp,bu,b'p,b'u,C,E,C',E',C*(t+1)^E,cp,ep,cp',ep',?_⟩
  intro p inst host f hf high
  letI : Fact p.Prime := inst
  obtain ⟨B,bt,small,big⟩ := largest_polynomial_original_side C E p t cp ep host
  obtain ⟨L,b,q,c,wide,side,nz,oldFit,signal,_⟩ := outer B p small f hf high
  obtain ⟨p',pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*(2*L)) (by omega)
  letI : Fact p'.Prime := ⟨pr⟩
  have innerHost : t≤p' := by omega
  have span := big.trans_le (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show B+2≤L+2 by omega) E))
  refine ⟨L,p',b,q,span,side,nz,oldFit,pr,lo,hi,?_⟩
  exact trilinear_packs_original_fourth_cube_consequences (by omega) side oldFit lo.le (by omega)
    c f hf b q nz bp signal (OriginalFourthCubePowerConclusion C' E' β')
    (fun g bounded mass => inner p' innerHost g bounded mass)

end E138Regularity.Higher
