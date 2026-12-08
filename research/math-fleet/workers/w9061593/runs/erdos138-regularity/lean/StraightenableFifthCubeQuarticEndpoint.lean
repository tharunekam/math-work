import PolynomialFifthCubeOriginalQuarticEndpoint
import SubdivideNonnegativeOriginalCube

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.PhysicalProbeSampling
open scoped BigOperators

/-- The genuine U5 endpoint can meet the stronger original drift
required for a wrap-controlled disjoint quartic window partition.
Shortening the box loses at most a factor of 343 in its amplitude. -/
theorem polynomial_fifth_cube_straightenable_quartic_endpoint (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L : ℕ) (b : Fin 3 → ZMod p) (q : ZMod p) (c : Finset (Fin 3) → ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 4*(2*L)≤p ∧ 8*(4*(2*L))*q.val≤p ∧
        (β≤𝔼 j : Fin 3 → Fin L,
          let h := fun i => b i+q*((j i).val:ZMod p)
          Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
        ∃ P : Finset (Option (Fin 3)) → (ZMod p)[X], (∀ U, (P U).natDegree≤4) ∧
          β≤(4:ℝ)^3*(𝔼 z : ZMod p, endpointBoxAverage
            (localizedTwist P f ZMod.stdAddChar q z b (fun j : Fin (2*L) => (j.val:ZMod p)))).re := by
  classical
  obtain ⟨β,bp,bu,C₀,E₀,_,_,all⟩ := polynomial_fifth_cube_original_quartic_endpoint_with_drift α ap
  let T (B : ℕ) := 4*(B+1)
  have stretch : HasNaturalPolynomialBound T := (natural_polynomial_bound_const 4).mul
    (natural_polynomial_bound_id.add (natural_polynomial_bound_const 1))
  have poly : HasNaturalPolynomialBound (fun B => C₀*(T B+1)^E₀) :=
    (natural_polynomial_bound_const C₀).mul ((stretch.add (natural_polynomial_bound_const 1)).pow E₀)
  obtain ⟨C,E,host⟩ := poly
  refine ⟨β/343,by positivity,by linarith only [bu],C+1,E+1,by omega,by omega,?_⟩
  intro B p hp room f bounded high
  letI : Fact p.Prime := hp
  have grow : C*(B+1)^E≤(C+1)*(B+1)^(E+1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega : 1≤B+1) (by omega))
  obtain ⟨M,base,q,c,maxSide,mp,nz,oldFit,drift,oldScore,_⟩ := all (T B) p
    (((host B).trans grow).trans room) f bounded high
  let L := M/4
  have min : 4*(B+1)≤M := maxSide
  have side : 0<L := by dsimp only [L]; omega
  have fits : L≤M := Nat.div_le_self _ _
  have cov : M≤7*L := by dsimp only [L]; omega
  let W (h : Fin 3 → ZMod p) := Complex.normSq (𝔼 x : ZMod p,
    frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)
  have score : β≤𝔼 j : Fin 3 → Fin M, W (fun i => base i+(j i).val • q) := by
    simpa only [W,nsmul_eq_mul,mul_comm] using oldScore
  obtain ⟨b,enough⟩ := subdivide_nonnegative_original_cube (N:=7) mp side (by decide) fits cov
    base q W (fun _ => Complex.normSq_nonneg _) bp.le score
  have newScore : β/343≤𝔼 j : Fin 3 → Fin L,
      let h := fun i => b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x) := by
    simpa only [W,nsmul_eq_mul,mul_comm,show (7:ℝ)^3=343 by norm_num] using enough
  have short : 8*(4*(2*L))≤24*M := by dsimp only [L]; omega
  have paid : 8*(4*(2*L))*q.val≤p := calc
    _ ≤ (24*M)*q.val := Nat.mul_le_mul_right _ short
    _ = 24*(q.val*M) := by ring
    _ ≤ _ := drift
  exact ⟨L,b,q,c,by dsimp only [L]; omega,side,nz,by omega,paid,newScore,
    signal_to_physical_box (by omega : 3+1<p) side c f ZMod.stdAddChar b q newScore⟩

end E138Regularity.Higher
