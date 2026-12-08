import PositiveTrueOriginalParentData
import SharpRegisterPositiveTruePlanarPackage

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Every sufficiently dense original package gives a registered chart
directly from the global physical Freiman and anchor hypotheses. The
proof chooses its parent cells, marks, all scalar modes, and anchor
coefficients; these data are no longer external hypotheses. -/
theorem register_genuine_global_planar_packages {p l B : ℕ} [Fact p.Prime] [Fact l.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (D : Finset ((Fin 1 → ZMod p) × ZMod p))
    (physical : ∀ x z, (x,z) ∈ D → (![x 0,z] : Fin 2 → ZMod p) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,y]))
    (axes : List (Equiv.Perm (Fin 1))) (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes)
    (v u s : ℕ) (r η : ℝ) (ep : 0<η) (sp : 1≤s)
    (packages : List (TruePhysicalChartPackage 0 p Unit))
    (g : ∀ c ∈ packages, c.genuine D (fun x z _ => ξ ![x 0,z]) axes v r)
    (mass : ∀ c ∈ packages, u≤c.sites.card)
    (hfloor : η*(p:ℝ)≤v) (vfloor : η*(p:ℝ)*p≤u)
    (anchor : ∀ c ∈ packages, IsAddFreimanHom 6
      ((originalAnchorHeights D c.origin : Finset (ZMod p)) : Set (ZMod p))
      Set.univ (fun z (_ : Unit) => ξ ![c.origin 0,z]))
    (Q T M J : ℕ) (qp : 0<Q) (tp : 0<T) (jp : 2≤J) {δ : ℝ} (dp : 0<δ)
    (short : 2*J≤p) (lower : 12*J≤l) (upper : l≤24*J)
    (heightRoom : 16≤δ*(J:ℝ)) (areaRoom : 16≤δ*(J:ℝ)*J) (pairRoom : 8192≤δ^3*(J:ℝ)*J)
    (r₁ C₁ : ℕ) (rp : 1≤r₁) (spread : 24≤C₁) (cap : (4*C₁)^2≤l) (cost : 192≤δ*C₁) :
    let P := pooledPhysicalFrequencyModels packages
    let m := P.length
    let K₀ := originalTaylorHorizon m T
    let T₀ := uniformFreimanRank η s
    let R₀ := max 1 (((m+packages.length:ℕ):ℝ)*(T₀:ℝ))
    let ρ₀ := min 1 (η/(8*max 1 (T₀:ℝ)))
    let η₁ := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let T₁ := uniformFreimanRank η₁ r₁
    let R₁ := max 1 ((N:ℝ)*(T₁:ℝ))
    let ρ₁ := min 1 (η₁/(8*max 1 (T₁:ℝ)))
    1≤η*(4:ℝ)^s → (4*96)^2≤p → 64*R₀*Real.log (64/ρ₀)≤Real.log (p:ℝ) →
    2*((max (K₀*M) ((Q^m*K₀)*J):ℕ):ℝ)≤Real.exp (Real.log (p:ℝ)/(64*R₀)) →
    Q^m*J≤M → Q^m<p → K₀<p →
    ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1 →
    1≤η₁*(4:ℝ)^r₁ → 64*R₁*Real.log (64/ρ₁)≤Real.log (l:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R₁)) →
    ∀ j : Fin packages.length, δ*((p*p:ℕ):ℝ)≤(packages.get j).sites.card →
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192),
      Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*δ^3≤8192 := by
  classical
  intro P m K₀ T₀ R₀ ρ₀ η₁ N T₁ R₁ ρ₁ pow₀ initCap room₀ width₀ inner small coarse phase pow₁ room₁ width₁
  obtain ⟨q,K,qn,kp,wide,parents⟩ := positive_true_original_parent_data D (fun x z _ => ξ ![x 0,z])
    axes oriented v u s r η ep sp packages g mass hfloor vfloor anchor pow₀ 96 (by decide) initCap room₀
  have natural : max (K₀*M) ((Q^m*K₀)*J)≤K := by
    have bound := width₀.trans wide
    exact_mod_cast (by linarith only [bound] : ((max (K₀*M) ((Q^m*K₀)*J):ℕ):ℝ)≤K)
  intro j globalMass
  obtain ⟨H,W,x₀,y₀,S,hLarge,wLarge,drift,δS,sites,a,b,C,U,modes,vertical⟩ :=
    parents j δ globalMass
  apply sharp_register_positive_true_planar_package A ξ D physical horizontal axes v r
    (packages.get j) (g _ (List.get_mem packages j)) x₀ y₀ q qn drift S
    (fun z hz => (sites z).mp hz) a b modes C U vertical Q T M J qp tp jp
    (kp.trans_le hLarge) (kp.trans_le wLarge) dp δS inner
    (((le_max_left _ _).trans natural).trans hLarge)
    (((le_max_right _ _).trans natural).trans wLarge) small coarse phase short lower upper
    heightRoom areaRoom pairRoom r₁ C₁ rp spread cap cost pow₁ room₁ width₁

end E138Regularity.PhysicalProbeSampling
