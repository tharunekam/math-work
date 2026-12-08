import RegisterPositiveTruePlanarPackage
import SharpPhysicalTaylorSteps

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- A genuine original planar package produces a registered uniform chart
with polynomial logarithmic stride cost in the length of its full
frequency dictionary. Its marked density, list bound and chart width
refer to the very same physical set and stage. -/
theorem sharp_register_positive_true_planar_package {p l m H W B : ℕ} [Fact p.Prime] [Fact l.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (D : Finset ((Fin 1 → ZMod p) × ZMod p))
    (physical : ∀ x z, (x,z) ∈ D → (![x 0,z] : Fin 2 → ZMod p) ∈ A)
    (horizontal : ∀ y, IsAddFreimanHom 6 {x : ZMod p | (![x,y] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,y]))
    (axes : List (Equiv.Perm (Fin 1))) (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p Unit)
    (g : c.genuine D (fun x z _ => ξ ![x 0,z]) axes v r)
    (x₀ y₀ q : ZMod p) (qn : q≠0) (old : 96*(q.val*H)≤p)
    (S : Finset (Fin H × Fin W))
    (realSites : ∀ z ∈ S, (originalOneCoordinate (x₀+z.1.val • q),y₀+z.2.val • q) ∈ c.sites)
    (a b : Fin m → ZMod p)
    (dictionary : ∀ (t : Fin H) z, (originalOneCoordinate (x₀+t.val • q),z) ∈ c.sites →
      ∀ χ ∈ c.generators (originalOneCoordinate (x₀+t.val • q)-c.origin), ∃ i,
        AddChar.zmodAddEquiv.symm χ=a i+t.val • b i)
    (C U : Unit → ZMod p) (anchor : ∀ k : Fin W, y₀+k.val • q ∈ originalAnchorHeights D c.origin →
      (fun _ : Unit => ξ ![c.origin 0,y₀+k.val • q])=C+k.val • U)
    (Q T M J : ℕ) (qp : 0<Q) (up : 0<T) (jp : 2≤J) (hp : 0<H) (wp : 0<W)
    {δ : ℝ} (dp : 0<δ) (parentMass : δ*((H*W:ℕ):ℝ)≤S.card)
    (inner : Q^m*J≤M) (outer : originalTaylorHorizon m T*M≤H)
    (vertical : (Q^m*originalTaylorHorizon m T)*J≤W)
    (small : Q^m<p) (coarse : originalTaylorHorizon m T<p)
    (phase : ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1)
    (short : 2*J≤p) (lower : 12*J≤l) (upper : l≤24*J)
    (heightRoom : 16≤δ*(J:ℝ)) (areaRoom : 16≤δ*(J:ℝ)*J)
    (pairRoom : 8192≤δ^3*(J:ℝ)*J)
    (r₁ C₁ : ℕ) (rp : 1≤r₁) (spread : 24≤C₁) (cap : (4*C₁)^2≤l) (cost : 192≤δ*C₁) :
    let η := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let rank := uniformFreimanRank η r₁
    let R := max 1 ((N:ℝ)*(rank:ℝ))
    let ρ := min 1 (η/(8*max 1 (rank:ℝ)))
    1≤η*(4:ℝ)^r₁ →
    64*R*Real.log (64/ρ)≤Real.log (l:ℝ) →
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R)) →
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192),
      Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*δ^3≤8192 := by
  exact register_positive_true_planar_package_of_curvature A ξ D physical horizontal axes v r c g
    x₀ y₀ q qn old S realSites a b dictionary C U anchor Q T M J (originalTaylorHorizon m T) qp jp hp wp
    (sharp_physical_square_rank_step m b q T up) dp parentMass inner outer vertical small coarse phase
    short lower upper heightRoom areaRoom pairRoom r₁ C₁ rp spread cap cost

end E138Regularity.PhysicalProbeSampling
