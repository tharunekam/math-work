import OriginalPlanarSiteLaws

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- Numerical parameters and host inequalities for one genuine planar
dictionary; none of the fields encodes a chart, a frequency or a
model on the input. -/
structure OriginalPlanarNumericBudget (p l B m : ℕ) (δ η : ℝ) where
  s : ℕ
  Q : ℕ
  T : ℕ
  M : ℕ
  J : ℕ
  r : ℕ
  C : ℕ
  valid :
    let K := originalTaylorHorizon m T
    let U₀ := uniformFreimanRank η s
    let R₀ := max 1 (((m+1:ℕ):ℝ)*(U₀:ℝ))
    let ρ₀ := min 1 (η/(8*max 1 (U₀:ℝ)))
    let η₁ := δ^3/196608
    let N := ⌈8192/δ^3⌉₊
    let U₁ := uniformFreimanRank η₁ r
    let R₁ := max 1 ((N:ℝ)*(U₁:ℝ))
    let ρ₁ := min 1 (η₁/(8*max 1 (U₁:ℝ)))
    1≤s ∧ 0<Q ∧ 0<T ∧ 2≤J ∧ 2*J≤p ∧ 12*J≤l ∧ l≤24*J ∧
    16≤δ*(J:ℝ) ∧ 16≤δ*(J:ℝ)*J ∧ 8192≤δ^3*(J:ℝ)*J ∧
    1≤r ∧ 24≤C ∧ (4*C)^2≤l ∧ 192≤δ*C ∧
    1≤η*(4:ℝ)^s ∧ (4*96)^2≤p ∧ 64*R₀*Real.log (64/ρ₀)≤Real.log (p:ℝ) ∧
    2*((max (K*M) ((Q^m*K)*J):ℕ):ℝ)≤Real.exp (Real.log (p:ℝ)/(64*R₀)) ∧
    Q^m*J≤M ∧ Q^m<p ∧ K<p ∧
    ((2*J:ℕ):ℝ)*(2*Real.pi*(Q:ℝ)⁻¹)+
      (((2*M:ℕ):ℝ)*((2*J:ℕ):ℝ))*((Q:ℝ)^m*(2*Real.pi*(T:ℝ)⁻¹))≤1 ∧
    1≤η₁*(4:ℝ)^r ∧ 64*R₁*Real.log (64/ρ₁)≤Real.log (l:ℝ) ∧
    2*(B:ℝ)≤Real.exp (Real.log (l:ℝ)/(64*R₁))

/-- A single genuinely arising planar package is sufficient for the
registered parent chart. The exact list length is its original model
count, including multiplicities. -/
theorem register_single_original_planar_package {p l B v u : ℕ}
    [Fact p.Prime] [Fact l.Prime] (A : Finset (Fin 2 → ZMod p))
    (ξ : (Fin 2 → ZMod p) → ZMod p) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes)
    (horizontal : ∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,z]))
    (vertical : ∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun z => ξ ![x,z])) {δ η radius : ℝ} (dp : 0<δ) (ep : 0<η)
    (c : TruePhysicalChartPackage 0 p Unit)
    (g : c.genuine (originalPlanarSites A) (fun x z _ => ξ ![x 0,z]) axes v radius)
    (mass : u≤c.sites.card) (hfloor : η*(p:ℝ)≤v) (vfloor : η*(p:ℝ)*p≤u)
    (dfloor : δ*((p*p:ℕ):ℝ)≤u) (cfg : OriginalPlanarNumericBudget p l B c.models.length δ η) :
    ∃ Γ : OriginalChartCertificate p 2 B A ξ (δ/192),
      Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*δ^3≤8192 := by
  classical
  let pack := [c]
  let P := pooledPhysicalFrequencyModels pack
  have m : P.length=c.models.length := by simp [P,pack,pooledPhysicalFrequencyModels]
  have count : pack.length=1 := rfl
  obtain ⟨_,_,_,anchors⟩ := original_planar_site_laws A ξ horizontal vertical
  obtain ⟨sp,qp,tp,jp,short,lower,upper,heightRoom,areaRoom,pairRoom,rp,spread,cap,cost,
    power,initialCap,space,width,inner,small,coarse,phase,pow₁,space₁,width₁⟩ := cfg.valid
  have models (c' : TruePhysicalChartPackage 0 p Unit) (hc : c' ∈ pack) :
      c'.genuine (originalPlanarSites A) (fun x z _ => ξ ![x 0,z]) axes v radius := by
    have eq : c'=c := List.mem_singleton.mp hc
    simpa only [eq] using g
  have sizes (c' : TruePhysicalChartPackage 0 p Unit) (hc : c' ∈ pack) : u≤c'.sites.card := by
    have eq : c'=c := List.mem_singleton.mp hc
    simpa only [eq] using mass
  have result := register_genuine_global_planar_packages (l:=l) (B:=B) A ξ (originalPlanarSites A)
    (fun x z hz => (original_planar_sites_exact A x z).mp hz) horizontal axes oriented
    v u cfg.s radius η ep sp pack models sizes hfloor vfloor (fun c' _ => anchors c'.origin)
    cfg.Q cfg.T cfg.M cfg.J qp tp jp dp short lower upper heightRoom areaRoom pairRoom
    cfg.r cfg.C rp spread cap cost
  have lens : (pooledPhysicalFrequencyModels pack).length=c.models.length := m
  simp only [lens,count] at result
  exact result power initialCap space width inner small coarse phase pow₁ space₁ width₁ ⟨0,by decide⟩
    (dfloor.trans (by exact_mod_cast mass))

end E138Regularity.PhysicalProbeSampling
