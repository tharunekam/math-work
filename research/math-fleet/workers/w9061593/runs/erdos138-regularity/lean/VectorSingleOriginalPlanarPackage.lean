import VectorGenuineGlobalPlanarPackages
import VectorOriginalPlanarSiteLaws
import OriginalPlanarNumericBudget

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- A single genuinely arising planar package is sufficient for the
registered parent chart. The exact list length is its original model
count, including multiplicities. -/
theorem vector_single_original_planar_package {I : Type} {p out l B v u : ℕ}
    [Fact p.Prime] [Fact out.Prime] [Fact l.Prime] (compat : p≤out) (A : Finset (Fin 2 → ZMod p))
    (ξ : (Fin 2 → ZMod p) → I → ZMod out) (axes : List (Equiv.Perm (Fin 1)))
    (oriented : ∀ i : Fin 1, Equiv.swap 0 i ∈ axes)
    (horizontal : ∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun x => ξ ![x,z]))
    (vertical : ∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
      Set.univ (fun z => ξ ![x,z])) {δ η radius : ℝ} (dp : 0<δ) (ep : 0<η)
    (c : TruePhysicalChartPackage 0 p I out)
    (g : c.genuine (originalPlanarSites A) (fun x z => ξ ![x 0,z]) axes v radius)
    (mass : u≤c.sites.card) (hfloor : η*(p:ℝ)≤v) (vfloor : η*(p:ℝ)*p≤u)
    (dfloor : δ*((p*p:ℕ):ℝ)≤u) (cfg : OriginalPlanarNumericBudget p l B c.models.length δ η) :
    ∃ Γ : OriginalVectorPlanarChart p out B A ξ (δ/48), (Γ.J:ℝ)*δ^3≤8192 := by
  classical
  let pack := [c]
  let P := pooledPhysicalFrequencyModels pack
  have m : P.length=c.models.length := by simp [P,pack,pooledPhysicalFrequencyModels]
  have count : pack.length=1 := rfl
  obtain ⟨_,_,_,anchors⟩ := vector_original_planar_site_laws A ξ horizontal vertical
  obtain ⟨sp,qp,tp,jp,short,lower,upper,heightRoom,areaRoom,pairRoom,rp,spread,cap,cost,
    power,initialCap,space,width,inner,small,coarse,phase,pow₁,space₁,width₁⟩ := cfg.valid
  have models (c' : TruePhysicalChartPackage 0 p I out) (hc : c' ∈ pack) :
      c'.genuine (originalPlanarSites A) (fun x z => ξ ![x 0,z]) axes v radius := by
    have eq : c'=c := List.mem_singleton.mp hc
    simpa only [eq] using g
  have sizes (c' : TruePhysicalChartPackage 0 p I out) (hc : c' ∈ pack) : u≤c'.sites.card := by
    have eq : c'=c := List.mem_singleton.mp hc
    simpa only [eq] using mass
  have result := vector_genuine_global_planar_packages (l:=l) (B:=B) A ξ (originalPlanarSites A)
    (fun x z hz => (original_planar_sites_exact A x z).mp hz) horizontal axes oriented
    v u cfg.s radius η ep sp pack models sizes hfloor vfloor (fun c' _ => anchors c'.origin)
    cfg.Q cfg.T cfg.M cfg.J qp tp jp dp (short.trans compat) lower upper heightRoom areaRoom pairRoom
    cfg.r cfg.C rp spread cap cost
  have lens : (pooledPhysicalFrequencyModels pack).length=c.models.length := m
  simp only [lens,count] at result
  exact result power initialCap space width inner small coarse phase pow₁ space₁ width₁ ⟨0,by decide⟩
    (dfloor.trans (by exact_mod_cast mass))

end E138Regularity.PhysicalProbeSampling
