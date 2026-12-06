import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Representatives, boundaries and functoriality in the actual homology object
of a short complex of rational modules. -/

namespace W863ModuleClasses

open CategoryTheory

variable {S T : ShortComplex (ModuleCat.{0} ℚ)}

/-- The element in the categorical homology of a rational module complex represented by a cycle. -/
noncomputable def classOf (S : ShortComplex (ModuleCat.{0} ℚ)) (x : S.X₂) (hx : S.g x = 0) :
    S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv (⟨x, hx⟩ : LinearMap.ker S.g.hom))

theorem classOf_ι (S : ShortComplex (ModuleCat.{0} ℚ)) (x : S.X₂) (hx : S.g x = 0) :
    S.homologyι (classOf S x hx) = S.pOpcycles x := by
  let t : LinearMap.ker S.g.hom := ⟨x, hx⟩
  have hi : S.iCycles (S.moduleCatCyclesIso.inv t) = x :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles t
  exact (ConcreteCategory.congr_hom S.homology_π_ι (S.moduleCatCyclesIso.inv t)).trans
    (congrArg (fun a => S.pOpcycles a) hi)

theorem classOf_eq_iff (S : ShortComplex (ModuleCat.{0} ℚ)) (x y : S.X₂)
    (hx : S.g x = 0) (hy : S.g y = 0) :
    classOf S x hx = classOf S y hy ↔ x - y ∈ LinearMap.range S.f.hom := by
  rw [← S.moduleCat_pOpcycles_eq_iff, ← classOf_ι S x hx, ← classOf_ι S y hy]
  exact ⟨congrArg (fun a => S.homologyι a),
    fun h => (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance h⟩

theorem exists_representative (S : ShortComplex (ModuleCat.{0} ℚ)) (z : S.homology) :
    ∃ x : S.X₂, ∃ hx : S.g x = 0, classOf S x hx = z := by
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance z
  let t : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom v
  refine ⟨t.1, t.2, ?_⟩
  change S.homologyπ (S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom v)) = z
  simpa only [ModuleCat.inv_hom_apply] using hv

theorem classOf_map (φ : S ⟶ T) (x : S.X₂) (hx : S.g x = 0)
    (hy : T.g (φ.τ₂ x) = 0) :
    ShortComplex.homologyMap φ (classOf S x hx) = classOf T (φ.τ₂ x) hy := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  calc
    _ = ShortComplex.opcyclesMap φ (S.homologyι (classOf S x hx)) :=
      ConcreteCategory.congr_hom (ShortComplex.homologyι_naturality φ) _
    _ = ShortComplex.opcyclesMap φ (S.pOpcycles x) :=
      congrArg (fun a => ShortComplex.opcyclesMap φ a) (classOf_ι S x hx)
    _ = T.pOpcycles (φ.τ₂ x) := ConcreteCategory.congr_hom (ShortComplex.p_opcyclesMap φ) x
    _ = _ := (classOf_ι T _ hy).symm

end W863ModuleClasses
