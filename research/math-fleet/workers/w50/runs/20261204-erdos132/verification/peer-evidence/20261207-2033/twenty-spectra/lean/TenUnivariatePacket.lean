import TenUnivariatePhysical

namespace Erdos132.TenUnivariate
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedPattern (assign colour)
open Erdos132.PlanarGram (Plane sqDist)

structure Packet where
  base : System
  reduced : System
  model : Model
  palette_pos : 0 < base.palette
  palette_le : base.palette ≤ 8
  generator_lt : model.generator < base.palette
  labels : model.lengths.length = base.palette
  gram : base.checkedAt 10=true
  reductions : reduced.checkedFrom 10 (base.equations.map (fun e=>e.target))=true
  no_minors : reduced.codes=[]
  no_factors : reduced.equations.all (fun e=>e.nonzeroFactors.isEmpty)=true
  identification : model.checked (reduced.equations.map (fun e=>e.target))=true

def Packet.baseHue (q : Packet) : Fin q.base.palette := ⟨0,q.palette_pos⟩
def Packet.generatorHue (q : Packet) : Fin q.base.palette := ⟨q.model.generator,q.generator_lt⟩
def Packet.measuredHue (q : Packet) (i : Fin q.model.lengths.length) : Fin q.base.palette :=
  ⟨i.val,by simpa only [← q.labels] using i.isLt⟩

/-- The observing site coordinates and all squared distances are real variables;
the polynomial parameter itself is their measured, scale-invariant distance ratio. -/
theorem Packet.physical (q : Packet) (p : Fin 10 → Plane) (x : Fin q.base.palette → ℝ)
    (inj : Function.Injective x) (nz : ∀ i, x i≠0)
    (edges : ∀ i j, i<j → sqDist (p i) (p j)=
      x (@colour 10 q.base.palette ⟨q.palette_pos.ne'⟩ q.base.word i j)) :
    horner (x q.generatorHue / x q.baseHue) q.model.root.coefficients=0 ∧
    ∀ i : Fin q.model.lengths.length,
      ((q.model.lengths[i.val]).denominator : ℝ) *
          (x (q.measuredHue i) / x q.baseHue) =
        horner (x q.generatorHue / x q.baseHue) (q.model.lengths[i.val]).coefficients := by
  letI : NeZero q.base.palette := ⟨q.palette_pos.ne'⟩
  have bank := physical_bank q.base q.reduced q.palette_le q.gram q.reductions
    q.no_minors q.no_factors p x inj nz edges
  have key (i : Fin q.base.palette) : Erdos132.ReflectedSparse.eval (assign x) (hue i.val)=x i :=
    Erdos132.ReflectedSpectrum.key_value q.palette_le x i
  have hu : Erdos132.ReflectedSparse.eval (assign x) (hue 0)≠0 :=
    (key q.baseHue).symm ▸ nz q.baseHue
  have hr := q.model.root_value q.identification bank hu
  rw [key q.generatorHue,key q.baseHue] at hr
  refine ⟨hr,?_⟩
  intro i
  have hl := q.model.length_value q.identification bank hu i
  rw [key (q.measuredHue i),key q.generatorHue,key q.baseHue] at hl
  exact hl

end Erdos132.TenUnivariate
#print axioms Erdos132.TenUnivariate.Packet.physical
