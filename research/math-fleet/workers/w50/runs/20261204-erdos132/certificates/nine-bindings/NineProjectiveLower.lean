import IntegralWordChart
import IntegralLowerAlignment
import IntegralUnrestrictedGeometry

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum scale value distance pin)
open Erdos132.IntegralProjection (Model)
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.IntegralAnchorGeometry (point metric)

theorem rescale_parameters {k : Nat} [NeZero k] (m : Model) (D : Int) (prior newer : Datum)
    (axes : Pins) (check : aligned m.D D prior newer axes=true)
    (size : k=prior.lengths.length) (x : Fin k → ℝ) (β : ℝ)
    (normalized : ∀ i : Fin k,(m.D:ℝ)*x i=x 0*value β (prior.lengths.getD i.val default)) :
    ∀ i : Fin k,(D:ℝ)*x i=x 0*value β (newer.lengths.getD i.val default) := by
  have data : (0<m.D ∧ 0<D) ∧ axes.correct newer=true ∧ prior.trace=newer.trace ∧
      prior.constant=newer.constant ∧ prior.word=newer.word ∧
      prior.lengths.length=newer.lengths.length ∧
      ((List.range newer.lengths.length).all fun i =>
        scale (m.D:Int) (newer.lengths.getD i default)==scale (D:Int) (prior.lengths.getD i default))=true := by
    simpa [aligned,and_assoc] using check
  obtain ⟨⟨positive,_⟩,_,_,_,_,len,rows⟩ := data
  have nz : (m.D:ℝ)≠0 := by exact_mod_cast positive.ne'
  intro i
  have hi : i.val<newer.lengths.length := by rw [←len,←size]; exact i.isLt
  have source := eq_of_beq (List.all_eq_true.mp rows i.val (List.mem_range.mpr hi))
  have proportional := congrArg (value β) source
  simp only [Erdos132.IntegralAnchor.value_scale] at proportional
  apply mul_left_cancel₀ nz
  linear_combination (D:ℝ)*(normalized i) - x 0*proportional

theorem lower_chart (s : System) [NeZero s.palette] (m : Model) (old : List Poly)
    (prior newer : Datum) (basis newBasis : Pins) (w : List (Nat × Int))
    (same : consistent s m old prior basis=true) (hk : s.palette≤8)
    (sys : s.checkedAt 9=true) (forms : m.checked old w=true)
    (link : aligned m.D (refit m newer).D prior newer newBasis=true) (edges : newer.oldEdges=true)
    (p : Fin 9 → Plane) (x : Fin s.palette → ℝ) (inj : Function.Injective x) (nz : ∀ i,x i≠0)
    (pattern : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=s.palette) s.word i j)) :
    ∃ β unitScale : ℝ,Irrational β ∧ β^2=(newer.trace:ℝ)*β+newer.constant ∧ unitScale≠0 ∧
      Erdos132.FieldTrilateration.gramDet (metric newer β)≠0 ∧
      ∃ X : Plane → ℝ × ℝ,(∀ i : Fin 9,X (p i)=point β (pin newer i.val)) ∧
        ∀ a b,Erdos132.FieldTrilateration.distance
          (Erdos132.PlanarModelTransfer.scaleForm unitScale (metric newer β)) (X a) (X b)=sqDist a b := by
  let D := (refit m newer).D
  have data : (0<m.D ∧ 0<D) ∧ newBasis.correct newer=true ∧ prior.trace=newer.trace ∧
      prior.constant=newer.constant ∧ prior.word=newer.word ∧
      prior.lengths.length=newer.lengths.length ∧ _ := by
    simpa [aligned,and_assoc] using link
  obtain ⟨⟨_,pos⟩,pins,T,C,word,len,_⟩ := data
  have priorInfo : basis.correct prior=true ∧ s.palette=prior.lengths.length ∧ s.word=prior.word ∧ _ := by
    simpa [consistent,and_assoc] using same
  obtain ⟨_,size,oldWord,_⟩ := priorInfo
  obtain ⟨β,irr,shape,parameters⟩ := realized s m old prior basis w same hk sys forms p x inj nz pattern
  have shapeNew : β^2=(newer.trace:ℝ)*β+newer.constant := by simpa only [T,C] using shape
  have norm := rescale_parameters m D prior newer newBasis link size x β parameters
  have den : (D:ℝ)≠0 := by exact_mod_cast pos.ne'
  have unitScale := div_ne_zero (nz 0) den
  let newModel : Model := refit m newer
  have pairs := physical_distance_matrix newModel newer (size.trans len) (oldWord.trans word) edges
    shapeNew p x norm den pattern
  exact ⟨β,x 0/(D:ℝ),irr,shapeNew,unitScale,gram_regular newer newBasis pins irr shapeNew,
    model_coordinates newer newBasis pins irr shapeNew unitScale p pairs⟩

end Erdos132.IntegralReference
#print axioms Erdos132.IntegralReference.rescale_parameters
#print axioms Erdos132.IntegralReference.lower_chart
