import ProjectiveModelTransfer
import QuartetShapeCertificate
import NineQuartetRealized
import EisensteinPlanarSites

namespace Erdos132.QuartetShapeCertificate

open Erdos132.NineQuartetCensus (Table slot allSites slot_increasing slot_bound)
open Erdos132.IntegralAnchor (Datum Coeff value)
open Erdos132.IntegralAnchorGeometry (point metric distance_value)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.TriangularWordModels (Model)
open Erdos132.EisensteinPlanarFamily (embed embed_injective embed_norm)

private def reflect (x : Int × Int) := (x.1,-x.2)

private theorem reflect_injective : Function.Injective reflect := by
  intro x y eq
  have twice := congrArg reflect eq
  simpa [reflect] using twice

private theorem lattice_square (x y : Int × Int) :
    sqDist (embed (reflect x)) (embed (reflect y))=(Erdos132.TriangularModels.distSq x y : ℝ) := by
  have norm : Erdos132.EisensteinTernary.normSq (reflect x) (reflect y)=
      Erdos132.TriangularModels.distSq x y := by
    simp only [reflect,Erdos132.EisensteinTernary.normSq,Erdos132.TriangularModels.distSq,
      Erdos132.TriangularModels.normSq]
    ring
  exact (embed_norm (reflect x) (reflect y)).symm.trans (congrArg (fun t : ℤ => (t : ℝ)) norm)

noncomputable def modelSites (m : Model) (w : MapRow)
    (distinct : ∀ i j : Fin 13,i≠j → Erdos132.TriangularWordModels.point m i≠
      Erdos132.TriangularWordModels.point m j)
    (permutation : ∀ i j : Fin 13,target w i=target w j → i=j) : Fin 13 ↪ Plane where
  toFun i := embed (reflect (Erdos132.TriangularWordModels.point m (target w i)))
  inj' := by
    intro i j eq
    apply permutation i j
    by_contra ne
    exact distinct _ _ ne (reflect_injective (embed_injective eq))

/-- An accepted integer certificate at an occupied four-profile chart gives the
ordinary indexed Euclidean similarity to the displayed triangular-lattice model. -/
theorem physical (d : Table) (L : List Coeff) (m : Model) (w : MapRow)
    (accepted : checked d L m w=true) (valid : Erdos132.TriangularWordModels.Valid m)
    (c : Datum) (geo : d.geometryChecked c L=true) (β s : ℝ)
    (shape : β^2=(c.trace:ℝ)*β+c.constant)
    (f : Fin 13 ↪ Plane) (X : Plane → ℝ × ℝ)
    (positions : ∀ a : Fin 13,X (f a)=point β ((allSites c).getD (source w a) default))
    (isometry : ∀ a b,Erdos132.FieldTrilateration.distance (scaleForm s (metric c β)) (X a) (X b)=
      sqDist a b) :
    Similar f (modelSites m w valid.2.2.2.2.2.1 (verified accepted).2.2.1) := by
  obtain ⟨⟨ij,jk,kl,last⟩,_,permutation,conditions⟩ := verified accepted
  apply Erdos132.ProjectiveSimilarity.of_integer_coefficients f _ β s (coefficient d L w) (lattice m w)
  · intro a b ab
    have ordered : source w a<source w b := slot_increasing ij jk kl ab
    have bounded : source w b<9+d.newSites := slot_bound ij jk kl last b
    have code := d.pair_value geo ordered bounded
    have equal : coefficient d L w a b=Erdos132.IntegralAnchor.distance c
        ((allSites c).getD (source w a) default) ((allSites c).getD (source w b) default) := by
      unfold coefficient
      rw [List.getD_eq_getElem?_getD,code]
      rfl
    rw [equal,←isometry,distance_scaleForm,positions,positions,distance_value c shape]
  · intro a b _
    exact lattice_square _ _
  · exact conditions

end Erdos132.QuartetShapeCertificate
#print axioms Erdos132.QuartetShapeCertificate.physical
