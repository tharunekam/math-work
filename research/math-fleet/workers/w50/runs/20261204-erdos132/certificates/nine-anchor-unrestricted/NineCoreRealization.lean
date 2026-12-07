import NineQuartetAllExtensions
import NineProjectiveLower

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical
open Erdos132.IntegralAnchor (Datum Coeff)
open Erdos132.IntegralProjection (Model)
open Erdos132.IntegralReference (Pins aligned consistent refit lower_chart)
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (rareDistances)

/-- All geometric hypotheses concern the actual labelled thirteen sites:
the printed nine-site upper triangle occurs, and the full set uses at most
seven lengths. Every other premise is a Boolean test on the fixed catalogue
row and its certificates. -/
theorem realized_nine_core (s : System) [NeZero s.palette] (m : Model) (old : List Poly)
    (prior c : Datum) (basis newBasis : Pins) (w : List (Nat × Int))
    (same : consistent s m old prior basis=true) (hk : s.palette≤8)
    (projective : s.checkedAt 9=true) (normalized : m.checked old w=true)
    (align : aligned m.D (refit m c).D prior c newBasis=true)
    (d : Table) (L : List Coeff) (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    (edges : c.oldEdges=true) (occupied : c.oldOccupied=true) (hist : c.histograms=true)
    (circles : c.circles=true) (free : c.freeAnchors=true) (enumerated : c.enumeration=true)
    (f : Fin 13 ↪ Plane) (x : Fin s.palette → ℝ)
    (inj : Function.Injective x) (nz : ∀ i,x i≠0)
    (pattern : ∀ i j : Fin 9,i<j → sqDist (f (Fin.castAdd 4 i)) (f (Fin.castAdd 4 j))=
      x (colour (k:=s.palette) s.word i j))
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(rareDistances (univ.map f)).card := by
  obtain ⟨β,scale,irr,shape,nonzero,metricOk,X,placed,isometry⟩ := lower_chart s m old
    prior c basis newBasis w same hk projective normalized align edges (fun a => f (Fin.castAdd 4 a))
    x inj nz pattern
  exact all_extensions d c L geo counts valid edges occupied hist circles free enumerated
    nonzero irr shape metricOk f X placed isometry small

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.realized_nine_core
