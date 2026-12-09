import CompactObserverCloud
import CompactObserverWalk

namespace Erdos132.SevenPinGeometry
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.UncappedObserverRegistration (Arc firstPass pairPass checkedDenials next ignore_late9)
open Erdos132.PackedSubword (Realizes)

/-- Only the one- and two-observer signed registries enter the common
eleven-, twelve- and thirteen-site graph. -/
structure CompactPairRoot (w : Nat) where
  root : Registered w
  old : Erdos132.UncappedObserverRegistration.Bank
  incoming : FirstStarControl w root old
  stars : firstPass old=true
  joins : ∀s∈old.stars,pairPass old s=true
  oneGram : checkedDenials 8 w old.singleGram
  twoGram : checkedDenials 9 w old.pairGram
  graph : Erdos132.CompactObservers.Board
  sameStars : graph.stars=old.stars
  samePins : graph.base=root.context.bank.original
  classify : ∀a∈old.stars,∀v∈next old a,graph.edge a v.site=some v.hue ∨
    ¬Realizes 9 5 (observerWord 9 w a v.site 0 v.hue 0 0)

theorem CompactPairRoot.chart_star {A w} (g : CompactPairRoot w) (q : Chart A) (f : Form q w)
    (a b c : Fin 4) (apart : [a,b,c].Nodup) : code q a∈g.old.stars :=
  Erdos132.UncappedObserverRegistration.first g.stars
    (initial_of_signed_stars q g.root f g.old g.incoming a)
    (unblocked_one q f g.old a b c apart g.oneGram)

theorem CompactPairRoot.chart_pair {A w} (g : CompactPairRoot w) (q : Chart A) (f : Form q w)
    (a b c : Fin 4) (apart : [a,b,c].Nodup) (other : [b,a,c].Nodup)
    (asc : code q a<code q b) :
    g.graph.edge (code q a) (code q b)=some (q.label (outside a) (outside b)).val := by
  have ha:=g.chart_star q f a b c apart
  have hb:=g.chart_star q f b a c other
  have avail:=Erdos132.UncappedObserverRegistration.pair (g.joins _ ha) hb asc
    (q.label (chord a b).1 (chord a b).2).isLt (unblocked_pair q f g.old a b c apart g.twoGram)
  change Arc.mk (code q b) (chordHue q a b)∈next g.old (code q a) at avail
  rw [chart_chord] at avail
  rcases g.classify _ ha _ avail with hit|excluded
  · exact hit
  · have realizes:=observer_realizes q f a b c apart 9 (Or.inr (Or.inl rfl))
    have same:=ignore_late9 w (code q a) (code q b) (code q c)
      (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
      (q.label (outside b) (outside c)).val
    rw [same] at realizes
    exact False.elim (excluded realizes)

end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.CompactPairRoot.chart_star
#print axioms Erdos132.SevenPinGeometry.CompactPairRoot.chart_pair
