import QuartetShapeCertificate
import RegularThirteenWords

namespace Erdos132.DodecagonChart

open Erdos132.NineQuartetCensus (Table)
open Erdos132.QuartetShapeCertificate (MapRow source target)
open Erdos132.RegularThirteenWords (orbit151)

def tag (labels k : Nat) := Erdos132.NineQuartetCensus.digit labels k

def Covers (d : Table) (w : MapRow) (labels : Nat) : Prop :=
  (w.first<w.second ∧ w.second<w.third ∧ w.third<w.fourth ∧ w.fourth<d.newSites) ∧
  (∀ i j : Fin 13,target w i=target w j → i=j) ∧
  (∀ i j : Fin 13,i<j →
    d.pair (source w (min (target w i) (target w j))) (source w (max (target w i) (target w j)))=
      tag labels (Erdos132.RegularThirteenWords.digit orbit151.word i.val j.val))

instance (d : Table) (w : MapRow) (labels : Nat) : Decidable (Covers d w labels) := by
  unfold Covers
  infer_instance

end Erdos132.DodecagonChart
