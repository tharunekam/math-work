import UncappedSevenReadout

namespace Erdos132.SevenPinGeometry
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.UncappedSevenFinish
open OMA.S_erdos_132 (rareDistances)

def tripleRegistered {A} (q : Chart A) (t : Tree) (a b c : Fin 4) : Prop :=
  accepts t (code q a) (code q b) (chordHue q a b)
    ⟨code q c,chordHue q a c,chordHue q b c⟩=true

/-- A physical ten-site deletion may already certify two rare labels in every completion.
Otherwise its three observers must occupy an entry in the signed retained-triple table. -/
theorem rare_of_three_observers {A} (q : Chart A) (size : A.card=11) {w : Nat}
    (root : Registered w) (given : Form q w)
    (seven : (sevenPins q).card=7) (few : (spectrum (sevenPins q)).card≤4)
    (t : Tree) (complete : graded root.context.bank.original t t=true)
    (triple : ∀ a b c,code q a<code q b → code q b<code q c →
      2≤(rareDistances A).card ∨ tripleRegistered q t a b c) :
    2≤(rareDistances A).card := by
  classical
  by_contra fail
  have keep (a b c : Fin 4) (ab : code q a<code q b) (bc : code q b<code q c) :=
    (triple a b c ab bc).resolve_left fail
  obtain ⟨e,ascending⟩:=Erdos132.PhysicalSixSpokes.sorted_labels (code q) (codes_distinct q seven few)
  let a:=e 0
  let b:=e 1
  let c:=e 2
  let d:=e 3
  have hab : code q a<code q b:=ascending (by decide)
  have hbc : code q b<code q c:=ascending (by decide)
  have hcd : code q c<code q d:=ascending (by decide)
  have distinct : [a,b,c,d].Nodup :=
    (show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map e.injective
  have hc : chordHue q c d<5 := (q.label (chord c d).1 (chord c d).2).isLt
  have ok:=four_deletions complete (code q a) (code q b) (chordHue q a b)
    ⟨code q c,chordHue q a c,chordHue q b c⟩ ⟨code q d,chordHue q a d,chordHue q b d⟩
    (chordHue q c d) hcd hc (keep a b c hab hbc) (keep a b d hab (hbc.trans hcd))
    (keep a c d (hab.trans hbc) hcd) (keep b c d hbc hcd)
  exact fail (rare_of_observer_hues q size _ (observer_hues q root given a b c d distinct) ok)
end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.rare_of_three_observers
