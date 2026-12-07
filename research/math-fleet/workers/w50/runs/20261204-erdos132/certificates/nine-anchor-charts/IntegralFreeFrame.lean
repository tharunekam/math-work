import IntegralAnchorFrame

namespace Erdos132.IntegralAnchor

def Datum.freeAnchors (d : Datum) : Bool :=
  (d.charts.all fun c => checkColumns d c) &&
  (List.range 512).all fun m =>
    ((List.range 9).countP m.testBit < 9-2*(7-d.lengths.length)) ||
    d.charts.any (fun c => containsPins m c.pins)

def Datum.oldOccupied (d : Datum) : Bool :=
  d.lengths.all fun v => (List.range 9).any fun j =>
    (List.range j).any fun i => distance d (pin d i) (pin d j)==v

def Datum.lowerChecked (d : Datum) : Bool :=
  d.oldEdges && d.oldOccupied && d.histograms && d.circles && d.freeAnchors && d.enumeration

end Erdos132.IntegralAnchor
