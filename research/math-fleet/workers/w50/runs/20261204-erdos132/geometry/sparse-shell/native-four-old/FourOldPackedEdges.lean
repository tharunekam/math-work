module
prelude
public import FourOldPackedCore
@[expose] public section
namespace Erdos132.SparseFourOld

def allEdgesIncluded (t : PaletteTable) (i : Nat) : Bool :=
  let v := atIndex t.spokes i
  let row := atIndex t.rows i
  let adj := atIndex t.upperNeighbours i
  (List.range t.spokes.length).all (fun j =>
    !(decide (i < j) && atMostThree (v ||| atIndex t.spokes j ||| distanceBit row j))
      || ((adj >>> j) &&& 1) == 1)

end Erdos132.SparseFourOld
