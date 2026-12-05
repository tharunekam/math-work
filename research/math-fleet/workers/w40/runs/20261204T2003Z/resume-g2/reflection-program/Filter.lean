import Init

namespace W40PairFilter

def keep (metaWord groupSize rank id : Nat) : Bool :=
  if metaWord = 0 then true else
    let mask := metaWord >>> 3
    let length := mask.log2
    let index := match metaWord%8 with
      | 0 => rank*length/groupSize
      | 1 => rank%length
      | 2 => id%length
      | 3 => ((id*40503+16911) &&& 65535)%length
      | _ => ((id*32483) ^^^ ((id*32483) >>> 13))%length
    mask.testBit index

def select (code : Nat) (group : List Nat) : List Nat :=
  group.zipIdx.filterMap fun (i,j) => if keep code group.length j i then some i else none

end W40PairFilter
