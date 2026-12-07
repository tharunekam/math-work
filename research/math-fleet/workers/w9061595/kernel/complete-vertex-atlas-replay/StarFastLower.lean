import StarBatchSound
import StarColumnsData
import StarFastGate
import StarRawTables

namespace E19Star.Data
open E19Enum

def rankMask (r : Nat) : Nat :=
  foldOr (fun i => if columnBit i r then 2^i else 0) (List.range 45)

theorem rankMask_eq (r : Nat) : rankMask r = qFromColumns column r := by
  simp only [rankMask,qFromColumns,column_bit]

def quickImage (p : List Nat) (i : Nat) : Nat :=
  let (a,b,c) := if i<165 then Raw.xyz i else fastDecode i
  idOf (label p a) (label p b) (label p c)

theorem quickImage_eq (p : List Nat) (i : Nat) : quickImage p i = imageId p i := by
  by_cases h : i<165
  · simp only [quickImage,if_pos h,(Raw.xyz_link h).1,imageId]
  · simp only [quickImage,if_neg h,imageId]

def quickExtend (n : Nat) (B : State) (q : Nat) : State :=
  B ++ (pairsOf q).map (fun i =>
    let (a,b,_) := Raw.arm i
    sortedId a b n)

theorem quickExtend_eq (n : Nat) (B : State) (q : Nat) :
    quickExtend n B q = extend n B q := by
  apply congrArg (B ++ ·)
  apply List.map_congr_left
  intro i h
  have hi := List.mem_range.mp (List.mem_filter.mp h).1
  rw [Raw.arm_link hi]


def quickArc (n : Nat) (B : State) (w : Nat) : Bool :=
  let target := arcTarget n w
  let p := arcPerm n w
  let q := rankMask (w % 16384)
  let im := ((quickExtend n B q).map (quickImage p)).foldr insertId []
  (target < stateCount (n+1)) && permutationOK p && fixesTail n p &&
    (im == stateAt (n+1) target)

theorem quickArc_eq (n : Nat) (B : State) (w : Nat) :
    quickArc n B w = checkArc column n B w := by
  have same (p : List Nat) : quickImage p = imageId p := funext (quickImage_eq p)
  simp only [quickArc,checkArc,smallImage,quickExtend_eq,rankMask_eq,same]

def fastLower (n a : Nat) : Bool :=
  let B := stateAt n a
  let arcs := arcsFor n a
  let elig := Fast.fastEligibleWord column n B
  arcs.all (quickArc n B) && (elig &&& foldOr (fun w => 1 <<< (w%16384)) arcs == elig)

theorem fastLower_eq (n a : Nat) : fastLower n a = lowerChecker column n a := by
  have same (B : State) : quickArc n B = checkArc column n B := funext (quickArc_eq n B)
  simp only [fastLower,lowerChecker,Fast.fastEligibleWord_eq,same]

end E19Star.Data
