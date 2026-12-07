import StarBits
import MaskReflection

namespace E19Star
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

def chosenEnd (left right i : Nat) : Nat :=
  if left.testBit i then (edge i).1
  else if right.testBit i then (edge i).2 else 10

def tailPoint (left right i : Nat) : Point := pointOf (chosenEnd left right i)

def chartRow (labels : List Nat) (left right i : Nat) : R :=
  (starId i, lab labels (pointOf 10) + lab labels (tailPoint left right i))

def rowOK (labels : List Nat) (seen allowed : Nat) (p : R) : Bool :=
  decide (useMask p &&& seen = 0 ∧
    useMask p &&& (allowed ||| edgeMask labels p) = useMask p)

/-- Each listed arm is checked once against the same fixed base palette. -/
def chartOK (B labels colors : List Nat) (left right spare : Nat) : Bool :=
  let old := rawRows B colors
  let seen := unionWith useMask old
  let allowed := allowedMask labels old
  fastOK B labels colors &&
    (List.range 45).all (fun i => if ((left ||| right) ||| spare).testBit i then
      rowOK labels seen allowed (chartRow labels left right i) else true)

theorem rowOK_of_chart {B labels colors : List Nat} {left right spare q i : Nat}
    (ok : chartOK B labels colors left right spare = true)
    (cover : covers (left ||| right) spare q = true) (hi : i ∈ pairsOf q) :
    rowOK labels (unionWith useMask (rawRows B colors)) (allowedMask labels (rawRows B colors))
      (chartRow labels left right i) = true := by
  obtain ⟨range,bit⟩ := List.mem_filter.mp hi
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at cover
  have avail := subset_bit cover.1 bit
  simp only [chartOK,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 i range
  simpa only [avail,if_true] using h

end E19Star
