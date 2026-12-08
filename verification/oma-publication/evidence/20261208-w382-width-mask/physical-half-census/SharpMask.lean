prelude
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdős142.Sharpness

/-- Forty chosen sites in the registered interval with the 23+17 split. -/
def witness : List Nat :=
  [1,2,3,5,6,8,9,10,17,18,19,21,22,27,29,30,33,34,35,37,38,40,44,
   56,60,63,64,65,69,71,74,76,77,78,81,82,84,88,89,90]

def mask : Nat := 0x71674a39100116e686e076e

def overlap (d : Nat) : Nat :=
  mask &&& (mask >>> d) &&& (mask >>> (2*d)) &&& (mask >>> (3*d))

theorem witness_bits : witness.all (fun i => mask.testBit i) = true := rfl

theorem zero_overlaps :
    (List.range 30).all (fun i => decide (overlap (i+1) = 0)) = true := rfl

theorem cardinality : witness.Nodup ∧ witness.length = 40 ∧
    (witness.filter (fun i => decide (i ≤ 45))).length = 23 ∧
    (witness.filter (fun i => decide (45 < i))).length = 17 ∧
    witness.all (fun i => decide (1 ≤ i ∧ i ≤ 90)) = true := by decide +kernel

/-- Any positive difference for four points in this interval ranges from
one through thirty. A common starting bit would survive all four shifts. -/
theorem no_four (a : Fin 91) (gap : Fin 30) :
    ¬ (a.val ∈ witness ∧ a.val+(gap.val+1) ∈ witness ∧
       a.val+2*(gap.val+1) ∈ witness ∧ a.val+3*(gap.val+1) ∈ witness) := by
  intro h
  obtain ⟨one,two,three,four⟩ := h
  let d := gap.val+1
  have z : overlap d = 0 := of_decide_eq_true
    (List.all_eq_true.mp zero_overlaps gap.val (List.mem_range.mpr gap.isLt))
  have chosen (i : Nat) (hi : i ∈ witness) : mask.testBit i = true :=
    List.all_eq_true.mp witness_bits i hi
  have h0 := chosen _ one
  have h1 : mask.testBit (d+a.val) = true := by
    rw [Nat.add_comm]; exact chosen _ two
  have h2 : mask.testBit (2*d+a.val) = true := by
    rw [Nat.add_comm]; exact chosen _ three
  have h3 : mask.testBit (3*d+a.val) = true := by
    rw [Nat.add_comm]; exact chosen _ four
  have hz := congrArg (fun n : Nat => n.testBit a.val) z
  simp only [overlap, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at hz
  simp [h0, h1, h2, h3] at hz

end Erdős142.Sharpness

#print axioms Erdős142.Sharpness.cardinality
#print axioms Erdős142.Sharpness.no_four
