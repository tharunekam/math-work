module

prelude
public import FrontierBitset

@[expose] public section

namespace Erdos41.FrontierExactBitset

/-- Bit z of this mask indicates an equation z+a=c+d+e in old row entries. -/
def twiceMask (row : List Nat) : Nat :=
  FrontierBitset.rightShiftUnion (FrontierBitset.old3 row) row

/-- A new x is forbidden when two copies of x plus an old entry collide with
an all-old triple. -/
theorem twice_excludes {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (row : List Nat) (hrow : ∀ a ∈ row, P a) (x : Nat) (hx : x ∉ row)
    (hbit : (twiceMask row).testBit (2*x)=true) : ¬ P x := by
  intro hPx
  obtain ⟨a,ha,hh⟩ := FrontierBitset.right_witness (FrontierBitset.old3 row) row (2*x) hbit
  obtain ⟨c,hc,d,hd,e,he,hs⟩ := FrontierBitset.old3_witness row (a+2*x) hh
  have support (u v z : Nat) (hu : P u) (hv : P v) (hz : P z) :
      PrefixTransplant.Supported P [u,v,z] := by
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl <;> assumption
  have hp := hP [x,x,a] [c,d,e] (support _ _ _ hPx hPx (hrow _ ha))
    (support _ _ _ (hrow _ hc) (hrow _ hd) (hrow _ he)) rfl rfl (by
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
      omega)
  have hm := hp.mem_iff.mp (show x ∈ [x,x,a] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact hx (by assumption)

def savedBits (t : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if t.testBit (2*y) then (1 <<< y) ||| savedBits t ys else savedBits t ys

/-- Evaluate the two-copy rule only at the listed special candidates, and use
the one-copy rule on the full interval. The two rules share the first right
shift of the old three-sum mask. -/
def sparseBlocked (special row : List Nat) : Nat :=
  let t := twiceMask row
  FrontierBitset.rightShiftUnion t row ||| savedBits t special

private theorem or_witness {a b : Bool} (h : (a || b)=true) : a=true ∨ b=true := by
  cases a <;> cases b <;> simp_all

private theorem singleton_hit (y x : Nat) (hb : ((1 : Nat) <<< y).testBit x=true) : x=y := by
  rw [Nat.testBit_shiftLeft] at hb
  obtain ⟨hl,hb'⟩ := Bool.and_eq_true_iff.mp hb
  have hh := of_decide_eq_true hl
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb'
  omega

private theorem savedBits_sound (t : Nat) (special : List Nat) (x : Nat)
    (hb : (savedBits t special).testBit x=true) : t.testBit (2*x)=true := by
  induction special with
  | nil => simp [savedBits] at hb
  | cons y ys ih =>
    cases hy : t.testBit (2*y) with
    | false =>
      exact ih (by simpa [savedBits,hy] using hb)
    | true =>
      have h : ((1 <<< y) ||| savedBits t ys).testBit x=true := by
        simpa [savedBits,hy] using hb
      rw [Nat.testBit_or] at h
      rcases or_witness h with h | h
      · have he := singleton_hit y x h
        simpa [he] using hy
      · exact ih h

theorem sparse_excludes (special : List Nat) {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (row : List Nat) (hrow : ∀ a ∈ row, P a) (x : Nat) (hx : x ∉ row)
    (hbit : (sparseBlocked special row).testBit x=true) : ¬ P x := by
  change ((FrontierBitset.blocked row) ||| savedBits (twiceMask row) special).testBit x=true at hbit
  rw [Nat.testBit_or] at hbit
  rcases or_witness hbit with h | h
  · exact FrontierBitset.blocked_excludes hP row hrow x hx h
  · exact twice_excludes hP row hrow x hx (savedBits_sound _ _ _ h)

end Erdos41.FrontierExactBitset
#print axioms Erdos41.FrontierExactBitset.twice_excludes
#print axioms Erdos41.FrontierExactBitset.sparse_excludes
