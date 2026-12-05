import W51DiamondKernel
import W51SevenHistory
import Rule30Gap16Spacetime

/-! Exact finite causal diamonds. After the midpoint of a singleton center
scan one cell can be discarded from each end of the packed interval on
every tick. -/

namespace W51.CausalDiamond
open W51.SevenHistory W51.Gap16Packed.Spacetime

def Stores (s : Nat → Int → Bool) (t h row : Nat) : Prop :=
  ∀ j, j≤2*h → row.testBit j=s t ((j : Int)-(h : Int))

/-- A radius h+1 row contains precisely the three inputs needed for every
cell of the next radius h row. -/
theorem shrink_correct (s : Nat → Int → Bool) (update : Evolves s) (t h row : Nat)
    (stored : Stores s t (h+1) row) : Stores s (t+1) h (shrink h row) := by
  intro j hj
  rw [shrink,Nat.testBit_mod_two_pow,decide_eq_true (show j<2*h+1 by omega),Bool.true_and,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    stored j (by omega),stored (1+j) (by omega),stored (2+j) (by omega),update]
  rw [show (j : Int)-((h+1 : Nat) : Int)=((j : Int)-(h : Int))-1 by omega,
    show ((1+j : Nat) : Int)-((h+1 : Nat) : Int)=(j : Int)-(h : Int) by omega,
    show ((2+j : Nat) : Int)-((h+1 : Nat) : Int)=(j : Int)-(h : Int)+1 by omega]

def tail (M : Nat) : Nat → Nat
  | 0 => rows M
  | k+1 => shrink (M-(k+1)) (tail M k)

theorem tail_correct (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (M k : Nat) (hk : k≤M) : Stores s (M+k) (M-k) (tail M k) := by
  induction k with
  | zero => exact fun j _ => physical s start update M j
  | succ k ih =>
    have prev := ih (by omega)
    rw [show M-k=(M-(k+1))+1 by omega] at prev
    exact shrink_correct s update (M+k) (M-(k+1)) (tail M k) prev

def rowAt (M t : Nat) : Nat := if t≤M then rows t else tail M (t-M)

theorem reads (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (M t j : Nat) (ht : t≤2*M) (inside : j≤2*radius M t) :
    (rowAt M t).testBit j=s t ((j : Int)-(radius M t : Int)) := by
  by_cases first : t≤M
  · simpa only [rowAt,radius,if_pos first] using physical s start update t j
  · have end_ := tail_correct s start update M (t-M) (by omega)
    have width : M-(t-M)=2*M-t := by omega
    have where_ : M+(t-M)=t := by omega
    rw [radius,if_neg first] at inside
    have read := end_ j (by omega)
    simpa only [rowAt,radius,if_neg first,width,where_] using read

/-- Exact update for a single pass through the expanding and contracting
halves. Its largest row has radius M, and the first eastern cell is retained
at every age strictly below 2M. -/
theorem advance (M t : Nat) : rowAt M (t+1)=nextRow M t (rowAt M t) := by
  unfold nextRow
  by_cases early : t<M
  · have a : t≤M := by omega
    have b : t+1≤M := by omega
    simp only [rowAt,if_pos early,if_pos a,if_pos b] <;> rfl
  · by_cases edge : t=M
    · subst t
      have later : ¬M+1≤M := by omega
      simp only [rowAt,if_neg early,if_neg later,if_pos (Nat.le_refl M),
        show M+1-M=1 by omega,tail,show 2*M-(M+1)=M-1 by omega]
    · have after : ¬t≤M := by omega
      have later : ¬t+1≤M := by omega
      simp only [rowAt,if_neg early,if_neg after,if_neg later,
        show t+1-M=(t-M)+1 by omega,tail,show M-(t-M+1)=2*M-(t+1) by omega]

#print axioms Stores
#print axioms shrink_correct
#print axioms tail_correct
#print axioms rowAt
#print axioms reads
#print axioms advance
end W51.CausalDiamond
