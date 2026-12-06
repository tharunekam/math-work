import W51ForcedPacked

/-! A finite certificate that white observations hit every progression
in a prescribed window. The folded word takes the OR of 20 shifts,
using six binary unions instead of enumerating the starting phases.
All operations are ordinary natural-number operations in the kernel. -/
namespace W51.ForcedCover
open W51.ForcedPacked

def whites (n h : Nat) : Nat :=
  (scan (fun _ => false) h 0 n ^^^ (2^h-1))%2^h

private theorem white_at {n h i : Nat} (hit : (whites n h).testBit i=true) :
    i<h ∧ cells (fun _ => false) n i 0=false := by
  unfold whites at hit
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at hit
  by_cases hi : i<h
  · rw [decide_eq_true hi,Bool.true_and,scan_value (fun _ => false) n h i hi] at hit
    exact ⟨hi,by cases e : cells (fun _ => false) n i 0 <;> simp_all⟩
  · rw [decide_eq_false hi] at hit
    contradiction

def fold (p v : Nat) : Nat → Nat
  | 0 => v
  | r+1 => let z := fold p v r
           z ||| (z >>> (2^r*p))

private theorem folded_hit {p v r a : Nat} (hit : (fold p v r).testBit a=true) :
    ∃ k, k<2^r ∧ v.testBit (a+k*p)=true := by
  induction r generalizing a with
  | zero => exact ⟨0,by decide,by simpa only [Nat.zero_mul,Nat.add_zero] using hit⟩
  | succ r ih =>
    change ((fold p v r) ||| ((fold p v r) >>> (2^r*p))).testBit a=true at hit
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with low | high
    · obtain ⟨k,hk,bit⟩ := ih (a := a) low
      exact ⟨k,by rw [Nat.pow_succ]; omega,bit⟩
    · obtain ⟨k,hk,bit⟩ := ih (a := 2^r*p+a) high
      refine ⟨2^r+k,by rw [Nat.pow_succ]; omega,?_⟩
      rw [Nat.add_mul,show a+(2^r*p+k*p)=2^r*p+a+k*p by omega]
      exact bit

def twenty (p v : Nat) : Nat :=
  fold p v 4 ||| (fold p v 2 >>> (16*p))

private theorem twenty_hit {p v a : Nat} (hit : (twenty p v).testBit a=true) :
    ∃ k, k<20 ∧ v.testBit (a+k*p)=true := by
  rw [twenty,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
  rcases hit with low | high
  · obtain ⟨k,hk,bit⟩ := folded_hit low
    change k<16 at hk
    exact ⟨k,by omega,bit⟩
  · obtain ⟨k,hk,bit⟩ := folded_hit high
    change k<4 at hk
    refine ⟨16+k,by omega,?_⟩
    rw [Nat.add_mul,show a+(16*p+k*p)=16*p+a+k*p by omega]
    exact bit

def all_starts (word : Nat) : Bool := decide (word%2^32=2^32-1)

private theorem start_bit {v a : Nat} (all : all_starts v=true) (small : a<32) :
    v.testBit a=true := by
  have eq : v%2^32=2^32-1 := of_decide_eq_true all
  have b := congrArg (fun n : Nat => n.testBit a) eq
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true small,
    Bool.true_and] using b

def accepts (n h : Nat) : Bool :=
  let mask := whites n h
  (List.range 31).all (fun j => all_starts (twenty (j+2) mask))

/-- This single true Boolean certifies 32 starting ages at every
stride from 2 through 32. The witness precedes h and has k<20. -/
theorem sound {n h : Nat} (cert : accepts n h=true) (a p : Nat)
    (start : a<32) (two : 2≤p) (stride : p≤32) :
    ∃ k, k<20 ∧ a+k*p<h ∧ cells (fun _ => false) n (a+k*p) 0=false := by
  change (List.range 31).all (fun j => all_starts (twenty (j+2) (whites n h)))=true at cert
  have all := List.all_eq_true.mp cert (p-2) (List.mem_range.mpr (by omega))
  rw [show p-2+2=p by omega] at all
  obtain ⟨k,hk,bit⟩ := twenty_hit (start_bit all start)
  exact ⟨k,hk,white_at bit⟩

/-- The two extremizers from the independent coordinatewise
4,063,232-progression census are initial kernel calibrations. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot : accepts 66 450=true ∧ accepts 1460 450=true := by decide +kernel

#print axioms sound
#print axioms pilot
end W51.ForcedCover
