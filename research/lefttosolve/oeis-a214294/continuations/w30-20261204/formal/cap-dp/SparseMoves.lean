import WeightedImage

/-! The weighted physical NFA has nine reachable raw carries. Its sparse
choice table retains every legal physical move for either row mode. -/
namespace CapDP.SparseMoves
open CapDP.RowMachine CapDP.SymbolicImage CapDP.WeightedImage

abbrev Index := Fin 9
def raw (j : Index) : S := (#[0,1,4,7,9,36,57,60,61] : Array S)[j.val]!

structure Move where
  out : PairDigit
  next : Index
  fee : Nat
  deriving DecidableEq

def ordinary : Array (Array (List Move)) := #[
  #[[⟨0,0,1⟩,⟨3,4,0⟩,⟨3,5,0⟩,⟨0,6,0⟩,⟨2,7,1⟩],[⟨0,0,0⟩,⟨2,7,0⟩],[⟨1,0,1⟩,⟨1,6,0⟩,⟨3,7,1⟩],[⟨1,0,0⟩,⟨3,7,0⟩]],
  #[[⟨0,0,0⟩,⟨2,7,0⟩],[],[⟨1,0,0⟩,⟨3,7,0⟩],[]],
  #[[⟨2,0,1⟩,⟨2,6,0⟩],[⟨2,0,0⟩],[⟨3,0,1⟩,⟨3,6,0⟩],[⟨3,0,0⟩]],
  #[[⟨3,0,0⟩],[],[],[]],
  #[[⟨0,1,0⟩,⟨2,8,0⟩],[],[⟨1,1,0⟩,⟨3,8,0⟩],[]],
  #[[⟨2,2,1⟩,⟨2,8,0⟩],[⟨2,2,0⟩],[⟨3,2,1⟩,⟨3,8,0⟩],[⟨3,2,0⟩]],
  #[[⟨0,3,0⟩],[],[⟨1,3,0⟩],[]],
  #[[⟨2,3,1⟩],[⟨2,3,0⟩],[⟨3,3,1⟩],[⟨3,3,0⟩]],
  #[[⟨2,3,0⟩],[],[⟨3,3,0⟩],[]]]

def flush : Array (Array (List Move)) := #[
  #[[⟨0,0,0⟩],[⟨0,0,0⟩],[⟨1,0,0⟩],[⟨1,0,0⟩]],
  #[[⟨0,0,0⟩],[],[⟨1,0,0⟩],[]],
  #[[⟨2,0,0⟩],[⟨2,0,0⟩],[⟨3,0,0⟩],[⟨3,0,0⟩]],
  #[[⟨3,0,0⟩],[],[],[]],
  #[[⟨0,1,0⟩],[],[⟨1,1,0⟩],[]],
  #[[⟨2,2,0⟩],[⟨2,2,0⟩],[⟨3,2,0⟩],[⟨3,2,0⟩]],
  #[[⟨0,3,0⟩],[],[⟨1,3,0⟩],[]],
  #[[⟨2,3,0⟩],[⟨2,3,0⟩],[⟨3,3,0⟩],[⟨3,3,0⟩]],
  #[[⟨2,3,0⟩],[],[⟨3,3,0⟩],[]]]

def choices (tail : Bool) (j : Index) (d : PairDigit) : List Move :=
  ((if tail then flush else ordinary)[j.val]!)[d.val]!

/-- This small kernel computation compares the sparse table to the
physical NFA, simultaneously checking carry closure and each charged edge. -/
theorem covers : ∀ (f : Bool) (k : Index) (d : PairDigit) (g : Digit),
    Allowed ⟨f,none⟩ d g → ∀ t ∈ nfaStep (f,g) (raw k),
    ∃ m ∈ choices f k d,
        m.out=destDigit d g ∧ raw m.next=t ∧ m.fee=charge ⟨f,none⟩ d g := by decide +kernel

def check (child : Children) : List RowSpec → Nat → Nat → Index → Nat → Bool
  | [], src, dst, k, rem => decide (src≠1 ∨ raw k≠0 ∨ rem≠0 ∨ dst=1)
  | r::rs, src, dst, k, rem =>
    if src=0 then true else
      (List.finRange 4).all fun d =>
        let nextSrc := child src d
        if nextSrc=0 then true else
          (choices r.flush k d).all fun m =>
            if m.fee≤rem then check child rs nextSrc (child dst m.out) m.next (rem-m.fee)
            else true

theorem path (child : Children) (dead : ∀ i, child 0 i=0)
    {layout : List RowSpec} {q : S} {ins outs : List PairDigit} {digits : List Digit}
    (trajectory : ImagePath layout q ins digits outs) {src dst rem : Nat} {k : Index}
    (state : raw k=q) (pass : check child layout src dst k rem=true)
    (budget : rem=cost layout ins digits) (input : Reads child src ins) :
    Reads child dst outs := by
  induction trajectory generalizing src dst rem k with
  | done =>
    change decide (src≠1 ∨ raw k≠0 ∨ rem≠0 ∨ dst=1)=true at pass
    rcases of_decide_eq_true pass with h|h|h|h
    · exact (h input).elim
    · exact (h state).elim
    · exact (h budget).elim
    · exact h
  | @step row rs q t d g is gs os allow physical rest ih =>
    by_cases bad : src=0
    · subst src
      exact (dead_rejects child dead _ input).elim
    by_cases empty : child src d=0
    · change Reads child (child src d) is at input
      rw [empty] at input
      exact (dead_rejects child dead _ input).elim
    have free : Allowed ⟨row.flush,none⟩ d g := ⟨allow.1,allow.2.1,Or.inl rfl⟩
    have step : t∈nfaStep (row.flush,g) (raw k) := by rwa [state]
    obtain ⟨m,hm,out,next,fee⟩ := covers row.flush k d g free t step
    change m.fee=charge row d g at fee
    change rem=charge row d g+cost rs is gs at budget
    have enough : m.fee≤rem := by omega
    simp only [check,if_neg bad] at pass
    have digit := List.all_eq_true.mp pass d (List.mem_finRange d)
    simp only [if_neg empty] at digit
    have edge := List.all_eq_true.mp digit m hm
    simp only [if_pos enough,out] at edge
    exact ih next edge (by omega) input

end CapDP.SparseMoves
