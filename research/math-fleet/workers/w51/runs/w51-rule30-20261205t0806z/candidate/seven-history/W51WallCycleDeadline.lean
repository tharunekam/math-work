import W51WallJumpLanguage
import W51ForcedEcho

/-! A finite positive western row cannot follow a prescribed nonempty
cycle of valuation blocks indefinitely. Each extra repetition costs a
full cycle of binary seed precision, uniformly over the lengths and
choices of every block. Only the finite-row advancing edge is used. -/
namespace W51.WallCycleDeadline

open W51.ForcedPacked W51.WallTwoPhaseJump W51.WallJumpLanguage

def cycles (n : Nat) (bs : List Block) : Nat → Prop
  | 0 => True
  | k+1 => follows n bs ∧ cycles (after n bs) bs k

private theorem tick_shift (n t : Nat) : signal (jump n) t=signal n (depth n+1+t) := by
  have grow (k : Nat) : rows (fun _ => false) (jump n) k=rows (fun _ => false) n (depth n+1+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (tick false) ih
  exact congrArg (fun y : Nat => y.testBit 0) (grow t)

theorem trace_shift (n : Nat) (bs : List Block) (yes : follows n bs) (t : Nat) :
    signal (after n bs) t=signal n (width bs+t) := by
  induction bs generalizing n with
  | nil => simp [after,width]
  | cons b rest ih =>
    obtain ⟨head,tail⟩ := yes
    change signal (after (jump n) rest) t=signal n (b.1+1+width rest+t)
    rw [ih (jump n) tail,tick_shift,head.2.2,Nat.add_assoc (b.1+1)]

private theorem window (bs : List Block) (n m : Nat) (a : follows n bs) (b : follows m bs)
    (valid : ∀ v∈bs, 3≤v.1 ∧ v.1%2=1) (t : Nat) (ht : t<width bs) : signal n t=signal m t := by
  let tail := fun _ : Nat => false
  have noEnd (x : Nat) : observe x tail 0 := by intro i hi; omega
  have x := (itinerary_iff bs tail 0 n valid).mpr ⟨a,noEnd _⟩ t (by omega)
  have y := (itinerary_iff bs tail 0 m valid).mpr ⟨b,noEnd _⟩ t (by omega)
  exact x.trans y.symm

theorem repeated_window (bs : List Block) (k n m : Nat) (a : cycles n bs k) (b : cycles m bs k)
    (valid : ∀ v∈bs, 3≤v.1 ∧ v.1%2=1) (t : Nat) (ht : t<k*width bs) : signal n t=signal m t := by
  induction k generalizing n m t with
  | zero => omega
  | succ k ih =>
    obtain ⟨hn,tn⟩ := a
    obtain ⟨hm,tm⟩ := b
    by_cases early : t<width bs
    · exact window bs n m hn hm valid t early
    · let i := t-width bs
      have off : width bs+i=t := by dsimp only [i]; omega
      rw [Nat.succ_mul] at ht
      have equal := ih (after n bs) (after m bs) tn tm i (by omega)
      rwa [trace_shift n bs hn,trace_shift m bs hm,off] at equal

private theorem shorten (n : Nat) (bs : List Block) (k : Nat) (all : cycles n bs (k+1)) :
    cycles n bs k := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih => exact ⟨all.1,ih _ all.2⟩

/-- If k+1 repetitions occur, k complete cycle lengths fit within
log2(n) plus one cycle. Equivalently the entire run is at most
log2(n) plus two cycle lengths. -/
theorem repetition_bound (n k : Nat) (bs : List Block) (positive : 0<n) (nonempty : 0<width bs)
    (valid : ∀ v∈bs, 3≤v.1 ∧ v.1%2=1) (all : cycles n bs (k+1)) :
    k*width bs≤n.log2+width bs := by
  apply Classical.byContradiction
  intro bad
  let X := cells (fun _ => false) n
  have on : X 0 n.log2=true := Nat.testBit_log2 (Nat.ne_of_gt positive)
  have beyond (j : Nat) (hj : n.log2<j) : X 0 j=false :=
    Nat.testBit_lt_two_pow ((Nat.log2_lt (Nat.ne_of_gt positive)).mp hj)
  rcases W51.PairEcho.pair_defect (W51.ForcedPacked.physical (fun _ => false) n)
      n.log2 on beyond 0 (width bs) nonempty with nope|diff
  · obtain ⟨_,_,ne⟩ := nope; exact ne rfl
  · obtain ⟨i,le,ne⟩ := diff
    have same := repeated_window bs k n (after n bs) (shorten n bs k all) all.2 valid i (by omega)
    rw [trace_shift n bs all.1] at same
    exact ne (by simpa only [Nat.zero_add] using same)

theorem finite_exclusion (n : Nat) (bs : List Block) (positive : 0<n) (nonempty : 0<width bs)
    (valid : ∀ v∈bs, 3≤v.1 ∧ v.1%2=1) : ∃ k, ¬cycles n bs k := by
  let k := n.log2+width bs+1
  refine ⟨k+1,fun all => ?_⟩
  have bounded := repetition_bound n k bs positive nonempty valid all
  have le : k≤k*width bs := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤width bs by omega)
  dsimp only [k] at bounded le
  omega

#print axioms trace_shift
#print axioms repeated_window
#print axioms repetition_bound
#print axioms finite_exclusion
end W51.WallCycleDeadline
