prelude
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

namespace Rule30PulseFringe

/-- The westward Rule 30 reconstruction of a temporal discrepancy word. Bits encode successive lags. -/
def west (odd : Bool) (e c : Nat) : Nat :=
  let a := c <<< 1
  let b := e <<< 2
  if odd then c ^^^ (a ^^^ (a &&& b)) else c ^^^ (b ^^^ (a &&& b))

def four (e c : Nat) : Nat × Nat :=
  let u := west false e c
  let v := west true c u
  let w := west false u v
  (w, west true v w)

def words : Nat → Nat × Nat
  | 0 => (3,1)
  | j+1 => let p := words j; (p.2, west (decide (j%2=1)) p.1 p.2)

/-- Two three-bit leading patterns have leading bit one; the current second bit
is the disjunction of the previous second and third bits. -/
def good (e c : Nat) : Bool :=
  decide (4 ≤ e ∧ e < 8 ∧ 4 ≤ c ∧ c < 8) &&
  (c.testBit 1 == (e.testBit 1 || e.testBit 0))

theorem initial : words 16 = (611,545) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem frontier_table : ∀ e c : Fin 32, good (e.val >>> 2) (c.val >>> 2) = true →
    good ((four e.val c.val).1 >>> 5) ((four e.val c.val).2 >>> 5) = true := by
  decide +kernel

private def Above (k lo x y : Nat) : Prop :=
  ∀ i, lo ≤ i → x.testBit (k+i) = y.testBit i

private theorem top (k x : Nat) : Above k 0 x (x >>> k) := by
  intro i _
  simp [Nat.testBit_shiftRight, Nat.add_comm]

private theorem local_congruence (odd : Bool) (k a b u e c s t : Nat)
    (he : Above k a e s) (hc : Above k b c t) (xe : a+2 ≤ u) (xc : b+1 ≤ u) :
    Above k u (west odd e c) (west odd s t) := by
  intro i hi
  have ei := he (i-2) (by omega)
  have c0 := hc i (by omega)
  have c1 := hc (i-1) (by omega)
  have ii : 2 ≤ i := by omega
  have ik : 2 ≤ k+i := by omega
  have ii1 : 1 ≤ i := by omega
  have ik1 : 1 ≤ k+i := by omega
  have sub1 : k+i-1 = k+(i-1) := by omega
  have sub2 : k+i-2 = k+(i-2) := by omega
  cases odd <;> simp [west,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,ii,ik,ii1,ik1,sub1,sub2,ei,c0,c1]

private theorem shift_congruence {k lo x y : Nat} (agree : Above k lo x y) :
    x >>> (k+lo) = y >>> lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := agree (lo+i) (by omega)
  simpa [Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem four_congruence (k e c : Nat) :
    (four e c).1 >>> (k+5) = (four (e >>> k) (c >>> k)).1 >>> 5 ∧
    (four e c).2 >>> (k+5) = (four (e >>> k) (c >>> k)).2 >>> 5 := by
  have h1 := local_congruence false k 0 0 2 _ _ _ _ (top k e) (top k c) (by decide) (by decide)
  have h2 := local_congruence true k 0 2 3 _ _ _ _ (top k c) h1 (by decide) (by decide)
  have h3 := local_congruence false k 2 3 4 _ _ _ _ h1 h2 (by decide) (by decide)
  have h4 := local_congruence true k 3 4 5 _ _ _ _ h2 h3 (by decide) (by decide)
  refine ⟨?_,shift_congruence h4⟩
  apply shift_congruence
  intro i hi
  exact h3 i (by omega)

private theorem second_cut (k lo x : Nat) : x >>> (k+lo) = (x >>> k) >>> lo := by
  apply shift_congruence
  intro i _
  exact top k x i (Nat.zero_le i)

theorem propagate (e c k : Nat) (h : good (e >>> (k+2)) (c >>> (k+2)) = true) :
    good ((four e c).1 >>> (k+5)) ((four e c).2 >>> (k+5)) = true := by
  rw [second_cut k 2 e, second_cut k 2 c] at h
  have bounds : 4 ≤ (e >>> k) >>> 2 ∧ (e >>> k) >>> 2 < 8 ∧
      4 ≤ (c >>> k) >>> 2 ∧ (c >>> k) >>> 2 < 8 := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true.mp h).1
  have cap (x : Nat) (hx : x >>> 2 < 8) : x < 32 := by
    rw [Nat.shiftRight_eq_div_pow] at hx
    change x/4 < 8 at hx
    omega
  have cert := frontier_table ⟨_, cap _ bounds.2.1⟩ ⟨_, cap _ bounds.2.2.2⟩ h
  obtain ⟨a,b⟩ := four_congruence k e c
  rw [a,b]
  exact cert

/-- The block starts from the 15th and 16th reconstructed words. -/
def blocks : Nat → Nat × Nat
  | 0 => words 16
  | m+1 => four (blocks m).1 (blocks m).2

theorem fringe_for_all_blocks (m : Nat) :
    good ((blocks m).1 >>> (7+3*m)) ((blocks m).2 >>> (7+3*m)) = true := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have h : good ((blocks m).1 >>> ((5+3*m)+2)) ((blocks m).2 >>> ((5+3*m)+2)) = true := by
      simpa only [show (5+3*m)+2=7+3*m by omega] using ih
    have next := propagate (blocks m).1 (blocks m).2 (5+3*m) h
    simpa only [blocks,show 7+3*(m+1)=(5+3*m)+5 by omega] using next

end Rule30PulseFringe
#print axioms Rule30PulseFringe.initial
#print axioms Rule30PulseFringe.frontier_table
#print axioms Rule30PulseFringe.four_congruence
#print axioms Rule30PulseFringe.propagate
#print axioms Rule30PulseFringe.fringe_for_all_blocks
