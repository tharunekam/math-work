import W51ForcedRunResidue

/-! Give the full finite western row immediately after a witness-free
black run, using only the unconstrained part of its starting row. -/
namespace W51.ForcedRunJump

open W51.ForcedPacked W51.ForcedRunClock W51.ForcedRunResidue W51.InitialValuation

def edgeBit (d : Nat) : Nat := if d%2=0 then 1 else 0

def lift (d q : Nat) := 2^(d+1)*q+base d

def high (d q : Nat) := q ^^^ ((2*q+edgeBit d) ||| (4*q+3*edgeBit d))

def burst : Nat → Nat → Nat
  | 0,q => high 0 q
  | d+1,q => burst d (high (d+1) q)

private theorem tops (d : Nat) :
    base d/2^d=edgeBit d ∧ (2*base d+1)/2^d=3*edgeBit d := by
  have rel := base_value d
  have pos := Nat.two_pow_pos d
  by_cases even : d%2=0
  · rw [factor,if_pos even] at rel
    rw [edgeBit,if_pos even]
    constructor <;> apply Nat.div_eq_of_lt_le <;> omega
  · rw [factor,if_neg even] at rel
    rw [edgeBit,if_neg even]
    constructor <;> apply Nat.div_eq_of_lt_le <;> omega

theorem quotient (d q : Nat) : tick true (lift d q)/2^d=high d q := by
  have first : lift d q/2^(d+1)=q := by
    rw [lift,Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (base_lt d),Nat.zero_add]
  have form : lift d q=base d+2^d*(2*q) := by
    rw [lift,Nat.pow_succ,Nat.mul_assoc,Nat.add_comm]
  have twice : 2*lift d q+1=(2*base d+1)+2^d*(4*q) := by
    rw [form,Nat.mul_add,Nat.mul_left_comm 2 (2^d),show 2*(2*q)=4*q by omega]
    omega
  have a : lift d q/2^d=2*q+edgeBit d := by
    rw [form,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),(tops d).1,Nat.add_comm]
  have b : (2*lift d q+1)/2^d=4*q+3*edgeBit d := by
    rw [twice,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),(tops d).2,Nat.add_comm]
  change (((lift d q >>> 1) ^^^ (lift d q ||| (2*lift d q+1))) / 2^d)=_
  rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,Nat.shiftRight_or_distrib,
    ←Nat.shiftRight_add,show 1+d=d+1 by omega]
  simp only [Nat.shiftRight_eq_div_pow,first,a,b,high]

private theorem restart (n j : Nat) :
    rows (fun _ => true) n (j+1)=rows (fun _ => true) (tick true n) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (tick true) ih

private theorem order_after (n d : Nat) (ord : Exact (3*n+2) (d+1)) :
    Exact (3*tick true n+2) d := by
  have eq (j : Nat) : cells (fun _ => true) (tick true n) j 0=cells (fun _ => true) n (j+1) 0 :=
    congrArg (fun m : Nat => m.testBit 0) (restart n j).symm
  have observations := first_change false n (d+1) ord.1 ord.2
  refine ⟨(monochrome_iff false (tick true n) d).mp ?_,?_⟩
  · intro j inside
    rw [eq]
    exact observations.1 (j+1) (by omega)
  · intro more
    have clash := (monochrome_iff false (tick true n) (d+1)).mpr more d (by omega)
    apply observations.2
    exact (eq d).symm.trans clash

theorem step (d q : Nat) : tick true (lift (d+1) q)=lift d (high (d+1) q) := by
  let n := lift (d+1) q
  have past : n%2^(d+1+1)=base (d+1) := by
    dsimp only [n,lift]
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (base_lt _)]
  have low := (exact_residue (tick true n) d).mp (order_after n d ((exact_residue n (d+1)).mpr past))
  have split := Nat.div_add_mod (tick true n) (2^(d+1))
  rw [low,show tick true n/2^(d+1)=high (d+1) q from quotient (d+1) q] at split
  exact split.symm

/-- The whole run can be traversed with d+1 operations on the
unconstrained high bits; the process never needs to rebuild its known
alternating low bits. -/
theorem run_state (d q : Nat) :
    rows (fun _ => true) (lift d q) (d+1)=burst d q := by
  induction d generalizing q with
  | zero =>
    change tick true (lift 0 q)=high 0 q
    have eq := quotient 0 q
    rwa [Nat.pow_zero,Nat.div_one] at eq
  | succ d ih =>
    calc
      _ = rows (fun _ => true) (tick true (lift (d+1) q)) (d+1) := restart _ (d+1)
      _ = rows (fun _ => true) (lift d (high (d+1) q)) (d+1) := by rw [step]
      _ = _ := ih (high (d+1) q)

theorem driven_state (w : Nat → Bool) (seed A d q : Nat) (shape : Run w A d)
    (start : rows w seed A=lift d q) : rows w seed (A+(d+1))=burst d q := by
  rw [follows_black w seed A (d+1) (fun j hj => shape.1 j (by omega)),start,run_state]

private theorem low_shift (x y j s b : Nat) (pos : 0<s) (small : b<2^s)
    (before : ∀ i, i<j → x.testBit i=y.testBit i) :
    (2^s*x+b).testBit j=(2^s*y+b).testBit j := by
  rw [Nat.testBit_two_pow_mul_add x small,Nat.testBit_two_pow_mul_add y small]
  split
  · rfl
  · exact before _ (by omega)

private theorem gate (d x y j : Nat) (before : ∀ i, i<j → x.testBit i=y.testBit i) :
    ((2*x+edgeBit d) ||| (4*x+3*edgeBit d)).testBit j=
      ((2*y+edgeBit d) ||| (4*y+3*edgeBit d)).testBit j := by
  have top : edgeBit d≤1 := by unfold edgeBit; split <;> decide
  have a := low_shift x y j 1 (edgeBit d) (by decide) (by change edgeBit d<2; omega) before
  have b := low_shift x y j 2 (3*edgeBit d) (by decide) (by change 3*edgeBit d<4; omega) before
  rw [Nat.testBit_or,Nat.testBit_or,a,b]

/-- A black-run jump preserves the position of the first different
unconstrained input bit at every depth. -/
theorem first_high (d x y j : Nat)
    (first : W51.ForcedHalf.First (fun i => x.testBit i) (fun i => y.testBit i) j) :
    W51.ForcedHalf.First (fun i => (high d x).testBit i) (fun i => (high d y).testBit i) j := by
  constructor
  · intro i inside
    have equal := gate d x y i (fun k hk => first.1 k (by omega))
    simp only [high,Nat.testBit_xor,equal,first.1 i inside]
  · have equal := gate d x y j first.1
    simp only [high,Nat.testBit_xor,equal]
    intro joined
    apply first.2
    cases a : x.testBit j <;> cases b : y.testBit j <;>
      cases e : ((2*y+edgeBit d) ||| (4*y+3*edgeBit d)).testBit j <;> simp_all

theorem first_burst (d x y j : Nat)
    (first : W51.ForcedHalf.First (fun i => x.testBit i) (fun i => y.testBit i) j) :
    W51.ForcedHalf.First (fun i => (burst d x).testBit i) (fun i => (burst d y).testBit i) j := by
  induction d generalizing x y with
  | zero => exact first_high 0 x y j first
  | succ d ih => exact ih _ _ (first_high (d+1) x y j first)

#print axioms quotient
#print axioms step
#print axioms run_state
#print axioms driven_state
#print axioms first_high
#print axioms first_burst
end W51.ForcedRunJump
