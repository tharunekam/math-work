import Init
import PrefixSemantics

/-! Bitwise intersections verify all original arithmetic progressions of a fixed difference simultaneously. -/
namespace Green17BitWitness

def meet (mask d : Nat) : Nat → Nat
  | 0 => mask
  | k+1 => meet mask d k &&& (mask >>> ((k+1)*d))

def cleared (mask length limit : Nat) : Bool :=
  (List.range limit).all fun j => decide (meet mask (j+1) length=0)

def cover (red blue n : Nat) : Bool :=
  (List.range n).all fun i => red.testBit i || blue.testBit i

theorem bit_of_row (mask a d k : Nat) (row : ∀ j : Nat, j≤k → mask.testBit (a+j*d)=true) :
    (meet mask d k).testBit a=true := by
  induction k with
  | zero => simpa only [meet,Nat.zero_mul,Nat.add_zero] using row 0 (by omega)
  | succ k ih =>
    rw [meet,Nat.testBit_and,Nat.testBit_shiftRight]
    have first := ih (fun j hj => row j (by omega))
    have last := row (k+1) (by omega)
    simp only [first,Nat.add_comm ((k+1)*d) a,last,Bool.true_and]

theorem excludes (mask k limit a d : Nat) (ok : cleared mask k limit=true)
    (pos : 0<d) (fits : d≤limit) (row : ∀ j : Nat, j≤k → mask.testBit (a+j*d)=true) : False := by
  have h := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
  have e : meet mask d k=0 := by
    rw [show d-1+1=d by omega] at h
    exact of_decide_eq_true h
  have hbit := bit_of_row mask a d k row
  rw [e,Nat.zero_testBit] at hbit
  contradiction

theorem free (mask n : Nat) (ok : cleared mask 2 (n/2)=true) (a d : Nat)
    (dp : 0<d) (fit : a+2*d<n)
    (x : mask.testBit a=true) (y : mask.testBit (a+d)=true) (z : mask.testBit (a+2*d)=true) : False := by
  apply excludes mask 2 (n/2) a d ok dp (by omega)
  intro j lim
  have choose : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases choose with e|e|e <;> subst j
  · simpa only [Nat.zero_mul,Nat.add_zero] using x
  · simpa only [Nat.one_mul] using y
  · exact z

theorem hit (red blue n : Nat) (covers : cover red blue n=true) (ok : cleared blue 16 (n/16)=true)
    (a d : Nat) (dp : 0<d) (fit : a+16*d<n) :
    ∃ j : Nat, j<17 ∧ red.testBit (a+j*d)=true := by
  by_cases existsRed : ∃ j : Nat, j<17 ∧ red.testBit (a+j*d)=true
  · exact existsRed
  apply False.elim
  apply excludes blue 16 (n/16) a d ok dp (by omega)
  intro j lim
  have rowBound := Nat.mul_le_mul_right d lim
  have bit := List.all_eq_true.mp covers (a+j*d) (List.mem_range.mpr (by omega))
  cases e : red.testBit (a+j*d) with
  | false => simpa [e] using bit
  | true => exact False.elim (existsRed ⟨j,by omega,e⟩)

#print axioms free
#print axioms hit
end Green17BitWitness
