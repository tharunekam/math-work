prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

namespace Rule30Packed

/-- Outside the nonnegative indices the packed row is extended by a white cell. -/
def read (row : Nat) (position : Int) : Bool :=
  if 0≤position then row.testBit position.toNat else false

def next (row : Nat) : Nat := (row <<< 2) ^^^ ((row <<< 1) ||| row)

def packed : Nat → Nat
  | 0 => 1
  | n+1 => next (packed n)

theorem read_shift (x q : Nat) (z : Int) : read (x <<< q) z = read x (z-(q:Int)) := by
  by_cases hz : 0≤z
  · by_cases hq : (q:Int)≤z
    · have nn : 0≤z-(q:Int) := by omega
      have qn : q≤z.toNat := by omega
      have index : z.toNat-q=(z-(q:Int)).toNat := by omega
      unfold read
      rw [if_pos hz,if_pos nn,Nat.testBit_shiftLeft]
      simp [qn,index]
    · have nn : ¬0≤z-(q:Int) := by omega
      have qn : ¬q≤z.toNat := by omega
      unfold read
      rw [if_pos hz,if_neg nn,Nat.testBit_shiftLeft]
      simp [qn]
  · have nn : ¬0≤z-(q:Int) := by omega
    unfold read
    rw [if_neg hz,if_neg nn]

private theorem read_xor (x y : Nat) (z : Int) :
    read (x ^^^ y) z = (read x z ^^ read y z) := by
  by_cases hz : 0≤z <;> simp [read,hz,Nat.testBit_xor]

private theorem read_or (x y : Nat) (z : Int) :
    read (x ||| y) z = (read x z || read y z) := by
  by_cases hz : 0≤z <;> simp [read,hz,Nat.testBit_or]

theorem read_next (x : Nat) (z : Int) :
    read (next x) z = (read x (z-2) ^^ (read x (z-1) || read x z)) := by
  unfold next
  rw [read_xor,read_or,read_shift,read_shift]
  rfl

theorem read_singleton (z : Int) : read 1 z = decide (z=0) := by
  by_cases hz : 0≤z
  · by_cases eq : z=0
    · subst z; decide
    · have ne : z.toNat≠0 := by omega
      have off : (1:Nat).testBit z.toNat=false := by
        cases h : (1:Nat).testBit z.toNat with
        | false => rfl
        | true => exact False.elim (ne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
      simp [read,hz,eq,off]
  · have ne : z≠0 := by omega
    simp [read,hz,ne]

/-- Bit i+t of the packed row at step t agrees at every integer site with the
single-seed Rule 30 recurrence. Both expanding boundaries are included. -/
theorem orbit_correct (state : Nat → Int → Bool)
    (seed : ∀ i, state 0 i=decide (i=0))
    (step : ∀ t i, state (t+1) i=(state t (i-1) ^^ (state t i || state t (i+1))))
    (t : Nat) (i : Int) : read (packed t) (i+(t:Int))=state t i := by
  induction t generalizing i with
  | zero => simpa [packed,read_singleton] using (seed i).symm
  | succ t ih =>
    rw [packed,read_next,step]
    have l : i+((t+1:Nat):Int)-2=(i-1)+(t:Int) := by omega
    have m : i+((t+1:Nat):Int)-1=i+(t:Int) := by omega
    have r : i+((t+1:Nat):Int)=(i+1)+(t:Int) := by omega
    rw [l,m,r,ih,ih,ih]

end Rule30Packed

#print axioms Rule30Packed.read_shift
#print axioms Rule30Packed.read_next
#print axioms Rule30Packed.read_singleton
#print axioms Rule30Packed.orbit_correct
