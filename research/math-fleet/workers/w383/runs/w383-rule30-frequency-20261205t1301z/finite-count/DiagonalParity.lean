prelude
import Init.Omega
import Init.Data.Bool

namespace Rule30Diagonal

abbrev Orbit := Nat → Int → Bool
def Step (s : Orbit) : Prop :=
  ∀ t i, s (t+1) i = (s t (i-1) ^^ (s t i || s t (i+1)))
def Seed (s : Orbit) : Prop := ∀ i, s 0 i = decide (i=0)

/-- Parity of the two-cell OR gates seen on a right-moving characteristic. -/
def gates (s : Orbit) (t : Nat) (i : Int) : Nat → Bool
  | 0 => false
  | k+1 => gates s t i k ^^ (s (t+k) (i+(k:Int)+1) || s (t+k) (i+(k:Int)+2))

theorem characteristic (s : Orbit) (h : Step s) (t : Nat) (i : Int) (k : Nat) :
    s (t+k) (i+(k:Int)) = (s t i ^^ gates s t i k) := by
  induction k with
  | zero => simp [gates]
  | succ k ih =>
    have a : i+((k+1:Nat):Int)-1 = i+(k:Int) := by omega
    have b : i+((k+1:Nat):Int) = i+(k:Int)+1 := by omega
    have c : i+((k+1:Nat):Int)+1 = i+(k:Int)+2 := by omega
    change s ((t+k)+1) _ = _
    rw [h,a,c,b,ih]
    simp [gates]

theorem white_left (s : Orbit) (initial : Seed s) (h : Step s) (t : Nat) :
    ∀ i, i < -(t:Int) → s t i = false := by
  induction t with
  | zero =>
    intro i hi
    rw [initial]
    have ne : i ≠ 0 := by omega
    simp [ne]
  | succ t ih =>
    intro i hi
    rw [h,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem black_edge (s : Orbit) (initial : Seed s) (h : Step s) (t : Nat) :
    s t (-(t:Int)) = true := by
  induction t with
  | zero => exact initial 0
  | succ t ih =>
    rw [h,white_left s initial h _ _ (by omega),white_left s initial h _ _ (by omega)]
    have e : -((t+1:Nat):Int)+1 = -(t:Int) := by omega
    rw [e,ih]
    rfl

/-- At even times the center is the complement of a parity of only k gates. -/
theorem center_even (s : Orbit) (initial : Seed s) (h : Step s) (k : Nat) :
    s (2*k) 0 = !gates s k (-(k:Int)) k := by
  have a := characteristic s h k (-(k:Int)) k
  rw [black_edge s initial h] at a
  have e : k+k=2*k := by omega
  have z : -(k:Int)+(k:Int)=0 := by omega
  simpa [e,z] using a

/-- At odd times k+1 gates determine the center, starting outside the bright edge. -/
theorem center_odd (s : Orbit) (initial : Seed s) (h : Step s) (k : Nat) :
    s (2*k+1) 0 = gates s k (-(k:Int)-1) (k+1) := by
  have a := characteristic s h k (-(k:Int)-1) (k+1)
  rw [white_left s initial h k _ (by omega)] at a
  have e : k+(k+1)=2*k+1 := by omega
  have z : -(k:Int)-1+((k+1:Nat):Int)=0 := by omega
  rw [e,z] at a
  simpa only [Bool.false_xor] using a

end Rule30Diagonal

#print axioms Rule30Diagonal.characteristic
#print axioms Rule30Diagonal.white_left
#print axioms Rule30Diagonal.black_edge
#print axioms Rule30Diagonal.center_even
#print axioms Rule30Diagonal.center_odd
