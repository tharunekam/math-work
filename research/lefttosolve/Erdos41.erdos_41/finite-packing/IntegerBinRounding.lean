module

prelude
public import Init
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.IntegerBinRounding

def shrink (v : Nat) (f : Nat → Nat) (j : Nat) := f j/v

/-- Rescaled width of a rounded interval differs from its original
width by the difference of two integer remainders. -/
theorem width (R v x y : Nat) (pos : 0<v) (order : y≤x) (room : R*v≤x-y) :
    (R-1)*(x-y)≤(R*v)*(x/v-y/v) ∧ (R*v)*(x/v-y/v)≤(R+1)*(x-y) := by
  let w := x-y
  let e := v*(x/v-y/v)
  have eq : e=v*(x/v)-v*(y/v) := Nat.mul_sub _ _ _
  have xx := Nat.div_add_mod x v
  have yy := Nat.div_add_mod y v
  have rx := Nat.mod_lt x pos
  have ry := Nat.mod_lt y pos
  have quot := Nat.div_le_div_right (c:=v) order
  have products := Nat.mul_le_mul_left v quot
  have lo : w≤e+v := by unfold w; omega
  have hi : e≤w+v := by unfold w; omega
  have l := Nat.mul_le_mul_left R lo
  have h := Nat.mul_le_mul_left R hi
  rw [Nat.mul_add] at l h
  change R*v≤w at room
  have step : (R*v)*(x/v-y/v)=R*e := Nat.mul_assoc _ _ _
  change (R-1)*w≤(R*v)*(x/v-y/v) ∧ (R*v)*(x/v-y/v)≤(R+1)*w
  rw [step,Nat.sub_mul,Nat.add_mul,Nat.one_mul]
  omega

/-- Flooring both summands preserves a covered pair of physical bins. -/
theorem add_cap (v x y z : Nat) (pos : 0<v) (fit : x+y≤z) : x/v+y/v≤z/v := by
  apply (Nat.le_div_iff_mul_le pos).2
  have a := Nat.mul_div_le x v
  have b := Nat.mul_div_le y v
  calc
    (x/v+y/v)*v = v*(x/v)+v*(y/v) := by grind
    _ ≤ x+y := Nat.add_le_add a b
    _ ≤ z := fit

/-- Physical cubic caps survive separate flooring of ranks and values. -/
theorem cube_cap (v x : Nat) (pos : 0<v) : (x/v)^3≤x^3/v^3 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos pos)).2
  have h := Nat.pow_le_pow_left (Nat.mul_div_le x v) 3
  rw [Nat.mul_pow,Nat.mul_comm] at h
  exact h

/-- Easily computed integer envelopes for a nonnegative rounded total
bounded above or below after multiplication by a positive integer. -/
theorem rounded_upper (den num : Nat) (v : Int) (hp : 0<den)
    (scaled : (den:Int)*v≤(num:Int)) : v≤((num/den+1:Nat):Int) := by
  have id := Nat.div_add_mod num den
  have rem := Nat.mod_lt num hp
  have large : num<den*(num/den+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have c : (num:Int)<(den:Int)*((num/den+1:Nat):Int) := Int.ofNat_lt.mpr large
  by_cases h : v≤((num/den+1:Nat):Int)
  · exact h
  · have rev : ((num/den+1:Nat):Int)≤v := by omega
    have bad := Int.mul_le_mul_of_nonneg_left rev (Int.ofNat_zero_le den)
    omega

theorem rounded_lower (den num : Nat) (v : Int) (hp : 0<den)
    (scaled : (num:Int)≤(den:Int)*v) : ((num/den:Nat):Int)≤v := by
  have h := Nat.mul_div_le num den
  have cast : (den:Int)*((num/den:Nat):Int)≤(num:Int) := Int.ofNat_le.mpr h
  by_cases yes : ((num/den:Nat):Int)≤v
  · exact yes
  · have rev : v<((num/den:Nat):Int) := by omega
    have pos : (0:Int)<den := Int.ofNat_lt.mpr hp
    have opposite := Int.mul_lt_mul_of_pos_left rev pos
    omega

end Erdos41.IntegerBinRounding
#print axioms Erdos41.IntegerBinRounding.width
#print axioms Erdos41.IntegerBinRounding.add_cap
#print axioms Erdos41.IntegerBinRounding.cube_cap
#print axioms Erdos41.IntegerBinRounding.rounded_upper
#print axioms Erdos41.IntegerBinRounding.rounded_lower
