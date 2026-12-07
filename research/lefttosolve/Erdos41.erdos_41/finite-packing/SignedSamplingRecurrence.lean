module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Int.Pow
public import Init.Data.List.Basic
public import Init.Omega

@[expose] public section
namespace Erdos41.SignedSamplingRecurrence

def sign : Bool → Int | false => -1 | true => 1

def bias : List Bool → Int | [] => 0 | x::xs => sign x + bias xs

/-- Ordered products of r distinct coordinate choices. If the new index is
used it occupies one of r possible positions. -/
def products : List Bool → Nat → Int
  | [],0 => 1
  | [],_+1 => 0
  | _::_,0 => 1
  | x::xs,r+1 => products xs (r+1)+(r+1:Int)*sign x*products xs r

private theorem zero (xs : List Bool) : products xs 0=1 := by cases xs <;> rfl

private theorem one (xs : List Bool) : products xs 1=bias xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [products,zero,ih,bias,Int.add_comm]

private theorem algebra (p l k a b c : Int) (s : Int) (sq : s*s=1)
    (next : c=p*b-(k+1)*(l-k)*a) :
    p*c-(k+2)*(l-(k+1))*b+(k+3)*s*c =
      (s+p)*(c+(k+2)*s*b)-(k+2)*((l+1)-(k+1))*(b+(k+1)*s*a) := by
  subst c
  grind

/-- The exact second-order Newton recurrence for a signed Boolean sample
without replacement. It holds even after its sample degree exceeds the
population size. -/
theorem recurrence (xs : List Bool) (r : Nat) :
    products xs (r+2)=bias xs*products xs (r+1)-(r+1:Int)*((xs.length:Int)-(r:Int))*products xs r := by
  induction xs generalizing r with
  | nil => cases r <;> simp [products,bias]
  | cons x xs ih =>
    have sq : sign x*sign x=1 := by cases x <;> decide
    cases r with
    | zero =>
      have old := ih 0
      simp only [Nat.reduceAdd,Int.ofNat_zero,zero,one,Int.zero_add,Int.sub_zero,Int.one_mul,Int.mul_one] at old
      change products xs 2+(2:Int)*sign x*products xs 1 =
        (sign x+bias xs)*(products xs 1+(1:Int)*sign x*products xs 0)-
          (1:Int)*(((xs.length+1:Nat):Int)-(0:Int))*1
      rw [old,one,zero,Int.natCast_add,Int.natCast_one]
      grind
    | succ k =>
      have old := ih (k+1)
      have prior := ih k
      change products xs (k+3)+(((k+1:Nat):Int)+2)*sign x*products xs (k+2)=_
      rw [old]
      simp only [products,bias,List.length_cons,Int.natCast_add,Int.natCast_one]
      exact algebra (bias xs) xs.length k (products xs k) (products xs (k+1)) (products xs (k+2))
        (sign x) sq prior

end Erdos41.SignedSamplingRecurrence
#print axioms Erdos41.SignedSamplingRecurrence.recurrence
