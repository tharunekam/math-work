module
prelude
public import Init.Data.Int.Basic
public import Init.Data.List.Basic

@[expose] public section
namespace Erdos41.BinaryEscapeSeparation

def score (x y z : Int) : Int := z * ((x-y)*(x-y))

def total (p : Int → Int → Int → Int) : Int :=
  p 0 0 0 + p 2 0 2 + p 0 2 2 + p 2 2 0

/-- Four equiprobable rows give zero distinct triple product and the
independent Gaussian value in each repeated two-one product. -/
theorem mixed :
    total (fun x _ z => x*x*z) = 8 ∧
    total (fun _ y z => y*y*z) = 8 ∧
    total (fun x y z => x*y*z) = 0 := by decide

/-- The signed cubic square has expectation 16/4 in the binary model.
The three independent proper Gaussian intensities give 2+2−2=2. -/
theorem separated : total score = 16 ∧ 4*(2+2-2 : Int) < total score := by decide

end Erdos41.BinaryEscapeSeparation
#print axioms Erdos41.BinaryEscapeSeparation.mixed
#print axioms Erdos41.BinaryEscapeSeparation.separated

