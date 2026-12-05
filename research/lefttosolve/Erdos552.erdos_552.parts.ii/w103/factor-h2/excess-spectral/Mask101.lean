import Std

/-! A linear combination of the ternary Frobenius dilates of the 22-step
cycle at order 101 recovers its one-step mask, coefficient by coefficient. -/
namespace Ramsey552.Mask101

def coeffs : List Nat := [0, 2, 2, 2, 0, 0, 2, 1, 2, 1, 0, 1, 1, 2, 0, 1, 2, 1, 1, 1, 1, 0, 0, 2, 0, 0, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 0, 2, 0, 0, 1, 1, 1]

def inside (t : Nat) : Nat :=
  if 1≤t ∧ t≤22 ∨ 79≤t ∧ t≤100 then 1 else 0

/-- The initial inverse scale is one; multiplying it by 34 modulo 101
corresponds to tripling the step labels in the mask. -/
def weighted (t inv : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => c*inside (t*inv%101)+weighted t (34*inv%101) cs

def recovered (z : Nat) : Bool :=
  weighted z 1 coeffs % 3 == (if z=1 ∨ z=100 then 1 else 0)

private theorem all_true : (List.range 101).all recovered=true := by
  set_option maxRecDepth 4096 in decide

theorem mask (z : Nat) (bound : z<101) :
    weighted z 1 coeffs % 3 = (if z=1 ∨ z=100 then 1 else 0) :=
  beq_iff_eq.mp (List.all_eq_true.mp all_true z (List.mem_range.mpr bound))

theorem inverse_three : 3*34%101=1 := by decide

#print axioms mask
end Ramsey552.Mask101
