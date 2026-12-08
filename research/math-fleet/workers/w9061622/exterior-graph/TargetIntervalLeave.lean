module
public import RegularLeaveOrder
@[expose] public section
namespace Erdos552.RawSquareHost
open ExteriorGraph

/-- In the precise two-square interval of the registered missing-regular-host
problem, the leave of a C4-free regular candidate has degree linear in k. -/
theorem target_interval_leave {n k c : Nat} (G : Graph n) (regular : ∀ v, degree G v=k)
    (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2) (u : Fin n) :
    (2*c+3)*k+(c+1)^2 ≤ finiteSum (leave G u)+1 ∧
    finiteSum (leave G u)+2 ≤ (2*c+7)*k+(c+3)^2 := by
  have row := regular_leave_count G regular u
  have bot : (k+c+1)^2+k=k*k+(2*c+3)*k+(c+1)^2 := by grind only
  have top : (k+c+3)^2+k=k*k+(2*c+7)*k+(c+3)^2 := by grind only
  omega

/-- In particular, for k≥1 there is no entire four-cycle component in
the leave in this interval, regardless of the parity of the host degree. -/
theorem no_whole_square_at_target_order {n k c : Nat} (G : Graph n) (regular : ∀ v, degree G v=k)
    (positive : 0<k) (lo : (k+c+1)^2≤n) (S : Square G) : False := by
  have order := regular_square_order G regular S
  have s : (k+1)^2≤(k+c+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have id : (k+1)^2+k=k*k+3*k+1 := by grind only
  omega

#print axioms target_interval_leave
#print axioms no_whole_square_at_target_order
end Erdos552.RawSquareHost
