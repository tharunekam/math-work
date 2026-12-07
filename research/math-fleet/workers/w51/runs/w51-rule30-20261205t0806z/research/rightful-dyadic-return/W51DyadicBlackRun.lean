module

public import W51RightfulRate

@[expose] public section
namespace W51.DyadicBlackRun
open W51.RightfulReturn (R R_zero R_step)

private theorem black_of_flip (x : Bool) (zero : (!x)=false) : x=true := by
  cases x <;> simp_all

private theorem black_of_xor (x : Bool) (zero : xor x true=false) : x=true := by
  cases x <;> simp_all

/-- In the actual singleton evolution, the row just before the dyadic return
has a solid run of at least 2n+1−s black cells at its right edge. -/
theorem solid (s n j : Nat) (positive : 1≤n) (bounded : n≤W51.RightfulRate.capacity s)
    (inside : j<2*n+1-s) : R (fun _ => false) j (2^n-1)=true := by
  let H := 2^n-1
  have pos : 0<2^n := Nat.two_pow_pos _
  have next : H+1=2^n := by dsimp [H]; omega
  have white (i : Nat) (hi : i+1<2*n+1-s) : R (fun _ => false) (i+1) (H+1)=false := by
    have back := W51.RightfulRate.adaptive (fun _ => false) s n positive bounded (i+1) hi 0
    rw [Nat.zero_add,←next] at back
    exact back
  induction j with
  | zero => exact R_zero _ _
  | succ j ih =>
    have old := ih (by omega)
    have off := white j inside
    cases j with
    | zero =>
      change (!(R (fun _ => false) 1 H))=false at off
      exact black_of_flip _ off
    | succ i =>
      rw [R_step (fun _ => false) i H,old,Bool.true_or] at off
      exact black_of_xor _ off

#print axioms solid
end W51.DyadicBlackRun
