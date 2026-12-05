module
prelude
public import IntegerRegularWindow
public import CrossingScaleGeometry

@[expose] public section
namespace Erdos41.IntegerRegularObstruction
open CrossingBoxes CrossingHorizon CrossingSharedValues CrossingScaleGeometry SlowMinorantCubic
open IntegerRegularWindow

/-- An elementary signed-window proof of the regular case, expressed as
a purely integer cubic squeeze and independent of Mathlib's real analysis. -/
theorem no_regular (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) {B : Nat} (bp : 0<B) :
    ¬CubicRegular f B := by
  intro regular
  let L := 2*cost B+2
  obtain ⟨N,approx⟩ := regular (accuracy L)
  let M := N+1
  let b := base L M
  let m := width L M
  let r := fun j => M*offsets L j
  have mp : 0<M := Nat.succ_pos _
  have bpos : 0<b := base_pos mp
  have cap (j : Nat) : r j≤m j := by
    have powers : 16^(L-j)≤16^L := Nat.pow_le_pow_right (by decide) (by omega)
    have one := Nat.mul_le_mul_left M powers
    change M*16^(L-j)≤16^L*M*4^j
    exact Nat.le_trans one (by rw [Nat.mul_comm M (16^L)]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<4)))
  have same (j : Nat) (jl : j<L) : m j*m j*r j=b^3 := by
    have raw := count L M j jl
    calc
      _=M*(width L M j*width L M j*offsets L j) := by dsimp [m,r]; ac_rfl
      _=M*volume L M := by rw [raw]
      _=_ := by dsimp [volume,b,base]; grind only
  have band (j : Nat) (jl : j<L) (t : Triple) (ht : t∈box (m j) (r j)) :
      (CrossingWindow.record f (m j) t).valid (fun a => ∃i,f i=a) ∧
      -((cost B*b^3:Nat):Int)≤(CrossingWindow.record f (m j) t).signedValue ∧
        (CrossingWindow.record f (m j) t).signedValue≤((cost B*b^3:Nat):Int) := by
    have w := width_bounds L M j (Nat.le_of_lt jl)
    have nm : N≤m j := Nat.le_trans (show N≤M by dsimp [M]; omega)
      (Nat.le_trans (lower_base L M) w.1)
    exact row_window inc bp approx nm (positive (L:=L) mp j) (cap j) w.2 (same j jl) ht
  have budget := capacity (fun a => ∃i,f i=a) valid f inc L (b^3) (cost B*b^3) m r same
    (fun i j lt _ => separate L M i j lt) band
  have xp : 0<b^3 := Nat.pow_pos bpos
  change (2*cost B+2)*b^3≤2*(cost B*b^3)+1 at budget
  rw [Nat.add_mul,Nat.mul_assoc] at budget
  omega

end Erdos41.IntegerRegularObstruction
#print axioms Erdos41.IntegerRegularObstruction.no_regular
