module
prelude
public import CubicHoles
public import CrossingSharedValues
public import SlowMinorantCubic

@[expose] public section
namespace Erdos41.IntegerRegularWindow
open CrossingBoxes CrossingHorizon CrossingWindow CrossingSharedValues CubicWindowPacking CubicHoles

def accuracy (L : Nat) := 343*(4^L)^3
def cost (B : Nat) := 147*B^3+1

theorem positive (L : Nat) : 0<accuracy L :=
  Nat.mul_pos (by decide : 0<343) (Nat.pow_pos (Nat.pow_pos (by decide : 0<4)))

theorem horizon {f : Nat → Nat} {B q N m : Nat} (bp : 0<B) (qp : 0<q) (late : N≤m)
    (regular : ∀k,N≤k → (B*k)^3≤f k ∧ q*(f k-(B*k)^3)≤k^3) :
    2*f (3*m)≤f (6*m) := by
  have top := regular (3*m) (by omega)
  have lo := (regular (6*m) (by omega)).1
  have positive := Nat.le_mul_of_pos_left (f (3*m)-(B*(3*m))^3) qp
  have crude := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (3*m) bp) 3
  have relation : (B*(6*m))^3=8*(B*(3*m))^3 := by grind only
  rw [relation] at lo
  omega

theorem bounded_error {f : Nat → Nat} {B N L b k : Nat} (late : N≤k) (top : k≤7*(b*4^L))
    (regular : ∀n,N≤n → (B*n)^3≤f n ∧ accuracy L*(f n-(B*n)^3)≤n^3) :
    f k≤(B*k)^3+b^3 := by
  have h := (regular k late).2
  have holder := Nat.pow_le_pow_left top 3
  have eq : (7*(b*4^L))^3=accuracy L*b^3 := by dsimp only [accuracy]; grind only
  rw [eq] at holder
  have e := Nat.le_of_mul_le_mul_left (Nat.le_trans h holder) (positive L)
  omega

theorem polynomial_span (B c s m r : Nat) (cp : 0<c) (top : c+s≤7*m) (sr : s<r) :
    (B*(c+s))^3≤(B*(c-1))^3+(147*B^3)*(m*m*r) := by
  have add : B*(c-1)+B*(s+1)=B*(c+s) := by
    rw [←Nat.mul_add]
    exact congrArg (fun w => B*w) (show c-1+(s+1)=c+s by omega)
  have poly := cube_step (B*(c-1)) (B*(s+1))
  rw [add] at poly
  have sq := Nat.pow_le_pow_left (Nat.mul_le_mul_left B top) 2
  have len := Nat.mul_le_mul_left B (show s+1≤r by omega)
  have scale := Nat.mul_le_mul (Nat.mul_le_mul_left 3 sq) len
  have match_ : 3*(B*(7*m))^2*(B*r)=(147*B^3)*(m*m*r) := by grind only
  rw [match_] at scale
  omega

theorem row_window {f : Nat → Nat} {B N L b m r : Nat} (inc : Increasing f) (bp : 0<B)
    (regular : ∀n,N≤n → (B*n)^3≤f n ∧ accuracy L*(f n-(B*n)^3)≤n^3)
    (late : N≤m) (mp : 0<m) (mr : r≤m) (range : m≤b*4^L) (constant : m*m*r=b^3)
    {t : Triple} (ht : t∈box m r) :
    (record f m t).valid (fun x => ∃i,f i=x) ∧
      -((cost B*b^3:Nat):Int)≤(record f m t).signedValue ∧ (record f m t).signedValue≤((cost B*b^3:Nat):Int) := by
  obtain ⟨u,v,s⟩ := t
  obtain ⟨um,vm,sr⟩ := mem_box.mp ht
  let i := m+u
  let j := 2*m+v
  let S := f i+f j
  let c := crossing f S
  obtain ⟨ij,jc,cap,prev,hit⟩ := frame inc mp um vm (horizon bp (positive L) late regular)
  change i<j at ij
  change j<c at jc
  change c≤6*m at cap
  change f (c-1)<S at prev
  change S≤f c at hit
  have late_c : N≤c-1 := by dsimp only [j] at jc; omega
  have localTop : c+s≤7*m := by omega
  have globalTop := Nat.le_trans localTop (Nat.mul_le_mul_left 7 range)
  have whole := bounded_error (f:=f) (B:=B) (N:=N) (by omega : N≤c+s) globalTop regular
  have lead := (regular (c-1) late_c).1
  have poly := polynomial_span B c s m r (by omega) localTop sr
  rw [constant] at poly
  have nonpos := Nat.le_trans hit (mono inc (Nat.le_add_right c s))
  have expand : cost B*b^3=(147*B^3)*b^3+b^3 := by dsimp [cost]; rw [Nat.add_mul,Nat.one_mul]
  have span : f (c+s)≤S+cost B*b^3 := by rw [expand]; omega
  constructor
  · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ ij,inc _ _ (show j<c+s by omega)⟩
  · change -((cost B*b^3:Nat):Int)≤(f i:Int)+f j-f (c+s) ∧
      (f i:Int)+f j-f (c+s)≤((cost B*b^3:Nat):Int)
    dsimp only [S] at span nonpos
    omega

end Erdos41.IntegerRegularWindow
#print axioms Erdos41.IntegerRegularWindow.row_window
#print axioms Erdos41.IntegerRegularWindow.polynomial_span
