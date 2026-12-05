module
prelude
public import CrossingBoxes
public import Init

@[expose] public section
namespace Erdos41.CrossingScaleGeometry

def base (L M : Nat) := 16^L*M
def width (L M j : Nat) := base L M*4^j
def offsets (L j : Nat) := 16^(L-j)
def volume (L M : Nat) := (base L M*base L M)*16^L

theorem base_pos {L M : Nat} (mp : 0<M) : 0<base L M :=
  Nat.mul_pos (Nat.pow_pos (by decide : 0<16)) mp

theorem lower_base (L M : Nat) : M≤base L M :=
  Nat.le_mul_of_pos_left M (Nat.pow_pos (by decide : 0<16))

theorem width_bounds (L M j : Nat) (le : j≤L) :
    base L M≤width L M j ∧ width L M j≤base L M*4^L := by
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<4)),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)⟩

theorem positive {L M : Nat} (mp : 0<M) (j : Nat) : 0<width L M j :=
  Nat.mul_pos (base_pos mp) (Nat.pow_pos (by decide : 0<4))

theorem cap {L M : Nat} (mp : 0<M) (j : Nat) : offsets L j≤width L M j := by
  have a : 16^(L-j)≤16^L := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 16^L≤base L M := Nat.le_mul_of_pos_right _ mp
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<4))))

theorem count (L M j : Nat) (lt : j<L) : width L M j*width L M j*offsets L j=volume L M := by
  have pair : 4^j*4^j=16^j := by rw [←Nat.mul_pow]
  have ex : j+(L-j)=L := by omega
  calc
    _=(base L M*base L M)*((4^j*4^j)*16^(L-j)) := by dsimp [width,offsets]; ac_rfl
    _=_ := by rw [pair,←Nat.pow_add 16 j (L-j),ex]; rfl

theorem separate (L M i j : Nat) (lt : i<j) : 2*width L M i≤width L M j := by
  have b : 4^(i+1)≤4^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at b
  have c := Nat.mul_le_mul_left (base L M) b
  rw [←Nat.mul_assoc] at c
  change 2*(base L M*4^i)≤base L M*4^j
  omega

theorem volume_pos {L M : Nat} (mp : 0<M) : 0<volume L M :=
  Nat.mul_pos (Nat.mul_pos (base_pos mp) (base_pos mp)) (Nat.pow_pos (by decide : 0<16))

end Erdos41.CrossingScaleGeometry
#print axioms Erdos41.CrossingScaleGeometry.count
#print axioms Erdos41.CrossingScaleGeometry.width_bounds
