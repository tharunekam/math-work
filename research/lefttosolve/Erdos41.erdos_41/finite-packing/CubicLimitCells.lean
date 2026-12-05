module

prelude
public import Init
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.CubicLimitCells

private theorem first_cube (target bound : Nat) (hi : target≤bound^3) :
    ∃u,u≤bound ∧ target≤u^3 ∧ (u=0 ∨ (u-1)^3<target) := by
  induction bound with
  | zero => exact ⟨0,Nat.le_refl _,hi,Or.inl rfl⟩
  | succ bound ih =>
    by_cases h : target≤bound^3
    · obtain ⟨u,le,e,low⟩ := ih h
      exact ⟨u,by omega,e,low⟩
    · refine ⟨bound+1,Nat.le_refl _,hi,Or.inr ?_⟩
      simpa only [Nat.add_sub_cancel] using Nat.lt_of_not_ge h

private theorem cube_increment (x w : Nat) : (x+w)^3≤x^3+3*w*(x+w)^2 := by
  have id : (x+w)^3+3*x*w^2+2*w^3=x^3+3*w*(x+w)^2 := by grind
  omega

/-- A long subinterval with perfect-cube endpoints inside a uniform
integer value cell. This avoids any derivative estimate for a cube root. -/
theorem cube_cell (b r h B : Nat) (bp : 0<b) (Bp : 0<B) (hp : 0<h)
    (scale : b≤8*r^3) (span : h≤r*B) (room : 54*h*r^2≤B) :
    ∃u,0<u ∧ b*B^3≤u^3 ∧ (u+h)^3≤(b+1)*B^3 := by
  have cap : b*B^3≤(2*r*B)^3 := by
    calc
      _ ≤ (8*r^3)*B^3 := Nat.mul_le_mul_right _ scale
      _ = _ := by grind
  obtain ⟨u,upper,first,prev⟩ := first_cube (b*B^3) (2*r*B) cap
  have tp : 0<b*B^3 := Nat.mul_pos bp (Nat.pow_pos Bp)
  have up : 0<u := by
    by_cases z : u=0
    · subst u
      simp at first
      omega
    · omega
  have pr : (u-1)^3<b*B^3 := by rcases prev with z|z <;> omega
  have y : u+h≤3*r*B := by
    have id : 3*r*B=2*r*B+r*B := by grind
    omega
  have w : h+1≤2*h := by omega
  have sq := Nat.pow_le_pow_left y 2
  have pay : 3*(h+1)*(u+h)^2≤B^3 := by
    calc
      _ ≤ (3*(2*h))*(3*r*B)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 w) sq
      _ = (54*h*r^2)*B^2 := by grind
      _ ≤ B*B^2 := Nat.mul_le_mul_right _ room
      _ = _ := by grind
  have delta := cube_increment (u-1) (h+1)
  rw [show u-1+(h+1)=u+h by omega] at delta
  refine ⟨u,up,first,?_⟩
  calc
    _ ≤ (u-1)^3+3*(h+1)*(u+h)^2 := delta
    _ ≤ b*B^3+B^3 := Nat.add_le_add (Nat.le_of_lt pr) pay
    _ = _ := by grind

theorem shell_cube (L k b : Nat) (index : k<L) (bl : 0<b) (bh : b≤8*8^k) :
    ∃u,0<u ∧ b*(108*4^L)^3≤u^3 ∧ (u+4^(L-k))^3≤(b+1)*(108*4^L)^3 := by
  let r := 2^k
  let h := 4^(L-k)
  let B := 108*4^L
  have rp : 0<r := Nat.pow_pos (by decide)
  have hp : 0<h := Nat.pow_pos (by decide)
  have Bp : 0<B := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have r3 : r^3=8^k := by
    change (2^k)^3=(2^3)^k
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  have r2 : r^2=4^k := by
    change (2^k)^2=(2^2)^k
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  have split : h*r^2=4^L := by
    rw [r2]
    change 4^(L-k)*4^k=4^L
    rw [←Nat.pow_add,show L-k+k=L by omega]
  have room : 54*h*r^2≤B := by
    rw [Nat.mul_assoc,split]
    exact Nat.mul_le_mul_right _ (by decide : 54≤108)
  have hr : 1≤r^2 := Nat.succ_le_of_lt (Nat.pow_pos rp)
  have hb : h≤B := by
    have a := Nat.mul_le_mul_left h hr
    simp only [Nat.mul_one,split] at a
    have c := Nat.mul_le_mul_right (4^L) (by decide : 1≤108)
    simp only [Nat.one_mul] at c
    exact Nat.le_trans a c
  have span : h≤r*B := by
    have c := Nat.mul_le_mul_right B (Nat.succ_le_of_lt rp)
    exact Nat.le_trans hb (by simpa only [Nat.one_mul] using c)
  exact cube_cell b r h B bl Bp hp (by simpa only [r3] using bh) span room

theorem packet_size (L k : Nat) (hk : k≤L) (v : Nat) :
    (8^k)^2*(v*4^(L-k))^3=v^3*64^L := by
  have a : (8^k)^2=64^k := by
    change (8^k)^2=(8^2)^k
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  have b : (4^(L-k))^3=64^(L-k) := by
    change (4^(L-k))^3=(4^3)^(L-k)
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  rw [a,Nat.mul_pow,b]
  have id : 64^k*64^(L-k)=64^L := by rw [←Nat.pow_add,show k+(L-k)=L by omega]
  calc
    _ = v^3*(64^k*64^(L-k)) := by ac_rfl
    _ = _ := by rw [id]

end Erdos41.CubicLimitCells
#print axioms Erdos41.CubicLimitCells.cube_cell
#print axioms Erdos41.CubicLimitCells.shell_cube
#print axioms Erdos41.CubicLimitCells.packet_size
