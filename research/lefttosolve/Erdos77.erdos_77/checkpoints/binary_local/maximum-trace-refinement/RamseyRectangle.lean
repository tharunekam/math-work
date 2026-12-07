import RamseyMesoscopic

namespace Erdos77Rectangle

open SimpleGraph Erdos77Mesoscopic

theorem lower_one (a b : ℕ) : 1≤classicalRamsey (a+1) (b+1) :=
  (Erdos77Bounds.le_diagonalRamsey 1).trans (ramsey_mono (by omega) (by omega))

/-- The boundary of the rectangle can start at any off-diagonal point. -/
theorem strip (a b d : ℕ) :
    classicalRamsey (a+1) (b+1+d) ≤ (a+d).choose a*classicalRamsey (a+1) (b+1) := by
  apply pascal_rectangle (fun x y => classicalRamsey (x+1) (b+1+y)) a d
  · intro x hx
    exact ramsey_mono (by omega) le_rfl
  · intro y _
    exact (Erdos77Certificate.classicalRamsey_one_le _).trans (lower_one a b)
  · intro x _ y _
    exact pascal (by omega) (by omega)

private theorem choose_wider (a q N d : ℕ) (ha : a≤N) (hq : q≤d) :
    (a+q).choose a≤(N+d).choose N := by
  calc
    _ = (a+q).choose q := Nat.choose_symm_add
    _ ≤ (N+q).choose q := Nat.choose_le_choose _ (by omega)
    _ = (N+q).choose N := Nat.choose_symm_add.symm
    _ ≤ _ := Nat.choose_le_choose _ (by omega)

/-- Uniform comparison on every macroscopic rectangle. Here p and q
are the two positive-direction displacements. -/
theorem rectangle (N a b p q : ℕ) (ha : a≤N) (hb : b≤N) :
    classicalRamsey (a+1+p) (b+1+q) ≤
      2^(p+q)*(N+(p+q)).choose N*classicalRamsey (a+1) (b+1) := by
  let R := classicalRamsey (a+1) (b+1)
  let C := (N+(p+q)).choose N
  have bx (x : ℕ) (hx : x≤p) : classicalRamsey (a+1+x) (b+1)≤C*R := by
    rw [ramsey_transpose]
    have h := strip b a x
    rw [ramsey_transpose (b+1) (a+1)] at h
    exact h.trans (Nat.mul_le_mul_right R (choose_wider b x N (p+q) hb (by omega)))
  have by' (y : ℕ) (hy : y≤q) : classicalRamsey (a+1) (b+1+y)≤C*R :=
    (strip a b y).trans (Nat.mul_le_mul_right R (choose_wider a y N (p+q) ha (by omega)))
  have inside := pascal_rectangle (fun x y => classicalRamsey (a+1+x) (b+1+y)) p q (C*R)
    bx by' (fun x _ y _ => pascal (by omega) (by omega))
  have total : (p+q).choose p≤2^(p+q) := by
    simpa only [one_pow,Nat.one_mul] using tilted_choose p q 1
  exact inside.trans ((Nat.mul_le_mul_right (C*R) total).trans_eq (Nat.mul_assoc ..).symm)

/-- Integer tilt suitable for sublinear p+q, with no relation required
between the two base clique orders. -/
theorem rectangle_tilt (N a b p q t : ℕ) (ha : a≤N) (hb : b≤N) :
    classicalRamsey (a+1+p) (b+1+q)*t^N ≤
      2^(p+q)*(t+1)^(N+(p+q))*classicalRamsey (a+1) (b+1) := by
  have prior := Nat.mul_le_mul_right (t^N) (rectangle N a b p q ha hb)
  calc
    _ ≤ _ := prior
    _ = 2^(p+q)*(t^N*(N+(p+q)).choose N)*classicalRamsey (a+1) (b+1) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tilted_choose N (p+q) t))

/-- A direct tilt for the axis, with the exact one-clique boundary. -/
theorem axis_tilt (d n t : ℕ) :
    t^n*classicalRamsey (d+1) (n+1) ≤ (t+1)^(n+d) := by
  have h1 : classicalRamsey (d+1) 1≤1 := by
    rw [ramsey_transpose]
    exact Erdos77Certificate.classicalRamsey_one_le _
  have starting := strip d 0 n
  change classicalRamsey (d+1) (1+n)≤(d+n).choose d*classicalRamsey (d+1) 1 at starting
  rw [Nat.add_comm 1 n] at starting
  have bound := starting.trans ((Nat.mul_le_mul_left ((d+n).choose d) h1).trans_eq (Nat.mul_one _))
  have flip : (d+n).choose d=(n+d).choose n := by
    rw [Nat.choose_symm_add,Nat.add_comm d n]
  rw [flip] at bound
  exact (Nat.mul_le_mul_left (t^n) bound).trans (tilted_choose n d t)

end Erdos77Rectangle

#print axioms Erdos77Rectangle.lower_one
#print axioms Erdos77Rectangle.strip
#print axioms Erdos77Rectangle.rectangle
#print axioms Erdos77Rectangle.rectangle_tilt
#print axioms Erdos77Rectangle.axis_tilt
