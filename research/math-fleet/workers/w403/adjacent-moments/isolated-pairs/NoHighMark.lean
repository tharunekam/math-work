import AffineSpacing

namespace AdjacentMoments

theorem first_cost {q : State} {k y : Nat} (h : Extends q k y) (hne : y≠q 1) :
    q 1+2^k*q 2≤y := by
  obtain ⟨j,t,hkj,he,_⟩ := first_extension h hne
  have hj := Nat.pow_le_pow_right (by decide : 0<2) hkj
  have hq : q 2≤q 2+2*t := by omega
  have := Nat.mul_le_mul hj hq
  omega

/-- Above the affine coefficient a high ordinary mark is impossible. The
   ordinary and exceptional slopes differ modulo four if the base is realized. -/
theorem affine_has_no_high_mark {q : State} (K A c b d : Nat)
    (hsize : 4*c+3<2^K) (hm : q 1=A+2^K*d)
    (hslope : q 2=4*b+1) (hmono : q 1≤q 2) (hpos : 0<q 3)
    (large : Extends q K (A+(4*c+3)*2^K)) : q 1=A+(4*c+3)*2^K := by
  let B := 2^K
  have hB : 0<B := Nat.two_pow_pos K
  by_cases hd : d=0
  · have h0 : q 1=A := by simpa [hd] using hm
    have nx := exact_next_weight large (a:=2*c+1) (e:=K) (by rw [h0]; grind)
      (b:=2*b) (by omega)
    let r := insertWeight q K
    have r1 : r 1=A+B*q 2 := by simp [r,insertWeight,B,h0]
    have r2 : B≤r 2 := by
      change B≤q 2+2*B*q 3
      have hp := Nat.mul_le_mul_left (2*B) (show 1≤q 3 by omega)
      omega
    have neq : A+(4*c+3)*2^K≠r 1 := by
      rw [r1]
      intro eq
      have z : 2^K*(4*c+3)=2^K*q 2 := by simp only [B] at eq; grind
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos K) z
      omega
    have cost := first_cost nx neq
    have lim := Nat.mul_lt_mul_of_pos_left (show 4*c+3<r 2 by omega) hB
    have ls := Nat.mul_le_mul_right (r 2) (show 2^K≤2^(K+1) by rw [Nat.pow_succ];omega)
    change r 1+2^(K+1)*r 2≤A+(4*c+3)*2^K at cost
    rw [r1] at cost
    change B*(4*c+3)<B*r 2 at lim
    rw [Nat.mul_comm (4*c+3)] at cost
    change B*r 2≤2^(K+1)*r 2 at ls
    change A+B*q 2+2^(K+1)*r 2≤A+B*(4*c+3) at cost
    omega
  · apply Classical.byContradiction
    intro hh
    have cost := first_cost large (fun e=>hh e.symm)
    have bd := Nat.mul_le_mul_left (2^K) (show 1≤d by omega)
    have growth := Nat.mul_lt_mul_of_pos_left (show 4*c+3<q 2 by omega) (Nat.two_pow_pos K)
    rw [Nat.mul_comm (4*c+3)] at cost
    omega

#print axioms affine_has_no_high_mark
end AdjacentMoments
