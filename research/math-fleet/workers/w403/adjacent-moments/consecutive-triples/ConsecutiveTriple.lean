import ExactNextWeight

namespace AdjacentMoments

def tripleTarget (R : Nat) : Nat :=
  insertWeight (insertWeight (insertWeight (fun _ => 1) R) (R+1)) (R+2) 3

/-- Three successive exceptional exponents rule out every finite ordinary support
    at every translate, including zero as a formal starting exponent. -/
theorem consecutive_three_all_shifts (R : Nat) :
    ¬ Extends (fun _ => 1) 1 (tripleTarget R) := by
  let M := 2^R
  let q0 : State := fun _ => 1
  let q1 := insertWeight q0 R
  let q2 := insertWeight q1 (R+2)
  let q3 := insertWeight q2 (R+4)
  let y := tripleTarget R
  have hM : 0<M := Nat.pow_pos (by decide)
  have p1 : 2^(R+1)=2*M := by simp [M,Nat.pow_add,Nat.mul_comm]
  have p2 : 2^(R+2)=4*M := by simp [M,Nat.pow_add,Nat.mul_comm]
  have p4 : 2^(R+4)=16*M := by simp [M,Nat.pow_add,Nat.mul_comm]
  have q11 : q1 1=1+M := by simp [q1,q0,insertWeight,M]
  have q12 : q1 2=2*M+1 := by simp [q1,q0,insertWeight,M,Nat.add_comm]
  have q21 : q2 1=1+5*M+8*M*M := by simp [q2,q1,q0,insertWeight,p2]; grind
  have q22 : q2 2=2*(5*M+12*M*M)+1 := by simp [q2,q1,q0,insertWeight,p2]; grind
  have q31 : q3 1=1+21*M+168*M*M+384*M*M*M := by
    simp [q3,q2,q1,q0,insertWeight,p2,p4]; grind
  have q32 : q3 2=2*(21*M+252*M*M+768*M*M*M)+1 := by
    simp [q3,q2,q1,q0,insertWeight,p2,p4]; grind
  have hy : y=1+21*M+168*M*M+480*M*M*M := by
    simp [y,tripleTarget,insertWeight,p1,p2]; grind
  intro h
  have h1 : Extends q1 (R+1) y :=
    exact_next_weight h (a:=10+84*M+240*M*M) (e:=R) (by change y=1+M*_ ; grind) (b:=0) rfl
  have h2 : Extends q2 (R+2+1) y :=
    exact_next_weight h1 (a:=2+21*M+60*M*M) (e:=R+2) (by rw [q11,p2]; grind) q12
  have h3 : Extends q3 (R+4+1) y :=
    exact_next_weight h2 (a:=5*M+15*M*M) (e:=R+4) (by rw [q21,p4]; grind) q22
  let e := R+R+R+5
  have pe : 2^e=32*M*M*M := by simp [e,Nat.pow_add,M]; grind
  have hd : y=q3 1+2^e*3 := by rw [q31,pe]; grind
  have h4 : Extends (insertWeight q3 e) (e+1) y :=
    exact_next_weight h3 (a:=1) (e:=e) hd q32
  obtain ⟨n,hn⟩ := extension_residue h4
  change y=q3 1+1*2^e*q3 2+2^(e+1)*n at hn
  rw [Nat.one_mul] at hn
  have hq : 3<q3 2 := by omega
  have hh : 2^e*3<2^e*q3 2 := Nat.mul_lt_mul_of_pos_left hq (Nat.pow_pos (by decide))
  omega

#print axioms consecutive_three_all_shifts
end AdjacentMoments
