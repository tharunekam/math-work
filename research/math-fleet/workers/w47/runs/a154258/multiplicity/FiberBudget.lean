module

prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace A154258.Multiplicity

theorem prime_box_size {X m P : Nat}
    (hm : 0<m) (hp : 0<P) (hx : X ≤ (P+3)*m+1) : X ≤ 5*m*P := by
  have ha := Nat.mul_le_mul_right m (show P+3 ≤ 4*P by omega)
  have he : 4*P*m = 4*(m*P) := by rw [Nat.mul_assoc,Nat.mul_comm P m]
  rw [he] at ha
  have hn := Nat.mul_pos hm hp
  rw [Nat.mul_assoc]
  omega

theorem fiber_box_dominates {X m N P K : Nat}
    (hmp : X ≤ 5*m*P) (hP : 0<P) (hN : 200*(K+1) < N)
    (hm : m ≤ 9*N+2) : (3*X+1)*K < P*(N*N) := by
  have hX : 3*X+1 ≤ P*(15*m+1) := by
    have he : P*(15*m) = 15*(m*P) := by
      rw [← Nat.mul_assoc,Nat.mul_comm P 15,Nat.mul_assoc,Nat.mul_comm P m]
    rw [Nat.mul_add, Nat.mul_one, he]
    rw [Nat.mul_assoc] at hmp
    omega
  have hstep : (15*m+1)*K < N*N := by
    calc
      (15*m+1)*K ≤ (150*N)*K := Nat.mul_le_mul_right K (by omega)
      _ = N*(150*K) := by rw [Nat.mul_comm 150 N,Nat.mul_assoc]
      _ < N*N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  calc
    (3*X+1)*K ≤ (P*(15*m+1))*K := Nat.mul_le_mul_right K hX
    _ = P*((15*m+1)*K) := Nat.mul_assoc _ _ _
    _ < P*(N*N) := Nat.mul_lt_mul_of_pos_left hstep hP

end A154258.Multiplicity

#print axioms A154258.Multiplicity.prime_box_size
#print axioms A154258.Multiplicity.fiber_box_dominates
