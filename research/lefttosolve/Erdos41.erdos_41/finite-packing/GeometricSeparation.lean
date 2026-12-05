module

prelude
public import GeometricDilation

@[expose] public section
namespace Erdos41.GeometricSeparation
open GeometricBinPowers

private theorem same {A B i j k l : Nat} (u : i=k) (v : j=l) :
    monomial A B i j=monomial A B k l := by cases u; cases v; rfl

private theorem shift (A B x y e : Nat) :
    monomial A B x y*A^e=monomial A B (x+e) y := by
  unfold monomial
  rw [Nat.pow_add]
  ac_rfl

/-- The compact offset inequality suffices for the full unnormalized
signal and smoothing cost. All large common rank powers cancel
symbolically. D is the scale of the endpoint coefficients. -/
theorem sufficient (A B J E D Z p q : Nat) (bpos : 0<B) (order : B≤A)
    (many : 0<J) (fits : E≤8*J-8) (smooth : A^3≤B^4)
    (short : p*(D^2*A^(2*E)*(8*J*(A^4-B^4)+16*A^4)*(J*(A^12-B^12)+2*A^12)) <
      q*((A^4-B^4)^4*Z^2)) :
    p*(GeometricDilation.naturalNoise (down A B J 12 J) (down A B J 4 0)
      (D^2*(J*((A^4-B^4)*monomial A B (4*(J-1)) (4*J))))
      (D^2*(up A B J 1 J)^4) *
      (J*((A^12-B^12)*monomial A B (12*(J-1)) (12*J))+2*monomial A B (12*J) (12*J))) <
    q*(down A B J 12 J*(((A^4-B^4)^2*monomial A B (8*J-8-E) (8*J))*Z))^2 := by
  let H := monomial A B 0 (12*J)
  let N := monomial A B (4*J) 0
  let Q := monomial A B (4*(J-1)) (4*J)
  let C := monomial A B (12*(J-1)) (12*J)
  let S := monomial A B (8*J-8-E) (8*J)
  let P := monomial A B (4*(J-1)) (28*J)
  let F := monomial A B (16*(J-1)-2*E) (40*J)
  let d := A^4-B^4
  let e := A^12-B^12
  have h0 : down A B J 12 J=H := by simp [down,H]
  have n0 : down A B J 4 0=N := by simp [down,N]
  have m0 : (up A B J 1 J)^4=N := by
    unfold up N
    rw [power]
    apply same <;> omega
  have prim : H^2*Q=P := by
    unfold H Q P
    rw [power,product]
    apply same <;> omega
  have max : H*N^3*N=monomial A B (16*J) (12*J) := by
    unfold H N
    rw [power,product,product]
    apply same <;> omega
  have eCap : A^(12*J)≤B^(16*J) := by
    have h := Nat.pow_le_pow_left smooth (4*J)
    rw [←Nat.pow_mul,←Nat.pow_mul] at h
    simpa only [show 3*(4*J)=12*J by omega,show 4*(4*J)=16*J by omega] using h
  have shared : H*N^3*N≤P*A^4 := by
    rw [max]
    change monomial A B (16*J) (12*J)≤monomial A B (4*(J-1)) (28*J)*A^4
    rw [shift]
    have t1 : 16*J=4*J+12*J := by omega
    have t2 : 28*J=12*J+16*J := by omega
    have t3 : 4*(J-1)+4=4*J := by omega
    unfold monomial
    rw [t1,t2,t3,Nat.pow_add,Nat.pow_add]
    calc
      _ = (A^(4*J)*B^(12*J))*A^(12*J) := by ac_rfl
      _ ≤ (A^(4*J)*B^(12*J))*B^(16*J) := Nat.mul_le_mul_left _ eCap
      _ = _ := by ac_rfl
  have center : C*A^12=monomial A B (12*J) (12*J) := by
    unfold C
    rw [shift]
    apply same <;> omega
  have multiply : P*C=F*A^(2*E) := by
    unfold P C F
    rw [product,shift]
    apply same <;> omega
  have signal : (H*S)^2=F := by
    unfold H S F
    rw [product,power]
    apply same <;> omega
  have positive : 0<F := Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le bpos order)) (Nat.pow_pos bpos)
  have noise :
      GeometricDilation.naturalNoise H N (D^2*(J*(d*Q))) (D^2*N) ≤
      D^2*P*(8*J*d+16*A^4) := by
    unfold GeometricDilation.naturalNoise
    calc
      _ = D^2*(8*J*d*P+16*(H*N^3*N)) := by rw [←prim]; grind
      _ ≤ D^2*(8*J*d*P+16*(P*A^4)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 16 shared) _)
      _ = _ := by grind
  have test : J*(e*C)+2*monomial A B (12*J) (12*J)=C*(J*e+2*A^12) := by
    rw [←center]
    grind
  have strict := Nat.mul_lt_mul_of_pos_left short positive
  rw [h0,n0,m0]
  change p*(GeometricDilation.naturalNoise H N (D^2*(J*(d*Q))) (D^2*N)*
    (J*(e*C)+2*monomial A B (12*J) (12*J))) < q*(H*((d^2*S)*Z))^2
  rw [test]
  have up := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (C*(J*e+2*A^12)) noise)
  apply Nat.lt_of_le_of_lt up
  calc
    _ = (P*C)*(p*(D^2*(8*J*d+16*A^4)*(J*e+2*A^12))) := by grind
    _ = F*(p*(D^2*A^(2*E)*(8*J*d+16*A^4)*(J*e+2*A^12))) := by rw [multiply]; grind
    _ < F*(q*(d^4*Z^2)) := strict
    _ = _ := by rw [←signal]; grind

end Erdos41.GeometricSeparation
#print axioms Erdos41.GeometricSeparation.sufficient
