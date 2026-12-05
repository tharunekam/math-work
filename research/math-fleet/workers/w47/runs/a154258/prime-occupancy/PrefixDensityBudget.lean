module

prelude
public import PeriodicHeavy

@[expose] public section
namespace A154258.Multiplicity.Core

theorem third_period_exponent (N : Nat) : rowLimit 3 1 0 N+1=42*N+44 := by
  dsimp [rowLimit,colLimit]
  omega

/-- The number of constructed shifts is N², while the cost of assigning all
primes through 2^m to output bins is at most linear in m and the prime count. -/
theorem prefix_incidence_budget (N m X P : Nat) (hN : 44≤N) (hm : m=42*N+44)
    (hx : 0<X) (hp : 0<P) (supply : X≤5*m*P) :
    (2*X+1)*(N/3000)+(P/4)*(N*N)<(N*N)*P := by
  let r := 2*X+1
  let k := N/3000
  have hbnd : 3*X ≤ 3*(5*m*P) := Nat.mul_le_mul_left 3 supply
  have hM : 15*m≤645*N := by omega
  have h1 := Nat.mul_le_mul_right P hM
  have h2 : 3*(5*m*P)=(15*m)*P := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  have hR : r ≤ (645*N)*P := by dsimp [r]; omega
  have h3 := Nat.mul_le_mul_right k hR
  have h4 : 4*(r*k) ≤ 4*((645*N*P)*k) := Nat.mul_le_mul_left 4 h3
  have h5 : 2580*k ≤ N := by dsimp [k]; omega
  have h6 := Nat.mul_le_mul_right P (Nat.mul_le_mul_left N h5)
  have id : 4*((645*N*P)*k) = (N*(2580*k))*P := by
    calc
      _ = (4*(645*N))*(P*k) := by simp only [Nat.mul_assoc]
      _ = (2580*N)*(k*P) := by rw [← Nat.mul_assoc 4 645,Nat.mul_comm P k]
      _ = (N*(2580*k))*P := by rw [Nat.mul_comm 2580 N]; simp only [Nat.mul_assoc]
  have low : 4*(r*k) ≤ (N*N)*P := Nat.le_trans h4 (id.symm ▸ h6)
  have hb := Nat.mul_le_mul_left (N*N) (Nat.div_mul_le_self P 4)
  have eq : (N*N)*(P/4*4)=4*((P/4)*(N*N)) := by
    rw [Nat.mul_comm (N*N) _,Nat.mul_comm (P/4) 4,Nat.mul_assoc]
  rw [eq] at hb
  have hpos := Nat.mul_pos (Nat.mul_pos (show 0<N by omega) (show 0<N by omega)) hp
  change r*k+(P/4)*(N*N)<(N*N)*P
  omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.third_period_exponent
#print axioms A154258.Multiplicity.Core.prefix_incidence_budget
