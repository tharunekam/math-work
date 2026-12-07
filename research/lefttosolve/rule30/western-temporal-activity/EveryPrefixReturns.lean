prelude
import SingletonShortReturns

namespace Rule30EveryPrefix
open Rule30SharpFlipTransfer (Orbit Law)
open Rule30SpatialGaps (blacks pairs box)
open Rule30BlackPacking (radius radius_succ_eq_pow)
open Rule30BlackSingleton (Seed black_triangle)

private theorem bracket (K d : Nat) : ∃ k, K≤k ∧
    2*3^k ≤ (2*3^K+d)+1 ∧ (2*3^K+d)+1 < 6*3^k := by
  induction d with
  | zero =>
    have pos : 0 < 3^K := Nat.pow_pos (by decide)
    exact ⟨K,Nat.le_refl _,by omega,by omega⟩
  | succ d ih =>
    obtain ⟨k,hk,a,b⟩:=ih
    by_cases h : (2*3^K+(d+1))+1 < 6*3^k
    · exact ⟨k,hk,by omega,h⟩
    · refine ⟨k+1,by omega,?_,?_⟩ <;> rw [Nat.pow_succ] <;> omega

private theorem bernoulli (k : Nat) : (k+3)*3^k≤3*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
    simp only [Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

def mass (x : Orbit) (n : Nat) := box (blacks x 0 n) (-(n:Int)) (2*n+1)
def returns (x : Orbit) (g n : Nat) := box (pairs x g 0 n) (-(n:Int)) (2*n+1)

theorem mass_lower (x : Orbit) (law : Law x) (seed : Seed x) (k n : Nat)
    (old : 2*3^k≤n+1) : 4^k ≤ mass x n := by
  have radius_:=radius_succ_eq_pow k
  obtain ⟨f,inside,inj⟩:=black_triangle x seed law k
  apply Rule30OccupiedGaps.injection_count _ _ _ _ _ _ f _ inj
  intro i hi
  obtain ⟨late,west,east,one⟩:=inside i hi
  exact ⟨Nat.zero_le _,by omega,by omega,by omega,one⟩

/-- For every sufficiently long prefix of the single-seed spacetime triangle,
at least a fraction (1-1/q)/3 of black observations have gap at most eight;
at least (1-1/q)/4 have gap at most seven. -/
theorem every_prefix (x : Orbit) (law : Law x) (seed : Seed x) (q n : Nat)
    (hn : 2*3^(216*q)≤n) :
    q*mass x n ≤ q*(3*returns x 8 n)+mass x n ∧
    q*mass x n ≤ q*(4*returns x 7 n)+mass x n := by
  obtain ⟨k,hk,lo,hi⟩:=bracket (216*q) (n-2*3^(216*q))
  have recover : 2*3^(216*q)+(n-2*3^(216*q))=n := by omega
  rw [recover] at lo hi
  have pop:=mass_lower x law seed k n lo
  have growth:=bernoulli k
  have grow:=Nat.mul_le_mul_right (3^k) (show 216*q ≤ k+3 by omega)
  rw [Nat.mul_assoc] at grow
  have budget : 12*n+5≤72*3^k := by omega
  have charge:=Nat.mul_le_mul_left q budget
  rw [show q*(72*3^k)=72*(q*3^k) by rw [Nat.mul_left_comm]] at charge
  have residual : q*(12*n+5) ≤ mass x n := by omega
  have ⟨b8,b7⟩:=Rule30SpatialGaps.rectangle x law 0 n (2*n+1) (-(n:Int))
  change mass x n ≤ 3*returns x 8 n+5*(2*n+1)+2*n at b8
  change mass x n ≤ 4*returns x 7 n+5*(2*n+1)+2*n at b7
  have per (a : Nat) (h : mass x n≤a+5*(2*n+1)+2*n) :
      q*mass x n≤q*a+mass x n := by
    have t:=Nat.mul_le_mul_left q (show mass x n≤a+(12*n+5) by omega)
    rw [Nat.mul_add] at t
    omega
  exact ⟨per _ b8,per _ b7⟩

end Rule30EveryPrefix
#print axioms Rule30EveryPrefix.mass_lower
#print axioms Rule30EveryPrefix.every_prefix
