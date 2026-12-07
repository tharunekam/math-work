prelude
import BulkLagLaw
import SectionPulse

namespace Rule30RareLag
open Rule30BooleanCube (Bits flip)
open Rule30BulkTruthTable (blank black localWeight)
open Rule30SectionUniform (cubeSum pairSum)
open Rule30SectionDegree (A profile)
open Rule30SectionTruthTable (bitWeight)

private theorem witness (n:Nat) (f:Bits→Nat) (v:Bits) :
    f (Rule30BooleanCube.flip v 0)≤cubeSum (n+1) f v := by
  induction n generalizing f with
  | zero=>exact Nat.le_add_left _ _
  | succ n ih=>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (pairSum (n+1) f))

/-- For every positive lag its dyadic numerator has at least the two input assignments
differing at the unused terminal cell. The single leading pulse forces a black target. -/
theorem positive (n : Nat) : 2≤black (n+1) := by
  let v:=Rule30BooleanCube.flip blank 0
  let f:=localWeight (n+1) (n+1)
  have hit:A (n+1) (n+1) v=true:=by
    have w:=Rule30SectionPulse.lead n 0 (profile v)
      (Or.inr (by simp [v,blank,Rule30BooleanCube.flip,profile]))
      (by intro i lo hi; exact ⟨rfl,by simp [v,blank,Rule30BooleanCube.flip,profile,show i≠0 by omega]⟩)
      rfl
    simpa only [Nat.zero_add] using w
  have second:A (n+1) (n+1) (Rule30BooleanCube.flip v (n+1))=true:=
    (Rule30SectionDegree.directed v (n+1) (n+1)).1.trans hit
  have value:pairSum (n+1) f v=2:=by
    unfold pairSum f localWeight;rw [hit,second];rfl
  have z:=witness n (pairSum (n+1) f) blank
  change pairSum (n+1) f v≤black (n+1) at z
  rw [value] at z;exact z

def small (m t : Nat) : Prop := m*black t≤2^(t+1)

/-- If the black fraction at two distinct lags is at most 1/m, their distance
d must obey m≤(d+2)2^d. -/
theorem separation (t n m : Nat) (a:small m t) (b:small m (t+(n+1))) :
    m≤(n+1+2)*2^(n+1) := by
  let d:=n+1
  have pos:2≤black d:=positive n
  have lower:=Nat.mul_le_mul_left (m*2^t) pos
  have up:=Nat.mul_le_mul_left m (Rule30BulkLagLaw.comparison t d)
  have b1:m*black (t+d)≤2^(t+d+1):=b
  have a1:m*black t≤2^(t+1):=a
  have a2:=Nat.mul_le_mul_left (d+1) (Nat.mul_le_mul_left (2^d) a1)
  have joined:2^(t+1)*m≤2^(t+d+1)+(d+1)*(2^d*2^(t+1)):=by
    calc 2^(t+1)*m=(m*2^t)*2:=by rw [Nat.pow_succ];simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
         _≤(m*2^t)*black d:=lower
         _=m*(2^t*black d):=Nat.mul_assoc _ _ _
         _≤m*(black (t+d)+(d+1)*(2^d*black t)):=up
         _=m*black (t+d)+(d+1)*(2^d*(m*black t)):=by rw [Nat.mul_add,Nat.mul_left_comm m (d+1),Nat.mul_left_comm m (2^d)]
         _≤_:=Nat.add_le_add b1 a2
  have eq:2^(t+d+1)+(d+1)*(2^d*2^(t+1))=2^(t+1)*((d+2)*2^d):=by
    rw [show t+d+1=t+1+d by omega,Nat.pow_add,show d+2=(d+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    simp only [Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [eq] at joined
  exact Nat.le_of_mul_le_mul_left joined (Nat.two_pow_pos _)

end Rule30RareLag
#print axioms Rule30RareLag.positive
#print axioms Rule30RareLag.separation
