module
prelude
public import Init

@[expose] public section
namespace Erdos41.RelativePriceBlocks

/-- A multiplicatively recurrent price with a strict margin provides an
entire interval of absolute ranks above any lower price. -/
theorem blocks (p q P Q k B m₀ : Nat) (qpos : 0<q) (two : 2≤k)
    (margin : p*Q*(k+1)^3≤P*q*k^3)
    (a : Nat → Nat) (monotone : ∀i j,i≤j → a i≤a j)
    (hits : ∀M,m₀≤M → ∃i,M≤i ∧ i≤B*M ∧ P*i^3<Q*a i)
    (n : Nat) (npos : 0<n) (late : m₀≤k*n) :
    ∃i,n<i ∧ i+n≤(B*k+1)*n ∧ ∀j,i≤j → j≤i+n → p*j^3<q*a j := by
  obtain ⟨i,lo,hi,price⟩ := hits (k*n) late
  have more : 2*n≤k*n := Nat.mul_le_mul_right n two
  have upper : i+n≤(B*k+1)*n := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact Nat.add_le_add_right hi _
  refine ⟨i,by omega,upper,?_⟩
  intro j ij high
  have scaled : k*j≤(k+1)*i := by
    calc k*j ≤ k*(i+n) := Nat.mul_le_mul_left k high
         _ = k*i+k*n := Nat.mul_add _ _ _
         _ ≤ k*i+i := Nat.add_le_add_left lo _
         _ = (k+1)*i := by rw [Nat.add_mul,Nat.one_mul]
  have kpos : 0<k := by omega
  have pos : 0<q*k^3 := Nat.mul_pos qpos (Nat.pow_pos kpos)
  have strict : (Q*k^3)*(p*j^3)<(Q*k^3)*(q*a j) := by
    calc (Q*k^3)*(p*j^3) = (p*Q)*(k*j)^3 := by rw [Nat.mul_pow]; ac_rfl
         _ ≤ (p*Q)*((k+1)*i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scaled 3)
         _ = (p*Q*(k+1)^3)*i^3 := by rw [Nat.mul_pow,Nat.mul_assoc]
         _ ≤ (P*q*k^3)*i^3 := Nat.mul_le_mul_right _ margin
         _ = (q*k^3)*(P*i^3) := by ac_rfl
         _ < (q*k^3)*(Q*a i) := Nat.mul_lt_mul_of_pos_left price pos
         _ ≤ (q*k^3)*(Q*a j) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (monotone i j ij))
         _ = (Q*k^3)*(q*a j) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left strict

/-- The rational margin transferring the recurrent price 31/20 to blocks at 3/2. -/
theorem three_halves : 3*20*(91+1)^3≤31*2*91^3 := by decide +kernel

end Erdos41.RelativePriceBlocks
#print axioms Erdos41.RelativePriceBlocks.blocks
#print axioms Erdos41.RelativePriceBlocks.three_halves
