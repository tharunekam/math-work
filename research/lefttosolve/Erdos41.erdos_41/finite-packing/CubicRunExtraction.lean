module
prelude
public import Init

@[expose] public section
namespace Erdos41.CubicRunExtraction

/-- Each long enough initial interval contains a contiguous run whose length
is a fixed fraction of the prefix. The input supplies runs at each integer
dilation of a rank shell. -/
theorem prefix_block (A B K : Nat) (bpos : 0<B) (kpos : 0<K)
    (ratio : 44*16*B≤K*14*A) (P : Nat → Prop)
    (shells : ∀t,0<t → ∃i,14*t*A<i ∧ i≤14*t*B ∧
      ∀j,i≤j → j≤i+i/44 → P j)
    (N : Nat) (long : 225*B≤N) :
    ∃i,i+N/K≤N ∧ ∀j,i≤j → j≤i+N/K → P j := by
  let t := N/(15*B)
  have den : 0<15*B := Nat.mul_pos (by decide) bpos
  have many : 15≤t := (Nat.le_div_iff_mul_le den).2 (by
    simpa only [←Nat.mul_assoc] using long)
  have bound : N≤16*t*B := by
    calc N ≤ (15*B)*(t+1) := Nat.le_of_lt (Nat.lt_mul_div_succ N den)
         _ = ((t+1)*15)*B := by ac_rfl
         _ ≤ (16*t)*B := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i,lower,upper,good⟩ := shells t (by omega)
  have span : 44*N≤K*i := by
    calc 44*N ≤ 44*(16*t*B) := Nat.mul_le_mul_left _ bound
         _ = (44*16*B)*t := by ac_rfl
         _ ≤ (K*14*A)*t := Nat.mul_le_mul_right _ ratio
         _ = K*(14*t*A) := by ac_rfl
         _ ≤ K*i := Nat.mul_le_mul_left _ (Nat.le_of_lt lower)
  have fit : N/K≤i/44 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    apply Nat.le_of_mul_le_mul_right (c:=K) _ kpos
    calc (N/K*44)*K = 44*((N/K)*K) := by ac_rfl
         _ ≤ 44*N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self N K)
         _ ≤ K*i := span
         _ = i*K := Nat.mul_comm _ _
  let U := t*B
  have ui : i≤14*U := by simpa only [U,Nat.mul_assoc] using upper
  have room : 15*U≤N := by
    calc 15*U = t*(15*B) := by unfold U;ac_rfl
         _ ≤ N := Nat.div_mul_le_self N (15*B)
  refine ⟨i,by omega,?_⟩
  intro j lo hi
  exact good j lo (by omega)

/-- The integer coefficient applies to the 65/64 geometric bin test. -/
theorem ratio : 44*16*65^8192≤(2:Nat)^189*14*64^8192 := by decide +kernel

end Erdos41.CubicRunExtraction
#print axioms Erdos41.CubicRunExtraction.prefix_block
#print axioms Erdos41.CubicRunExtraction.ratio
