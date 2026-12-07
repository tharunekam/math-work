import RamseyTemplatePower

namespace Erdos77PascalModel

private theorem two_le_pow (p : ℕ) (hp : 0<p) : 2≤(2:ℕ)^p := by
  cases p with
  | zero => omega
  | succ q =>
    have pos : 0<(2:ℕ)^q := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

private theorem two_value_mixed (a b s p : ℕ) (hp : 0<p) (ha : s≤a) (hb : s≤b) :
    a^p+b^p+(2^p-2)*s^p≤(a+b)^p := by
  have bound := two_le_pow p hp
  have count : (2:ℕ)^p-1 = 1+(2^p-2) := by omega
  have split (z : ℕ) : (2^p-1)*z^p=z^p+(2^p-2)*z^p := by
    rw [count,Nat.add_mul,Nat.one_mul]
  rcases le_total a b with hab|hba
  · have low := Nat.mul_le_mul_left (2^p-2) (Nat.pow_le_pow_left ha p)
    have cap := two_value_power b a p hab
    rw [split,Nat.add_comm b a] at cap
    omega
  · have low := Nat.mul_le_mul_left (2^p-2) (Nat.pow_le_pow_left hb p)
    have cap := two_value_power a b p hba
    rw [split] at cap
    omega

/-- The mixed terms in the quartet's power absorb 4^p−4 additional
copies of the p-th power of a common lower bound. -/
theorem four_value_mixed (a b c d s p : ℕ) (hp : 0<p)
    (ha : s≤a) (hb : s≤b) (hc : s≤c) (hd : s≤d) :
    a^p+b^p+c^p+d^p+(4^p-4)*s^p≤(a+b+c+d)^p := by
  have left := two_value_mixed a b s p hp ha hb
  have right := two_value_mixed c d s p hp hc hd
  have both := two_value_mixed (a+b) (c+d) (2*s) p hp (by omega) (by omega)
  rw [Nat.mul_pow,← Nat.add_assoc (a+b) c d] at both
  have low := two_le_pow p hp
  have gap : ((2:ℕ)^p-2)+2=2^p := Nat.sub_add_cancel low
  have scaled := congrArg (fun z : ℕ => z*2^p) gap
  have identity : (2:ℕ)^p*2^p=(2*(2^p-2)+(2^p-2)*2^p)+4 := by
    nlinarith only [gap,scaled]
  have four : (4:ℕ)^p=2^p*2^p := Nat.mul_pow 2 2 p
  have count : (4:ℕ)^p-4=2*(2^p-2)+(2^p-2)*2^p := by omega
  rw [count]
  nlinarith only [left,right,both]

/-- Given four largest coordinates, a quartet area budget controls every
power sum up to the explicit order 4^p. -/
theorem top_four_budget {ι : Type*} (tail : Finset ι) (f : ι → ℕ)
    (a b c d s p M : ℕ) (hp : 0<p)
    (ha : s≤a) (hb : s≤b) (hc : s≤c) (hd : s≤d)
    (top : a+b+c+d≤M) (small : ∀ i∈tail,f i≤s) (width : tail.card+4≤4^p) :
    a^p+b^p+c^p+d^p+(∑ i∈tail,f i^p)≤M^p := by
  have tailBound : (∑ i∈tail,f i^p)≤tail.card*s^p := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using
      tail.sum_le_card_nsmul (fun i => f i^p) (s^p) (fun i hi => Nat.pow_le_pow_left (small i hi) _)
  have mult := Nat.mul_le_mul_right (s^p) (show tail.card≤4^p-4 by omega)
  have quartet := four_value_mixed a b c d s p hp ha hb hc hd
  have mono := Nat.pow_le_pow_left top p
  omega

/-- Select four actual largest coordinates in the finite set. -/
theorem quartet_power_budget {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p M : ℕ)
    (hp : 0<p) (size : 4≤S.card) (width : S.card≤4^p)
    (budget : ∀ i∈S, ∀ j∈S, ∀ k∈S, ∀ l∈S,
      i≠j → i≠k → i≠l → j≠k → j≠l → k≠l → f i+f j+f k+f l≤M) :
    (∑ i∈S,f i^p)≤M^p := by
  classical
  obtain ⟨i,hi,mi⟩ := S.exists_max_image f (Finset.card_pos.mp (by omega))
  let S1 := S.erase i
  have sz1 : S1.card=S.card-1 := Finset.card_erase_of_mem hi
  obtain ⟨j,hj,mj⟩ := S1.exists_max_image f (Finset.card_pos.mp (by omega))
  let S2 := S1.erase j
  have sz2 : S2.card=S1.card-1 := Finset.card_erase_of_mem hj
  obtain ⟨k,hk,mk⟩ := S2.exists_max_image f (Finset.card_pos.mp (by omega))
  let S3 := S2.erase k
  have sz3 : S3.card=S2.card-1 := Finset.card_erase_of_mem hk
  obtain ⟨l,hl,ml⟩ := S3.exists_max_image f (Finset.card_pos.mp (by omega))
  let S4 := S3.erase l
  have sz4 : S4.card=S3.card-1 := Finset.card_erase_of_mem hl
  have j1 : j≠i ∧ j∈S := Finset.mem_erase.mp hj
  have k2 : k≠j ∧ k∈S1 := Finset.mem_erase.mp hk
  have k1 : k≠i ∧ k∈S := Finset.mem_erase.mp k2.2
  have l3 : l≠k ∧ l∈S2 := Finset.mem_erase.mp hl
  have l2 : l≠j ∧ l∈S1 := Finset.mem_erase.mp l3.2
  have l1 : l≠i ∧ l∈S := Finset.mem_erase.mp l2.2
  have cap := budget i hi j j1.2 k k1.2 l l1.2 j1.1.symm k1.1.symm l1.1.symm
    k2.1.symm l2.1.symm l3.1.symm
  have result := top_four_budget S4 f (f i) (f j) (f k) (f l) (f l) p M hp
    (mi _ l1.2) (mj _ l2.2) (mk _ l3.2) (le_refl _) cap
    (fun x hx => ml _ (Finset.mem_erase.mp hx).2) (by omega)
  have split1 : f i^p + (∑ v∈S1,f v^p)=∑ v∈S,f v^p :=
    Finset.add_sum_erase S _ hi
  have split2 : f j^p + (∑ v∈S2,f v^p)=∑ v∈S1,f v^p :=
    Finset.add_sum_erase S1 _ hj
  have split3 : f k^p + (∑ v∈S3,f v^p)=∑ v∈S2,f v^p :=
    Finset.add_sum_erase S2 _ hk
  have split4 : f l^p + (∑ v∈S4,f v^p)=∑ v∈S3,f v^p :=
    Finset.add_sum_erase S3 _ hl
  omega

end Erdos77PascalModel

#print axioms Erdos77PascalModel.four_value_mixed
#print axioms Erdos77PascalModel.top_four_budget
#print axioms Erdos77PascalModel.quartet_power_budget
