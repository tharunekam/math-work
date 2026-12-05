
/-! An infinite factorization class satisfying the registered finite-head inequality. -/
namespace OMA.A093811Tail
open Finset

private def roughGrid := (range 9) ×ˢ (range 9)
private def roughCoefficient (i j : ℕ) :=
  if i=0 ∧ j=1 then 7*9^14 else 9^(16-(i+j))

set_option maxRecDepth 10000 in
private theorem rough_certificate :
    3000*(∑ x∈roughGrid,roughCoefficient x.1 x.2) + 243*9^16 ≤ 4000*9^16 := by
  decide +kernel

private theorem rough_one {n K r : ℕ} (hK : 2≤K) (hr : 13≤r) (hn : n<10^K) :
    weight (n/r) ≤ 7*9^(K-2) := by
  let t := K-2
  have split : 10^K = 100*(10:ℕ)^t := by
    change _ = 10^2*10^(K-2)
    rw [←Nat.pow_add,show 2+(K-2)=K by omega]
  have top : n < (8*10^t)*r := calc
    _ < 100*10^t := by rwa [←split]
    _ ≤ (8*r)*10^t := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have first : n/r < 8*10^t := (Nat.div_lt_iff_lt_mul (by omega)).mpr top
  have hhead : (n/r)/10^t < 8 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr first
  have cert : ∀ i : Fin 8, digitP 2 i.val ≤ 7 := by decide +kernel
  have hweight : weight ((n/r)/10^t) ≤ 7 := by
    rw [←digitP_weight 2 _ (by omega)]
    exact cert ⟨_,hhead⟩
  calc
    _ ≤ 9^t*weight ((n/r)/10^t) := prefix_weight t _
    _ ≤ 9^t*7 := Nat.mul_le_mul_left _ hweight
    _ = _ := Nat.mul_comm _ _

private theorem rough_price {K n p r i j : ℕ} (hK : 18≤K) (hn : n<10^K)
    (hp : 10≤p) (hr : 13≤r) (hi : i<9) (hj : j<9) :
    weight (n/(p^i*r^j)) ≤ 9^(K-16)*roughCoefficient i j := by
  by_cases special : i=0 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := special
    simp only [pow_zero,pow_one,one_mul,roughCoefficient,if_true,and_self]
    have h := rough_one (by omega : 2≤K) hr hn
    have e : (9:ℕ)^(K-2) = 9^(K-16)*9^14 := by
      rw [←Nat.pow_add,show K-16+14=K-2 by omega]
    rw [e] at h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · rw [roughCoefficient,if_neg special]
    have low : 10^(i+j) ≤ p^i*r^j := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left (by omega : 10≤r) _)
    have split : (10:ℕ)^K = 10^(K-(i+j))*10^(i+j) := by
      rw [←Nat.pow_add,show K-(i+j)+(i+j)=K by omega]
    have plus : 0 < p^i*r^j := (Nat.pow_pos (by decide : 0<10)).trans_le low
    have cut : n/(p^i*r^j) < 10^(K-(i+j)) := (Nat.div_lt_iff_lt_mul plus).mpr
      (hn.trans_le (split.le.trans (Nat.mul_le_mul_left _ low)))
    have step := prefix_weight (K-(i+j)) (n/(p^i*r^j))
    have e : (9:ℕ)^(K-(i+j)) = 9^(K-16)*9^(16-(i+j)) := by
      rw [←Nat.pow_add,show K-16+(16-(i+j))=K-(i+j) by omega]
    simpa only [Nat.div_eq_of_lt cut, weight,Nat.digits_zero,List.prod_nil,Nat.mul_one,←e] using step

/-- The generators may be composite. All the prime-factor corollary needs is
that each eligible cofactor belongs to the two-generator multiplicative monoid. -/
theorem rough_two_generators {K n p r : ℕ} (hK : 18≤K) (hn : n<10^K)
    (hp : 10≤p) (hr : 13≤r)
    (repr : ∀ q∈n.divisors.filter (·<10^9),∃ i j : ℕ,q=p^i*r^j) :
    3000*(∑ q∈n.divisors.filter (·<10^9),weight (n/q))+243*9^K ≤4000*9^K := by
  let generate := fun x : ℕ×ℕ => p^x.1*r^x.2
  have sub : n.divisors.filter (·<10^9) ⊆ roughGrid.image generate := by
    intro q hq
    obtain ⟨i,j,e⟩ := repr q hq
    have small := (mem_filter.mp hq).2
    have low : 10^(i+j) ≤ q := by
      rw [e,Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.pow_le_pow_left (by omega : 10≤r) _)
    have ij : i+j<9 := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (low.trans_lt small)
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,e.symm⟩
  have cap : (∑ q∈n.divisors.filter (·<10^9),weight (n/q)) ≤
      9^(K-16)*(∑ x∈roughGrid,roughCoefficient x.1 x.2) := calc
    _ ≤ ∑ q∈roughGrid.image generate,weight (n/q) := sum_le_sum_of_subset sub
    _ ≤ ∑ x∈roughGrid,weight (n/generate x) := sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ ≤ ∑ x∈roughGrid,9^(K-16)*roughCoefficient x.1 x.2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hi,hj⟩ := mem_product.mp hx
      exact rough_price hK hn hp hr (mem_range.mp hi) (mem_range.mp hj)
    _ = _ := (mul_sum ..).symm
  have power : (9:ℕ)^K = 9^(K-16)*9^16 := by
    rw [←Nat.pow_add,show K-16+16=K by omega]
  rw [power]
  calc
    _ ≤ 3000*(9^(K-16)*(∑ x∈roughGrid,roughCoefficient x.1 x.2))+243*(9^(K-16)*9^16) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 3000 cap) _
    _ = 9^(K-16)*(3000*(∑ x∈roughGrid,roughCoefficient x.1 x.2)+243*9^16) := by ring
    _ ≤ 9^(K-16)*(4000*9^16) := Nat.mul_le_mul_left _ rough_certificate
    _ = _ := by ring

/-- Every product of powers of primes at least 11 and 13 satisfies the H4
inequality, at each relevant width and with unbounded prime exponents. -/
theorem rough_prime_powers {K p r A B : ℕ} (hK : 18≤K) (hn : p^A*r^B<10^K)
    (pp : p.Prime) (rp : r.Prime) (hp : 11≤p) (hr : 13≤r) :
    3000*(∑ q∈(p^A*r^B).divisors.filter (·<10^9),weight ((p^A*r^B)/q))+
      243*9^K ≤4000*9^K := by
  apply rough_two_generators (p:=p) (r:=r) hK hn (by omega) hr
  intro q hq
  obtain ⟨u,v,hu,hv,hq'⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
  obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow pp).mp hu
  obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow rp).mp hv
  exact ⟨i,j,by simpa only [ei,ej] using hq'.symm⟩

#print axioms rough_two_generators
#print axioms rough_prime_powers
end OMA.A093811Tail
