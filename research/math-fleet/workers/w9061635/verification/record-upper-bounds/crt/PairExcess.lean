import SpareFactors

namespace WilsonSpare
open Finset

/-- A first overshoot bounds any pair of distinct odd prime factors,
including both largest ones, together with the complete excess of prime powers. -/
theorem pair_prime_excess {k m p q E : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (A : Finset ℕ)
    (pr : ∀ a ∈ A,a.Prime) (many : k+3 ≤ A.card) (hasTwo : 2 ∈ A)
    (hp : p ∈ A) (hq : q ∈ A) (pn : p ≠ 2) (qn : q ≠ 2) (ne : p ≠ q)
    (value : m*(m+1)=(∏ a ∈ A,a)*E)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+2 ∧
      (∀ a ∈ S,a.Prime) ∧ (∏ a ∈ S,a) ∣ r*(r+1)) : 2*p*q*E ≤ m+1 := by
  classical
  let U : Finset ℕ := {2,p,q}
  have sizeU : U.card ≤ 3 := Finset.card_le_three
  have usub : U ⊆ A := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hasTwo
    rcases mem_insert.mp ha with rfl | ha
    · exact hp
    have eq : a=q := Finset.mem_singleton.mp ha
    exact eq.symm ▸ hq
  have enough : k ≤ (A\U).card := by rw [Finset.card_sdiff_of_subset usub]; omega
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq enough
  have TinA : T ⊆ A := fun a ha => (mem_sdiff.mp (sub ha)).1
  have primeT : ∀ a ∈ T,a.Prime := fun a ha => pr a (TinA ha)
  have missing : 2 ∉ T := fun h => (mem_sdiff.mp (sub h)).2 (mem_insert_self _ _)
  obtain ⟨r,pos,atMost,S,card,hS,div⟩ := two_spare_witness hk T size primeT missing
  have min : m ≤ r := by
    by_contra! earlier
    exact first ⟨r,pos,earlier,S,card,hS,div⟩
  let C := A\T
  have UC : U ⊆ C := by
    intro a ha
    exact mem_sdiff.mpr ⟨usub ha, fun h => (mem_sdiff.mp (sub h)).2 ha⟩
  have posC : 0<∏ a ∈ C,a := Finset.prod_pos (fun a ha => (pr a (mem_sdiff.mp ha).1).pos)
  have lower := Nat.le_of_dvd posC (Finset.prod_dvd_prod_of_subset U C id UC)
  have Uvalue : (∏ a ∈ U,a)=2*p*q := by
    simp [U,pn.symm,qn.symm,ne,mul_assoc]
  rw [Uvalue] at lower
  have split : (∏ a ∈ C,a)*(∏ a ∈ T,a)=∏ a ∈ A,a := Finset.prod_sdiff (f:=id) TinA
  have factor : (∏ a ∈ T,a)*((∏ a ∈ C,a)*E)=m*(m+1) := by
    rw [value,←split]
    ring
  have mult := Nat.mul_le_mul_right ((∏ a ∈ C,a)*E) (min.trans atMost)
  rw [factor] at mult
  have cap : (∏ a ∈ C,a)*E ≤ m+1 := by
    by_contra! tooLarge
    have h := Nat.mul_lt_mul_of_pos_left tooLarge hm
    omega
  exact (Nat.mul_le_mul_right E lower).trans cap

theorem first_overshoot_pair_bound {n m p q : ℕ} (hn : 5 ≤ n) (hm : 1 ≤ m)
    (many : n+1 ≤ (m*(m+1)).primeFactors.card) (hp : p ∈ (m*(m+1)).primeFactors)
    (hq : q ∈ (m*(m+1)).primeFactors) (pn : p ≠ 2) (qn : q ≠ 2) (ne : p ≠ q)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ a ∈ S,a.Prime) ∧ (∏ a ∈ S,a) ∣ r*(r+1)) :
    2*p*q*(m*(m+1)/(∏ a ∈ (m*(m+1)).primeFactors,a)) ≤ m+1 := by
  have d : n-2+2=n := by omega
  apply pair_prime_excess (k:=n-2) (by omega) hm (m*(m+1)).primeFactors
    (fun a ha => (Nat.mem_primeFactors.mp ha).1) (by omega)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.two_dvd_mul_add_one m,by positivity⟩)
    hp hq pn qn ne ?_ (by simpa only [d] using first)
  rw [Nat.mul_comm (∏ a ∈ (m*(m+1)).primeFactors,a)]
  exact (Nat.div_mul_cancel (m*(m+1)).prod_primeFactors_dvd).symm

#print axioms pair_prime_excess
#print axioms first_overshoot_pair_bound
end WilsonSpare
