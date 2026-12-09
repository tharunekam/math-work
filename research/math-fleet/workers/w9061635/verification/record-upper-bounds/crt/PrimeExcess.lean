import LocalTotientSupport
import PrimeWindows

namespace WilsonCRT
open Finset

/-- Every prime divisor of a first overshoot is bounded simultaneously with
the entire excess-prime-power part E of the consecutive product. B may be
any minimum-product prime set of its cardinality. It need not divide the
product at m. -/
theorem first_overshoot_prime_times_excess {k m p E : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (A B : Finset ℕ) (allPrime : ∀ q ∈ A,q.Prime) (primeB : ∀ q ∈ B,q.Prime)
    (minimal : ∀ V : Finset ℕ, V.card=B.card → (∀ q ∈ V,q.Prime) →
      (∏ q ∈ B,q) ≤ ∏ q ∈ V,q)
    (many : k+B.card+1 ≤ A.card) (hp : p ∈ A)
    (enough : (∏ q ∈ B,q-1) ≤ k) (factor : m*(m+1)=(∏ q ∈ A,q)*E)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ q ∈ S,q.Prime) ∧ (∏ q ∈ S,q) ∣ r*(r+1)) :
    (k/(∏ q ∈ B,q-1))*(∏ q ∈ B,q)*p*E ≤ m := by
  classical
  have lost : (A∩insert p B).card ≤ B.card+1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_insert_le p B)
  have split := Finset.card_sdiff_add_card_inter A (insert p B)
  have available : k ≤ (A\insert p B).card := by omega
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq available
  have inA : T ⊆ A := fun q hq => (Finset.mem_sdiff.mp (sub hq)).1
  have prT : ∀ q ∈ T,q.Prime := fun q hq => allPrime q (inA hq)
  have disjoint : Disjoint T B := by
    apply Finset.disjoint_left.mpr
    intro q ht hb
    exact (Finset.mem_sdiff.mp (sub ht)).2 (Finset.mem_insert_of_mem hb)
  have notT : p ∉ T := fun h => (Finset.mem_sdiff.mp (sub h)).2 (Finset.mem_insert_self _ _)
  have outside : p ∈ A\T := mem_sdiff.mpr ⟨hp,notT⟩
  let C := (A\T).erase p
  have cardC : B.card ≤ C.card := by
    change B.card ≤ ((A\T).erase p).card
    rw [Finset.card_erase_of_mem outside,Finset.card_sdiff_of_subset inA,size]
    omega
  have Csub : C ⊆ A := fun q hq => (mem_sdiff.mp (Finset.mem_of_mem_erase hq)).1
  obtain ⟨V,Vsub,Vcard⟩ := Finset.exists_subset_card_eq cardC
  have low := minimal V Vcard (fun q hq => allPrime q (Csub (Vsub hq)))
  have prodC : 0<∏ q ∈ C,q := Finset.prod_pos (fun q hq => (allPrime q (Csub hq)).pos)
  have Cbound := low.trans (Nat.le_of_dvd prodC (Finset.prod_dvd_prod_of_subset V C id Vsub))
  have part : (∏ q ∈ A\T,q)*(∏ q ∈ T,q)=∏ q ∈ A,q := Finset.prod_sdiff (f:=id) inA
  have peel : (∏ q ∈ C,q)*p=∏ q ∈ A\T,q := Finset.prod_erase_mul (A\T) id outside
  have value : m*(m+1)=(∏ q ∈ T,q)*((∏ q ∈ C,q)*p*E) := by
    rw [factor,←part,←peel]
    ring
  have bound := totient_cofactor_bound hm hk T B size prT primeB disjoint enough value first
  calc
    (k/(∏ q ∈ B,q-1))*(∏ q ∈ B,q)*p*E = (k/(∏ q ∈ B,q-1))*((∏ q ∈ B,q)*p*E) := by ring
    _ ≤ (k/(∏ q ∈ B,q-1))*((∏ q ∈ C,q)*p*E) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right E (Nat.mul_le_mul_right p Cbound))
    _ ≤ m := bound

/-- A fully numerical cutoff for each prime times the squareful excess
quotient. The choice t=3 gives the factor 6*floor((n−2)/2) for every first
overshoot, even when 3 does not divide its consecutive product. -/
theorem record_prime_excess_bound {t k m p : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (B : Finset ℕ) (prefix : B=(range (t+1)).filter Nat.Prime)
    (many : k+B.card+1 ≤ (m*(m+1)).primeFactors.card) (hp : p ∈ (m*(m+1)).primeFactors)
    (enough : (∏ q ∈ B,q-1) ≤ k)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ q ∈ S,q.Prime) ∧ (∏ q ∈ S,q) ∣ r*(r+1)) :
    (k/(∏ q ∈ B,q-1))*(∏ q ∈ B,q)*p*(m*(m+1)/(∏ q ∈ (m*(m+1)).primeFactors,q)) ≤ m := by
  apply first_overshoot_prime_times_excess hm hk (m*(m+1)).primeFactors B
    (fun q hq => (Nat.mem_primeFactors.mp hq).1)
    (fun q hq => (mem_filter.mp (prefix ▸ hq)).2) ?_ many hp enough ?_ first
  · intro V card prime
    rw [prefix]
    exact prime_prefix_le t V (prefix ▸ card.symm) prime
  · rw [Nat.mul_comm (∏ q ∈ (m*(m+1)).primeFactors,q)]
    exact (Nat.div_mul_cancel (m*(m+1)).prod_primeFactors_dvd).symm

theorem tail_smoothness_6 {n m p : ℕ} (hn : 24 ≤ n) (hm : 1 ≤ m)
    (many : n+1 ≤ (m*(m+1)).primeFactors.card) (hp : p ∈ (m*(m+1)).primeFactors)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ q ∈ S,q.Prime) ∧ (∏ q ∈ S,q) ∣ r*(r+1)) :
    ((n-2)/2)*6*p*(m*(m+1)/(∏ q ∈ (m*(m+1)).primeFactors,q)) ≤ m := by
  let B : Finset ℕ := {2,3}
  have size : B.card=2 := by decide
  have cost : (∏ q ∈ B,q-1)=2 := by decide
  have product : (∏ q ∈ B,q)=6 := by decide
  have dimension : n-2+B.card=n := by omega
  have bound := record_prime_excess_bound (t:=3) (k:=n-2) hm (by omega) B (by decide)
    (by simpa only [dimension] using many) hp (by omega) (by simpa only [dimension] using first)
  simpa only [cost,product] using bound

#print axioms tail_smoothness_6

theorem tail_smoothness_30 {n m p : ℕ} (hn : 24 ≤ n) (hm : 1 ≤ m)
    (many : n+1 ≤ (m*(m+1)).primeFactors.card) (hp : p ∈ (m*(m+1)).primeFactors)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ q ∈ S,q.Prime) ∧ (∏ q ∈ S,q) ∣ r*(r+1)) :
    ((n-3)/8)*30*p*(m*(m+1)/(∏ q ∈ (m*(m+1)).primeFactors,q)) ≤ m := by
  let B : Finset ℕ := {2,3,5}
  have size : B.card=3 := by decide
  have cost : (∏ q ∈ B,q-1)=8 := by decide
  have product : (∏ q ∈ B,q)=30 := by decide
  have dimension : n-3+B.card=n := by omega
  have bound := record_prime_excess_bound (t:=5) (k:=n-3) hm (by omega) B (by decide)
    (by simpa only [dimension] using many) hp (by omega) (by simpa only [dimension] using first)
  simpa only [cost,product] using bound

#print axioms tail_smoothness_30

theorem tail_smoothness_210 {n m p : ℕ} (hn : 52 ≤ n) (hm : 1 ≤ m)
    (many : n+1 ≤ (m*(m+1)).primeFactors.card) (hp : p ∈ (m*(m+1)).primeFactors)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ q ∈ S,q.Prime) ∧ (∏ q ∈ S,q) ∣ r*(r+1)) :
    ((n-4)/48)*210*p*(m*(m+1)/(∏ q ∈ (m*(m+1)).primeFactors,q)) ≤ m := by
  let B : Finset ℕ := {2,3,5,7}
  have size : B.card=4 := by decide
  have cost : (∏ q ∈ B,q-1)=48 := by decide
  have product : (∏ q ∈ B,q)=210 := by decide
  have dimension : n-4+B.card=n := by omega
  have bound := record_prime_excess_bound (t:=7) (k:=n-4) hm (by omega) B (by decide)
    (by simpa only [dimension] using many) hp (by omega) (by simpa only [dimension] using first)
  simpa only [cost,product] using bound

#print axioms tail_smoothness_210

#print axioms first_overshoot_prime_times_excess
#print axioms record_prime_excess_bound
end WilsonCRT
