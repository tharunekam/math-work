module
prelude
public import Repeated41SectorCount
public import Repeated41SectorPair
public import Repeated41SectorGCD
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.ByCases
import Init.RCases
import Init.Omega

@[expose] public section
namespace Repeated41SectorValues
open Repeated41SectorPair Repeated41SectorCount

/-- List the unstripped side first, so the label 2r is the no-five side. -/
def ordered (m : Nat) : Nat × Nat :=
  let l := lower (2^m)
  let h := upper (2^m)
  if 5 ∣ l then (strip5 h,strip5 l) else (strip5 l,strip5 h)

def value (i : Nat) : Nat :=
  let pair := ordered ((i/2)/2)
  if i%2=0 then pair.1 else pair.2

private theorem pair_product (m : Nat) :
    (ordered m).1*(ordered m).2=(4^(2*m+1)+1)/5 := by
  by_cases h : 5 ∣ lower (2^m)
  · simpa [ordered,h,Nat.mul_comm] using stripped_product m
  · simpa [ordered,h] using stripped_product m

private theorem pair_coprime (m : Nat) : Nat.Coprime (ordered m).1 (ordered m).2 := by
  by_cases h : 5 ∣ lower (2^m)
  · simpa [ordered,h] using (stripped_coprime (2^m)).symm
  · simpa [ordered,h] using stripped_coprime (2^m)

private theorem pair_nofive (m : Nat) (no25 : ¬25 ∣ 4^(2*m+1)+1) :
    (¬5∣(ordered m).1) ∧ (¬5∣(ordered m).2) := by
  obtain ⟨a,b⟩ := five_coprime_stripped m no25
  have exclude (z : Nat) (h : Nat.Coprime 5 z) : ¬ 5 ∣ z :=
    fun hz => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) (Nat.dvd_refl _) hz h
  by_cases h : 5 ∣ lower (2^m)
  · simpa [ordered,h] using And.intro (exclude _ b) (exclude _ a)
  · simpa [ordered,h] using And.intro (exclude _ a) (exclude _ b)

private theorem pair_large {m : Nat} (hm : 2≤m) : 1<(ordered m).1 ∧ 1<(ordered m).2 := by
  obtain ⟨ha,hb⟩ := stripped_nontrivial hm
  have a : 1<strip5 (lower (2^m)) := by omega
  have b : 1<strip5 (upper (2^m)) := by omega
  by_cases h : 5 ∣ lower (2^m)
  · simpa [ordered,h] using And.intro b a
  · simpa [ordered,h] using And.intro a b

private theorem index_mem {rs : List Nat} {i : Nat} (hi : i ∈ allIds rs) : i/2 ∈ rs := by
  rcases List.mem_append.mp hi with a|b
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp a
    change 2*r=i at eq
    rwa [show i/2=r by omega]
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp b
    change 2*r+1=i at eq
    rwa [show i/2=r by omega]

private theorem odd_power {x : Nat} (pos : 0<x) (k : Nat) : x+1 ∣ x^(2*k+1)+1 := by
  have sq : x^2 % (x+1) = 1 % (x+1) := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have heq : (z+1)*(z+1)=z*((z+1)+1)+1 := by
      simp only [Nat.mul_succ,Nat.succ_mul,Nat.add_assoc]
    rw [Nat.pow_two,heq,Nat.mul_comm z ((z+1)+1),Nat.mul_add_mod]
  have folded : (x^2)^k % (x+1)=1%(x+1) := by
    rw [Nat.pow_mod (x^2),sq,← Nat.pow_mod 1,Nat.one_pow]
  have heq : x^(2*k+1)%(x+1)=x%(x+1) := by
    rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,folded,← Nat.mul_mod 1 x,Nat.one_mul]
  exact Nat.dvd_of_mod_eq_zero ((Nat.add_mod_eq_add_mod_right 1 heq).trans (Nat.mod_self _))

/-- Odd-index divisors supply their entire factor to the global binary root. -/
theorem binary_divisor {r u : Nat} (odd : u%2=1) (divides : r ∣ u) : 4^r+1 ∣ 4^u+1 := by
  obtain ⟨k,hk⟩ := divides
  have hko : k%2=1 := by
    by_cases h : k%2=0
    · rw [hk,Nat.mul_mod,h,Nat.mul_zero] at odd
      contradiction
    · omega
  have exp : u = r*(2*(k/2)+1) := by rw [show 2*(k/2)+1=k by omega]; exact hk
  rw [exp,Nat.pow_mul]
  exact odd_power (Nat.pow_pos_iff.mpr (Or.inl (by decide))) _

private theorem value_dvd {i : Nat} (odd : (i/2)%2=1) : value i ∣ (4^(i/2)+1)/5 := by
  have eq : 2*((i/2)/2)+1 = i/2 := by omega
  have product := pair_product ((i/2)/2)
  rw [eq] at product
  rw [←product]
  unfold value
  split
  · exact Nat.dvd_mul_right _ _
  · exact Nat.dvd_mul_left _ _

private theorem same_index {i j q : Nat} (same : i/2=j/2) (hq : 1<q)
    (di : q ∣ value i) (dj : q ∣ value j) : i=j := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0
  · omega
  · simp only [value,if_pos hi,same] at di
    simp only [value,if_neg hj] at dj
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq di dj (pair_coprime _))
  · simp only [value,if_neg hi,same] at di
    simp only [value,if_pos hj] at dj
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq dj di (pair_coprime _))
  · omega

/-- Each selected factor is a nontrivial five-free divisor of the actual
binary root. A divisor exceeding one cannot belong to two selected factors. -/
theorem values {u : Nat} (rs : List Nat) (uOdd : u%2=1) (no25 : ¬25 ∣ 4^u+1)
    (indices : ∀ r ∈ rs, r%2=1 ∧ 5≤r ∧ r∣u)
    (coprime : ∀ r ∈ rs, ∀ s ∈ rs, r≠s → Nat.gcd r s=1) :
    (∀ i ∈ allIds rs, 1<value i) ∧
    (∀ i ∈ allIds rs, value i ∣ 4^u+1) ∧
    (∀ i ∈ allIds rs, ¬5∣value i) ∧
    (∀ i ∈ allIds rs, ∀ j ∈ allIds rs, ∀ q, 1<q → q ∣ value i → q ∣ value j → i=j) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,large,_⟩ := indices _ (index_mem hi)
    have pair := pair_large (m:=(i/2)/2) (by omega)
    unfold value
    split <;> first | exact pair.1 | exact pair.2
  · intro i hi
    obtain ⟨odd,_,dv⟩ := indices _ (index_mem hi)
    exact Nat.dvd_trans (value_dvd odd) (Nat.dvd_trans
      (Nat.div_dvd_of_dvd (Repeated41SectorGCD.five_dvd odd)) (binary_divisor uOdd dv))
  · intro i hi
    obtain ⟨odd,_,dv⟩ := indices _ (index_mem hi)
    have exp : 2*((i/2)/2)+1 = i/2 := by omega
    have no : ¬25 ∣ 4^(2*((i/2)/2)+1)+1 := by
      rw [exp]
      exact fun h => no25 (Nat.dvd_trans h (binary_divisor uOdd dv))
    have pair := pair_nofive _ no
    unfold value
    split <;> first | exact pair.1 | exact pair.2
  · intro i hi j hj q hq di dj
    obtain ⟨oi,_,_⟩ := indices _ (index_mem hi)
    obtain ⟨oj,_,_⟩ := indices _ (index_mem hj)
    by_cases same : i/2=j/2
    · exact same_index same hq di dj
    · have neq := Repeated41SectorGCD.stripped_disjoint oi oj
        (coprime _ (index_mem hi) _ (index_mem hj) same) hq (Nat.dvd_trans di (value_dvd oi))
      exact False.elim (neq (Nat.dvd_trans dj (value_dvd oj)))

end Repeated41SectorValues
#print axioms Repeated41SectorValues.binary_divisor
#print axioms Repeated41SectorValues.values
