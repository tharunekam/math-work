module
prelude
public import Init.Data.Nat.Coprime
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.RCases
import Init.ByCases

import Init.Grind.Ring.CommSemiringAdapter
import Init.GrindInstances.Ring.Nat
import Init.Omega

@[expose] public section
namespace Repeated41SectorPair

/-- The smaller factor in the Aurifeuillean factorization, written without subtraction of unequal products. -/
def lower (t : Nat) := 2*t*(t-1)+1
def upper (t : Nat) := lower t+4*t

/-- Any common divisor divides 4t. Since 2F₋ = 4t(t−1)+2, it also divides 2.
The oddness of F₋ then gives coprimality, even before restricting t to a power of two. -/
theorem coprime (t : Nat) : Nat.Coprime (lower t) (upper t) := by
  let d := Nat.gcd (lower t) (upper t)
  have dl : d ∣ lower t := Nat.gcd_dvd_left _ _
  have du : d ∣ lower t + 4*t := Nat.gcd_dvd_right _ _
  have gap : d ∣ 4*t := (Nat.dvd_add_iff_right dl).mpr du
  have dg : d ∣ 4*t*(t-1) := Nat.dvd_mul_right_of_dvd gap _
  have dt : d ∣ 2*lower t := Nat.dvd_mul_left_of_dvd dl _
  have eq : 2*lower t = 4*t*(t-1)+2 := by
    simp only [lower,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
  rw [eq] at dt
  have d2 : d ∣ 2 := (Nat.dvd_add_iff_right dg).mpr dt
  have bound := Nat.le_of_dvd (by decide : 0<2) d2
  change d = 1
  by_cases zero : d = 0
  · simp [zero] at d2
  · by_cases two : d = 2
    · rw [two] at dl
      have eq2 : lower t = 2*(t*(t-1))+1 := by simp [lower,Nat.mul_assoc]
      rw [eq2] at dl
      omega
    · omega

/-- The two natural factors multiply to the Aurifeuillean quartic. -/
theorem product (t : Nat) : lower t * upper t = 4*t^4+1 := by
  cases t with
  | zero => decide
  | succ t =>
    simp only [upper, lower, Nat.add_sub_cancel]
    grind only

/-- Specializing t to 2ᵐ gives the odd-index sector. -/
theorem binary_factorization (m : Nat) :
    lower (2^m) * upper (2^m) = 4^(2*m+1)+1 := by
  rw [product,Nat.pow_add,Nat.pow_one,← Nat.pow_mul]
  have eq : 2^(m*4) = (4:Nat)^(2*m) := by
    calc
      2^(m*4) = 2^(2*(2*m)) := by congr 1 <;> omega
      _ = (4:Nat)^(2*m) := Nat.pow_mul _ _ _
  rw [eq,Nat.mul_comm]

/-- Remove the one copy of five when present. -/
def strip5 (x : Nat) : Nat := if x % 5 = 0 then x / 5 else x

theorem strip5_dvd (x : Nat) : strip5 x ∣ x := by
  unfold strip5
  split
  · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero ‹_›)
  · exact Nat.dvd_refl _

private theorem coprime_five_of_not_dvd {x : Nat} (h : ¬ 5 ∣ x) : Nat.Coprime 5 x := by
  have r : x % 5 ≠ 0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
  change Nat.gcd 5 x = 1
  rw [Nat.gcd_rec]
  have cases : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases cases with e | e | e | e <;> rw [e] <;> decide

private theorem five_dvd_whole (m : Nat) : 5 ∣ 4^(2*m+1)+1 := by
  have pow16 : (4^2)^m % 5 = 1 := by
    rw [Nat.pow_mod, show 4^2 % 5 = 1 by decide, Nat.one_pow]
  have residue : 4^(2*m+1) % 5 = 4 := by
    rw [Nat.pow_add_one', Nat.pow_mul, Nat.mul_mod, pow16]
  exact Nat.dvd_of_mod_eq_zero (Nat.add_mod_eq_add_mod_right (b := 4) (d := 5) 1 residue)

private theorem exactly_one_side {x y : Nat} (co : Nat.Coprime x y) (h : 5 ∣ x*y) :
    (5 ∣ x ∧ ¬ 5 ∣ y) ∨ (¬ 5 ∣ x ∧ 5 ∣ y) := by
  by_cases hx : 5 ∣ x
  · exact Or.inl ⟨hx,fun hy => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) hx hy co⟩
  · exact Or.inr ⟨hx,(coprime_five_of_not_dvd hx).dvd_of_dvd_mul_left h⟩

/-- Exactly one original factor contributes the five. -/
theorem five_location (m : Nat) :
    (5 ∣ lower (2^m) ∧ ¬ 5 ∣ upper (2^m)) ∨
    (¬ 5 ∣ lower (2^m) ∧ 5 ∣ upper (2^m)) := by
  apply exactly_one_side (coprime _)
  rw [binary_factorization]
  exact five_dvd_whole m

theorem stripped_coprime (t : Nat) :
    Nat.Coprime (strip5 (lower t)) (strip5 (upper t)) :=
  Nat.Coprime.coprime_dvd_right (strip5_dvd _) (Nat.Coprime.coprime_dvd_left (strip5_dvd _) (coprime t))

/-- After stripping, the product is exactly the odd-index sector divided by five. -/
theorem stripped_balance (m : Nat) :
    5*(strip5 (lower (2^m))*strip5 (upper (2^m))) = 4^(2*m+1)+1 := by
  rw [← binary_factorization]
  rcases five_location m with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp only [strip5, if_pos (Nat.mod_eq_zero_of_dvd hx), if_neg (fun h => hy (Nat.dvd_of_mod_eq_zero h)), ← Nat.mul_assoc, Nat.mul_div_cancel' hx]
  · simp only [strip5, if_neg (fun h => hx (Nat.dvd_of_mod_eq_zero h)), if_pos (Nat.mod_eq_zero_of_dvd hy)]
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' hy]

theorem stripped_product (m : Nat) :
    strip5 (lower (2^m))*strip5 (upper (2^m)) = (4^(2*m+1)+1)/5 := by
  rw [← stripped_balance]
  omega

/-- Absence of a second five ensures each stripped factor is coprime to five. -/
theorem five_coprime_stripped (m : Nat) (no25 : ¬25 ∣ 4^(2*m+1)+1) :
    Nat.Coprime 5 (strip5 (lower (2^m))) ∧ Nat.Coprime 5 (strip5 (upper (2^m))) := by
  have h : ¬5 ∣ strip5 (lower (2^m))*strip5 (upper (2^m)) := by
    rintro ⟨k,hk⟩
    apply no25
    exact ⟨k,by rw [← stripped_balance, hk, ← Nat.mul_assoc]⟩
  exact ⟨coprime_five_of_not_dvd (fun hd => h (Nat.dvd_mul_right_of_dvd hd _)),
    coprime_five_of_not_dvd (fun hd => h (Nat.dvd_mul_left_of_dvd hd _))⟩

/-- Starting at m=2, both stripped factors are nontrivial, even when the sector contains 25. -/
theorem stripped_nontrivial {m : Nat} (hm : 2 ≤ m) :
    2 ≤ strip5 (lower (2^m)) ∧ 2 ≤ strip5 (upper (2^m)) := by
  have ht : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have first : 8 ≤ 2*2^m := by omega
  have next : 3 ≤ 2^m-1 := by omega
  have hprod : 8*3 ≤ 2*2^m*(2^m-1) := Nat.mul_le_mul first next
  have low : 25 ≤ lower (2^m) := by unfold lower; omega
  have high : 25 ≤ upper (2^m) := by unfold upper; omega
  have enough (x : Nat) (hx : 25 ≤ x) : 2 ≤ strip5 x := by
    unfold strip5
    split <;> omega
  exact ⟨enough _ low,enough _ high⟩

end Repeated41SectorPair
#print axioms Repeated41SectorPair.coprime
#print axioms Repeated41SectorPair.binary_factorization
#print axioms Repeated41SectorPair.five_location
#print axioms Repeated41SectorPair.stripped_coprime
#print axioms Repeated41SectorPair.stripped_balance
#print axioms Repeated41SectorPair.stripped_product
#print axioms Repeated41SectorPair.five_coprime_stripped
#print axioms Repeated41SectorPair.stripped_nontrivial
