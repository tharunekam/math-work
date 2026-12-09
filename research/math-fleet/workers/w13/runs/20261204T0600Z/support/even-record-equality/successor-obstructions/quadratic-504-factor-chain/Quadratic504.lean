import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13Quadratic504

theorem factor504 (p : ℤ) :
    76388*p^2+52-504 = 452*(13*p-1)*(13*p+1) := by ring

-- Copied from the checked W13Mod17 module; the new applications below are drafts.
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

theorem old_core_card : (512*9*7*289*113 : ℕ).divisors.card = 360 := by
  have h1 : Nat.Coprime 512 9 := by decide
  have h2 : Nat.Coprime (512*9) 7 := by decide
  have h3 : Nat.Coprime (512*9*7) 289 := by decide
  have h4 : Nat.Coprime (512*9*7*289) 113 := by decide
  rw [h4.card_divisors_mul,h3.card_divisors_mul,h2.card_divisors_mul,h1.card_divisors_mul]
  have h512 : (512 : ℕ).divisors.card = 10 := by decide
  have h9 : (9 : ℕ).divisors.card = 3 := by decide
  have h7 : (7 : ℕ).divisors.card = 2 := by decide
  have h289 : (289 : ℕ).divisors.card = 3 := by decide
  have h113 : (113 : ℕ).divisors.card = 2 := by decide
  rw [h512,h9,h7,h289,h113]

theorem old_profile_failure {m : ℕ}
    (hd : (512*9*7*289*113 : ℕ) ∣ m)
    (hs : (512*9*7*289*113 : ℕ)^2 < m) :
    506 < m.divisors.card := by
  have lower := divisor_pair_lower hd (by simpa [pow_two] using hs)
  rw [old_core_card] at lower
  omega

abbrev coreTau (a b c d : ℕ) := (a+1)*(b+1)*(c+1)*(d+1)

-- Arithmetic bridge from the two outside-prime factors in the ordinary proof.
theorem core_profiles {a b c d : ℕ} (ha : 6 ≤ a) (hb : 2 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 4*coreTau a b c d ≤ 506) :
    (a,b,c,d) ∈ ([(6,2,1,1),(6,2,1,2),(6,2,2,1),(6,3,1,1),
      (7,2,1,1),(8,2,1,1),(9,2,1,1)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  have ha' : (a+1)*3*2*2 ≤ coreTau a b c d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)
  have hb' : 7*(b+1)*2*2 ≤ coreTau a b c d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (le_refl _)) (by omega)) (by omega)
  have hc' : 7*3*(c+1)*2 ≤ coreTau a b c d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (le_refl _)) (by omega)
  have hd' : 7*3*2*(d+1) ≤ coreTau a b c d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (le_refl _)
  have hA : a ≤ 9 := by omega
  have hB : b ≤ 3 := by omega
  have hC : c ≤ 2 := by omega
  have hD : d ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num [coreTau] at *

#print axioms factor504
#print axioms old_profile_failure
#print axioms core_profiles
end W13Quadratic504
