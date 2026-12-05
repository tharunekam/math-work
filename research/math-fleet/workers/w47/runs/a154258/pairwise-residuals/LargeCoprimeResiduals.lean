import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic

/-! Large, pairwise coprime divisors on every row of a finite set of translates. -/

namespace A154258.Residual

variable {ι : Type*} [DecidableEq ι]

def outside (s : Finset ι) (r : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ s.erase i, r j

def num (s : Finset ι) (r : ι → ℕ) (i : ι) : ℕ :=
  r i / (r i).gcd (outside s r i)

private theorem dvd_outside {s : Finset ι} {i j : ι} (r : ι → ℕ)
    (hj : j ∈ s) (hne : j ≠ i) : r j ∣ outside s r i := by
  exact ⟨_, (Finset.mul_prod_erase (s.erase i) r
    (Finset.mem_erase.mpr ⟨hne, hj⟩)).symm⟩

theorem num_dvd (s : Finset ι) (r : ι → ℕ) (i : ι) : num s r i ∣ r i := by
  exact ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left (r i) (outside s r i))).symm⟩

theorem pairwise_num {s : Finset ι} {r : ι → ℕ} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hp : 0 < r i) :
    (num s r i).Coprime (num s r j) := by
  have h₁ : (r i).gcd (r j) ∣ (r i).gcd (outside s r i) :=
    Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_outside r hj (Ne.symm hne))
  have h₂ : (r i).gcd (r j) ∣ (r j).gcd (outside s r j) := by
    rw [Nat.gcd_comm (r i) (r j)]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_outside r hi hne)
  exact Nat.Coprime.of_dvd
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) h₁)
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) h₂)
    (Nat.gcd_div_gcd_div_gcd_of_pos_left hp)

private theorem gcd_prod_dvd (a : ℕ) (r : ι → ℕ) (s : Finset ι) :
    a.gcd (∏ j ∈ s, r j) ∣ ∏ j ∈ s, a.gcd (r j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
      (Nat.mul_dvd_mul_left _ ih)

private theorem translate_gcd_le {n H x y : ℕ} (hH : H ≤ n) (hx : x ≤ H)
    (hy : y ≤ H) (hne : x ≠ y) : (n - x).gcd (n - y) ≤ H := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hd := Nat.dvd_sub (Nat.gcd_dvd_left (n-x) (n-y)) (Nat.gcd_dvd_right (n-x) (n-y))
    have hpos : 0 < (n-x)-(n-y) := by omega
    exact (Nat.le_of_dvd hpos hd).trans (by omega)
  · have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n-x) (n-y)) (Nat.gcd_dvd_left (n-x) (n-y))
    have hpos : 0 < (n-y)-(n-x) := by omega
    exact (Nat.le_of_dvd hpos hd).trans (by omega)

/-- Every individual divisor obeys the same height bound, for any finite set of shifts. -/
theorem translate_height (s : Finset ℕ) {n H x : ℕ} (hx : x ∈ s) (hH : H < n)
    (hs : ∀ j ∈ s, j ≤ H) :
    n - x ≤ num s (fun j ↦ n - j) x * H ^ (s.erase x).card := by
  let r : ℕ → ℕ := fun j ↦ n - j
  have hg : (r x).gcd (outside s r x) ≤ H ^ (s.erase x).card := by
    have hd := gcd_prod_dvd (r x) r (s.erase x)
    have hpos : 0 < ∏ j ∈ s.erase x, (r x).gcd (r j) :=
      Finset.prod_pos fun j _ ↦ Nat.gcd_pos_of_pos_left _ (by
        have h := hs x hx
        dsimp [r]
        omega)
    refine (Nat.le_of_dvd hpos hd).trans ?_
    calc
      ∏ j ∈ s.erase x, (r x).gcd (r j) ≤ ∏ _j ∈ s.erase x, H :=
        Finset.prod_le_prod' fun j hj ↦
          translate_gcd_le hH.le (hs x hx) (hs j (Finset.mem_erase.mp hj).2)
            (Ne.symm (Finset.mem_erase.mp hj).1)
      _ = _ := Finset.prod_const H
  calc
    n - x = num s r x * (r x).gcd (outside s r x) :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hg

theorem nontrivial_all (s : Finset ℕ) {n H : ℕ} (hH : H < n)
    (hs : ∀ j ∈ s, j ≤ H) (hsize : ∀ j ∈ s, H ^ (s.erase j).card < n-H) :
    ∀ x ∈ s, 1 < num s (fun j ↦ n-j) x := by
  intro x hx
  have h := translate_height s hx hH hs
  have hxH := hs x hx
  have hlt := hsize x hx
  by_contra! hsmall
  have hu := Nat.mul_le_mul_right (H ^ (s.erase x).card) hsmall
  simp only [Nat.one_mul] at hu
  omega

#print axioms num_dvd
#print axioms pairwise_num
#print axioms translate_height
#print axioms nontrivial_all

end A154258.Residual
