import Mathlib

namespace A154258.CoprimeLargeParts

variable {ι : Type*} [DecidableEq ι]

def overlap (r : ι → ℕ) (S : Finset ι) (i : ι) : ℕ :=
  (r i).gcd (∏ j ∈ S.erase i, r j)

def cofactor (r : ι → ℕ) (S : Finset ι) (i : ι) : ℕ := r i / overlap r S i

theorem reconstruct (r : ι → ℕ) (S : Finset ι) (i : ι) :
    cofactor r S i * overlap r S i = r i :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem cofactor_dvd_quotient {a b z : ℕ} (hb : b ∣ z) :
    a / a.gcd z ∣ a / a.gcd b := by
  apply Nat.dvd_div_of_mul_dvd_left
  have h : a.gcd b ∣ a.gcd z := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hb)
  calc
    a.gcd b * (a/a.gcd z) ∣ a.gcd z * (a/a.gcd z) := mul_dvd_mul h dvd_rfl
    _ = a := by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem coprime_quotients {a b : ℕ} (ha : 0<a) :
    (a/a.gcd b).Coprime (b/a.gcd b) := by
  change Nat.gcd _ _ = 1
  rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)]
  exact Nat.div_self (Nat.gcd_pos_of_pos_left _ ha)

theorem pairwise_coprime (r : ι → ℕ) (S : Finset ι)
    {i j : ι} (hi : i∈S) (hj : j∈S) (ne : i≠j) (pos : 0<r i) :
    (cofactor r S i).Coprime (cofactor r S j) := by
  have dij := Finset.dvd_prod_of_mem r (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩ : j ∈ S.erase i)
  have dji := Finset.dvd_prod_of_mem r (Finset.mem_erase.mpr ⟨ne,hi⟩ : i ∈ S.erase j)
  have left : cofactor r S i ∣ r i / (r i).gcd (r j) := cofactor_dvd_quotient dij
  have right : cofactor r S j ∣ r j / (r i).gcd (r j) := by
    rw [Nat.gcd_comm (r i) (r j)]
    exact cofactor_dvd_quotient dji
  exact Nat.Coprime.coprime_dvd_right right
    (Nat.Coprime.coprime_dvd_left left (coprime_quotients pos))

theorem prime_occurs_once (r : ι → ℕ) (S : Finset ι) {i j : ι} {p : ℕ} (hp : p.Prime)
    (hi : i∈S) (hj : j∈S) (hpos : 0<r i)
    (one : p ∣ cofactor r S i) (two : p ∣ cofactor r S j) : i=j := by
  by_contra ne
  have hc := pairwise_coprime r S hi hj ne hpos
  have dv := Nat.dvd_gcd one two
  rw [hc.gcd_eq_one] at dv
  exact hp.not_dvd_one dv

theorem gcd_le_gap {a b H : ℕ} (h : a<b) (gap : b-a≤H) : a.gcd b≤H := by
  have dv : a.gcd b ∣ b-a := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  exact (Nat.le_of_dvd (by omega) dv).trans gap

theorem gcd_product_le (x Y : ℕ) (hx : 0<x) (S : Finset ι) (r : ι → ℕ)
    (small : ∀ i ∈ S, x.gcd (r i) ≤ Y) : x.gcd (∏ i ∈ S, r i) ≤ Y^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have left := small i (Finset.mem_insert_self i S)
    have right := ih (fun j hj => small j (Finset.mem_insert_of_mem hj))
    have d := Nat.gcd_mul_right_dvd_mul_gcd x (r i) (∏ j ∈ S, r j)
    have pos := Nat.mul_pos (Nat.gcd_pos_of_pos_left (r i) hx)
      (Nat.gcd_pos_of_pos_left (∏ j ∈ S, r j) hx)
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    exact (Nat.le_of_dvd pos d).trans (by simpa only [Nat.mul_comm Y] using Nat.mul_le_mul left right)

theorem overlap_bound (r : ι → ℕ) (S : Finset ι) (i : ι) (Y : ℕ)
    (positive : 0<r i) (gap : ∀ j ∈ S.erase i,
      (r i < r j ∧ r j-r i≤Y) ∨ (r j<r i ∧ r i-r j≤Y)) :
    overlap r S i ≤ Y^(S.erase i).card := by
  apply gcd_product_le _ _ positive
  intro j hj
  rcases gap j hj with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact gcd_le_gap lo hi
  · rw [Nat.gcd_comm]
    exact gcd_le_gap lo hi

end A154258.CoprimeLargeParts
