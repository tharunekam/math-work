import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace A154258.ThreeHit

def product : List ℕ → ℕ
  | [] => 1
  | a::xs => a * product xs

theorem prime_dvd_product {p : ℕ} (hp : p.Prime) (xs : List ℕ) :
    p ∣ product xs ↔ ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => simp [product, hp.not_dvd_one]
  | cons a xs ih =>
    constructor
    · intro h
      rcases hp.dvd_mul.mp h with ha | hxs
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨x, hx, hx'⟩ := ih.mp hxs
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
    · rintro ⟨x, hx, hx'⟩
      apply hp.dvd_mul.mpr
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact Or.inl hx'
      · exact Or.inr (ih.mpr ⟨x, hxs, hx'⟩)

/-- The batch calculation uses the full product reduced modulo the square of
the singled-out difference. Its gcd is exactly the gcd with the other factors. -/
theorem batch_remainder_gcd (d q : ℕ) (hd : 0 < d) :
    Nat.gcd d (((d*q) % (d*d))/d) = Nat.gcd d q := by
  calc
    _ = Nat.gcd d (q%d) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hd]
    _ = Nat.gcd d q := (Nat.gcd_comm _ _).trans (Nat.gcd_rec d q).symm

theorem strip_foreign_factors {p d k u : ℕ} (hp : p.Prime)
    (hk : ¬ p ∣ k) (h : d = k*u) : p ∣ d ↔ p ∣ u := by
  rw [h, hp.dvd_mul]
  exact or_iff_right hk

/-- For a sorted set of shifts, take a as the first shift, x as one later shift,
and ys as the remaining later positions. A prime occurs in this computed gcd
exactly when a, x and one of those other positions have the same residue. -/
theorem batch_anchor_iff {p a x : ℕ} (hp : p.Prime) (hx : a < x)
    (ys : List ℕ) (hys : ∀ y ∈ ys, a ≤ y) :
    let d := x-a
    let q := product (ys.map (fun y => y-a))
    p ∣ Nat.gcd d (((d*q) % (d*d))/d) ↔
      a ≡ x [MOD p] ∧ ∃ y ∈ ys, a ≡ y [MOD p] := by
  dsimp only
  rw [batch_remainder_gcd _ _ (by omega), Nat.dvd_gcd_iff,
    prime_dvd_product hp, Nat.modEq_iff_dvd' (Nat.le_of_lt hx)]
  constructor
  · rintro ⟨hx', d, hd, hd'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
    exact ⟨hx', y, hy, (Nat.modEq_iff_dvd' (hys y hy)).mpr hd'⟩
  · rintro ⟨hx', y, hy, hy'⟩
    exact ⟨hx', y-a, List.mem_map.mpr ⟨y, hy, rfl⟩,
      (Nat.modEq_iff_dvd' (hys y hy)).mp hy'⟩

end A154258.ThreeHit

#print axioms A154258.ThreeHit.batch_remainder_gcd
#print axioms A154258.ThreeHit.strip_foreign_factors
#print axioms A154258.ThreeHit.batch_anchor_iff
