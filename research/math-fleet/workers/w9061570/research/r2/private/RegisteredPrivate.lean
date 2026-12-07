import PrivateWindows

namespace W9061570.CompositeWindows

def initial (b : Bool) : ℕ := if b then 35730 * 10 ^ 12460 else 740 * 10 ^ 136
def slope (b : Bool) : ℕ := if b then 83338 else 199
def denominator (b : Bool) : ℕ := if b then 83339 else 2391
def coefficient (i : Bool × ℕ) : ℕ := initial i.1 * (10 ^ slope i.1) ^ i.2

theorem coefficient_pos (i : Bool × ℕ) : 0 < coefficient i := by
  rcases i with ⟨b, j⟩
  cases b <;> dsimp [coefficient, initial, slope] <;> positivity

theorem coefficient_strict (b : Bool) : StrictMono (fun j : ℕ => coefficient (b,j)) := by
  have hA : 0 < initial b := by cases b <;> dsimp [initial] <;> positivity
  have hB : 1 < (10 : ℕ) ^ slope b := by
    apply one_lt_pow₀ (by decide)
    cases b <;> decide
  intro i j h
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hB h) hA

set_option maxRecDepth 500000 in
theorem site_identity (i : Bool × ℕ) (n : ℕ) :
    denominator i.1 * registeredSite i n =
      coefficient i * (10 ^ n) ^ slope i.1 + 1 := by
  rcases i with ⟨b, j⟩
  have h : denominator b * registeredSite (b,j) n =
      initial b * (10 ^ slope b) ^ (n+j) + 1 := by
    cases b <;> apply quotient_identity <;> decide +kernel
  rw [h]
  dsimp only [coefficient, Prod.fst, Prod.snd]
  rw [pow_add, ← pow_mul, Nat.mul_comm (slope b) n]
  rw [pow_mul]
  ring

theorem site_zero {i : Bool × ℕ} {n m : ℕ} (h : m ∣ registeredSite i n) :
    (coefficient i : ZMod m) * ((10 : ZMod m) ^ n) ^ slope i.1 + 1 = 0 := by
  have hd : m ∣ coefficient i * (10 ^ n) ^ slope i.1 + 1 := by
    rw [← site_identity]
    exact h.trans (dvd_mul_left _ _)
  have hh := (ZMod.natCast_eq_zero_iff _ m).mpr hd
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    using hh

theorem same_bound {b : Bool} {i j n m : ℕ} (hne : i ≠ j)
    (hi : m ∣ registeredSite (b,i) n) (hj : m ∣ registeredSite (b,j) n) :
    m ≤ max (coefficient (b,i)) (coefficient (b,j)) := by
  have hcast := common_same_slope (site_zero hi) (site_zero hj)
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ m).mp hcast
  by_contra! h
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (le_max_left _ _) h),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (le_max_right _ _) h)] at hmod
  exact hne ((coefficient_strict b).injective hmod)

theorem mixed_bound {i j n m : ℕ}
    (hi : m ∣ registeredSite (false,i) n) (hj : m ∣ registeredSite (true,j) n) :
    m ≤ coefficient (true,j) ^ 199 + coefficient (false,i) ^ 83338 := by
  have ho : Odd 199 := ⟨99, by decide⟩
  have he : Even 83338 := ⟨41669, by decide⟩
  have hcast := common_mixed_slope ho he (site_zero hi) (site_zero hj)
  have hd : m ∣ coefficient (true,j) ^ 199 + coefficient (false,i) ^ 83338 := by
    apply (ZMod.natCast_eq_zero_iff _ m).mp
    simpa only [Nat.cast_add, Nat.cast_pow] using hcast
  have hpos : 0 < coefficient (true,j) := coefficient_pos _
  exact Nat.le_of_dvd (by positivity) hd

def collisionBound (i j : Bool × ℕ) : ℕ :=
  max (max (coefficient i) (coefficient j))
      (coefficient j ^ slope i.1 + coefficient i ^ slope j.1)

theorem bounded_collision (i j : Bool × ℕ) (n p : ℕ) (hne : i ≠ j)
    (hi : p ∣ registeredSite i n) (hj : p ∣ registeredSite j n) :
    p ≤ collisionBound i j := by
  rcases i with ⟨bi,i⟩
  rcases j with ⟨bj,j⟩
  cases bi <;> cases bj
  · exact (same_bound (fun h => hne (congrArg (fun z => (false,z)) h)) hi hj).trans
      (le_max_left _ _)
  · exact (mixed_bound hi hj).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_right _ _)
    change p ≤ coefficient (false,j) ^ 83338 + coefficient (true,i) ^ 199
    rw [Nat.add_comm]
    exact mixed_bound hj hi
  · exact (same_bound (fun h => hne (congrArg (fun z => (true,z)) h)) hi hj).trans
      (le_max_left _ _)

theorem registered_private (sites : List (Bool × ℕ)) (start step : ℕ)
    (hs : 0 < start) (ht : 0 < step) (avoid : Finset ℕ) :
    ∃ a b : ℕ, ∃ pairs : List ((Bool × ℕ) × ℕ), 0 < b ∧ pairs.map Prod.fst = sites ∧
      (pairs.map Prod.snd).Nodup ∧ ∀ e ∈ pairs, e.2.Prime ∧ e.2 ∉ avoid ∧
        ∀ k, e.2 ∣ registeredSite e.1 (start + step * (a + b * k)) ∧
          ∀ j ∈ sites, j ≠ e.1 →
            ¬ e.2 ∣ registeredSite j (start + step * (a + b * k)) := by
  apply private_suite registeredSite _ collisionBound
    (fun i j n p h _ hi hj => bounded_collision i j n p h hi hj)
    sites start step hs ht avoid
  rintro ⟨b,j⟩
  cases b
  · exact fresh_shift first_available j
  · exact fresh_shift second_available j

end W9061570.CompositeWindows
