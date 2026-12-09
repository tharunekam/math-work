import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace A154258.FiniteDivisibilityProfiles

/-- The finite gcd closure used by the arbitrary-prime profile enumerator. -/
def gcdValues : List Nat → Finset Nat
  | [] => {0}
  | a :: rest =>
      let previous := gcdValues rest
      previous ∪ previous.image (Nat.gcd a)

/-- Every selected gcd occurs in the iterative closure, including the empty gcd. -/
theorem selected_gcd_mem (values : List Nat) (predicate : Nat → Prop)
    [DecidablePred predicate] :
    (values.toFinset.filter predicate).gcd id ∈ gcdValues values := by
  induction values with
  | nil => simp [gcdValues]
  | cons a rest ih =>
      by_cases selected : predicate a
      · rw [List.toFinset_cons, Finset.filter_insert, if_pos selected, Finset.gcd_insert]
        change Nat.gcd a _ ∈ gcdValues (a :: rest)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ih, rfl⟩)
      · rw [List.toFinset_cons, Finset.filter_insert, if_neg selected]
        exact Finset.mem_union_left _ ih

variable {ι : Type*}

/-- A divisor's exact class is recovered by the gcd of all values in that class. -/
theorem class_eq_gcd_profile [DecidableEq ι] (indices : Finset ι) (value : ι → Nat) (q : Nat) :
    let hits := indices.filter (fun i => q ∣ value i)
    hits = indices.filter (fun i => hits.gcd value ∣ value i) := by
  dsimp only
  have divides_gcd : q ∣ (indices.filter (fun i => q ∣ value i)).gcd value := by
    apply Finset.dvd_gcd
    intro i member
    exact (Finset.mem_filter.mp member).2
  ext i
  constructor
  · intro member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1,
      Finset.gcd_dvd member⟩
  · intro member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1,
      divides_gcd.trans (Finset.mem_filter.mp member).2⟩

/-- The exact indexed class has a representative in the computable gcd closure. -/
theorem indexed_gcd_mem [DecidableEq ι] (indices : Finset ι) (value : ι → Nat) (q : Nat)
    (values : List Nat) (enumerates : values.toFinset = indices.image value) :
    (indices.filter (fun i => q ∣ value i)).gcd value ∈ gcdValues values := by
  have member := selected_gcd_mem values (fun x => q ∣ x)
  rw [enumerates, Finset.filter_image, Finset.gcd_image] at member
  simpa only [Function.comp_def, id_eq] using member

/-- A nonzero member and a divisor greater than one exclude gcd zero and one. -/
theorem class_gcd_gt_one [DecidableEq ι] (indices : Finset ι) (value : ι → Nat) {q : Nat}
    (large : 1 < q) (witness : ∃ i ∈ indices, q ∣ value i ∧ value i ≠ 0) :
    1 < (indices.filter (fun i => q ∣ value i)).gcd value := by
  obtain ⟨i, member, divides, nonzero⟩ := witness
  have gcd_nonzero : (indices.filter (fun i => q ∣ value i)).gcd value ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨i, Finset.mem_filter.mpr ⟨member, divides⟩, nonzero⟩
  have divides_gcd : q ∣ (indices.filter (fun i => q ∣ value i)).gcd value := by
    apply Finset.dvd_gcd
    intro j selected
    exact (Finset.mem_filter.mp selected).2
  exact lt_of_lt_of_le large (Nat.le_of_dvd (Nat.pos_of_ne_zero gcd_nonzero) divides_gcd)

/-- This form works uniformly for differences of either sign. -/
theorem residue_iff_dvd_difference (q a b : Nat) :
    a % q = b % q ↔ q ∣ ((b : Int) - (a : Int)).natAbs := by
  change Nat.ModEq q a b ↔ _
  rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

/-- Removing factors coprime to the selected prime preserves its divisibility class. -/
theorem prime_dvd_stripped_iff {p original removed stripped : Nat} (prime : p.Prime)
    (factorization : original = removed * stripped) (avoids : ¬ p ∣ removed) :
    p ∣ original ↔ p ∣ stripped := by
  rw [factorization, prime.dvd_mul]
  simp only [avoids, false_or]

/-- Exact classes are retained after any divisibility-preserving stripping step. -/
theorem stripped_residue_profile [DecidableEq ι] (indices : Finset ι) (value stripped : ι → Nat)
    (anchor q : Nat)
    (preserves : ∀ i ∈ indices,
      q ∣ ((anchor : Int) - (value i : Int)).natAbs ↔ q ∣ stripped i) :
    let hits := indices.filter (fun i => value i % q = anchor % q)
    hits = indices.filter (fun i => hits.gcd stripped ∣ stripped i) := by
  dsimp only
  have classes :
      indices.filter (fun i => value i % q = anchor % q) =
        indices.filter (fun i => q ∣ stripped i) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨member, equal⟩
      exact ⟨member, (preserves i member).mp
        ((residue_iff_dvd_difference q (value i) anchor).mp equal)⟩
    · rintro ⟨member, divides⟩
      exact ⟨member, (residue_iff_dvd_difference q (value i) anchor).mpr
        ((preserves i member).mpr divides)⟩
  rw [classes]
  exact class_eq_gcd_profile indices stripped q

/-- Repeated division with a finite fuel bound; zero and bases at most one stop immediately. -/
def stripPowersWithFuel (q : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
      if n = 0 then 0
      else if 1 < q ∧ q ∣ n then stripPowersWithFuel q fuel (n / q)
      else n

theorem prime_dvd_stripPowersWithFuel_iff {p q : Nat} (prime : p.Prime)
    (avoids : ¬ p ∣ q) (fuel n : Nat) :
    p ∣ stripPowersWithFuel q fuel n ↔ p ∣ n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
      by_cases zero : n = 0
      · simp [stripPowersWithFuel, zero]
      · by_cases step : 1 < q ∧ q ∣ n
        · rw [stripPowersWithFuel, if_neg zero, if_pos step, ih]
          have factorization : n = q * (n / q) := by
            simpa only [Nat.mul_comm] using (Nat.div_mul_cancel step.2).symm
          exact (prime_dvd_stripped_iff prime factorization avoids).symm
        · rw [stripPowersWithFuel, if_neg zero, if_neg step]

/-- Apply the actual finite sequence of small-factor removals to a difference. -/
def stripFactors : List Nat → Nat → Nat
  | [], n => n
  | q :: rest, n => stripFactors rest (stripPowersWithFuel q n n)

theorem prime_dvd_stripFactors_iff {p : Nat} (prime : p.Prime)
    (factors : List Nat) (n : Nat) (avoids : ∀ q ∈ factors, ¬ p ∣ q) :
    p ∣ stripFactors factors n ↔ p ∣ n := by
  induction factors generalizing n with
  | nil => rfl
  | cons q rest ih =>
      have avoids_head : ¬ p ∣ q := avoids q (by simp)
      have avoids_tail : ∀ r ∈ rest, ¬ p ∣ r :=
        fun r member => avoids r (List.mem_cons_of_mem q member)
      change p ∣ stripFactors rest (stripPowersWithFuel q n n) ↔ p ∣ n
      exact (ih _ avoids_tail).trans
        (prime_dvd_stripPowersWithFuel_iff prime avoids_head n n)

/-- Every prime exceeding the removed positive factors retains its exact class. -/
theorem prime_dvd_strip_small_factors_iff {p : Nat} (prime : p.Prime)
    (factors : List Nat) (n : Nat)
    (small : ∀ q ∈ factors, 0 < q ∧ q < p) :
    p ∣ stripFactors factors n ↔ p ∣ n := by
  apply prime_dvd_stripFactors_iff prime
  intro q member divides
  have bounds := small q member
  exact (not_le_of_gt bounds.2) (Nat.le_of_dvd bounds.1 divides)

/-- The finite gcd construction captures residue classes for primes of arbitrary size. -/
theorem residue_profile_after_small_factors [DecidableEq ι] (indices : Finset ι) (value : ι → Nat)
    (anchor : Nat) {p : Nat} (prime : p.Prime) (factors : List Nat)
    (small : ∀ q ∈ factors, 0 < q ∧ q < p) :
    let differences := fun i => stripFactors factors
      (((anchor : Int) - (value i : Int)).natAbs)
    let hits := indices.filter (fun i => value i % p = anchor % p)
    hits = indices.filter (fun i => hits.gcd differences ∣ differences i) := by
  apply stripped_residue_profile
  intro i _
  exact (prime_dvd_strip_small_factors_iff prime factors _ small).symm

#print axioms selected_gcd_mem
#print axioms class_eq_gcd_profile
#print axioms indexed_gcd_mem
#print axioms class_gcd_gt_one
#print axioms residue_iff_dvd_difference
#print axioms prime_dvd_stripped_iff
#print axioms stripped_residue_profile

#print axioms prime_dvd_stripPowersWithFuel_iff
#print axioms prime_dvd_stripFactors_iff
#print axioms prime_dvd_strip_small_factors_iff
#print axioms residue_profile_after_small_factors

end A154258.FiniteDivisibilityProfiles
