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

variable {ι : Type*} [DecidableEq ι]

/-- A divisor's exact class is recovered by the gcd of all values in that class. -/
theorem class_eq_gcd_profile (indices : Finset ι) (value : ι → Nat) (q : Nat) :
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
theorem indexed_gcd_mem (indices : Finset ι) (value : ι → Nat) (q : Nat)
    (values : List Nat) (enumerates : values.toFinset = indices.image value) :
    (indices.filter (fun i => q ∣ value i)).gcd value ∈ gcdValues values := by
  have member := selected_gcd_mem values (fun x => q ∣ x)
  rw [enumerates, Finset.filter_image, Finset.gcd_image] at member
  simpa only [Function.comp_def, id_eq] using member

/-- A nonzero member and a divisor greater than one exclude gcd zero and one. -/
theorem class_gcd_gt_one (indices : Finset ι) (value : ι → Nat) {q : Nat}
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
theorem stripped_residue_profile (indices : Finset ι) (value stripped : ι → Nat)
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

#print axioms selected_gcd_mem
#print axioms class_eq_gcd_profile
#print axioms indexed_gcd_mem
#print axioms class_gcd_gt_one
#print axioms residue_iff_dvd_difference
#print axioms prime_dvd_stripped_iff
#print axioms stripped_residue_profile

end A154258.FiniteDivisibilityProfiles
