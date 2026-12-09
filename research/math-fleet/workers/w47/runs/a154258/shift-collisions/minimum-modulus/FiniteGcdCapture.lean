import FiniteDivisibilityProfiles

namespace A154258.FiniteGcdCapture

open FiniteDivisibilityProfiles

variable {ι κ : Type*} [DecidableEq ι]

/-- A finite set closed under gcd with the indexed values contains every selected gcd. -/
theorem gcd_mem_of_closed
    (indices : Finset ι) (value : ι → Nat) (closure : Finset Nat)
    (zero : 0 ∈ closure)
    (closed : ∀ index ∈ indices, ∀ divisor ∈ closure,
      Nat.gcd (value index) divisor ∈ closure)
    (selected : Finset ι) (subset : selected ⊆ indices) :
    selected.gcd value ∈ closure := by
  revert subset
  induction selected using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.gcd_empty] using zero
  | @insert index selected outside ih =>
      intro included
      have index_member : index ∈ indices := included (Finset.mem_insert_self index selected)
      have selected_subset : selected ⊆ indices :=
        fun other member => included (Finset.mem_insert_of_mem member)
      rw [Finset.gcd_insert]
      exact closed index index_member _ (ih selected_subset)

/-- A prime exceeds every positive factor in a finite product. -/
theorem prime_not_dvd_small_product {prime : Nat} (is_prime : prime.Prime)
    (factors : List Nat)
    (small : ∀ factor ∈ factors, 0 < factor ∧ factor < prime) :
    ¬ prime ∣ factors.prod := by
  revert small
  induction factors with
  | nil =>
      intro _ divides
      have bound : prime ≤ 1 := Nat.le_of_dvd (by decide) divides
      have lower := is_prime.two_le
      omega
  | cons factor rest ih =>
      intro bounds
      have first : ¬ prime ∣ factor := by
        intro divides
        have size := bounds factor (by simp)
        exact (not_le_of_gt size.2) (Nat.le_of_dvd size.1 divides)
      have remaining : ∀ other ∈ rest, 0 < other ∧ other < prime :=
        fun other member => bounds other (List.mem_cons_of_mem factor member)
      simpa only [List.prod_cons] using is_prime.not_dvd_mul first (ih remaining)

/-- A multiplication witness suffices to remove every recorded small factor. -/
theorem prime_dvd_factor_witness_iff
    {prime original residual : Nat} (is_prime : prime.Prime)
    (factors : List Nat) (factorization : original = factors.prod * residual)
    (small : ∀ factor ∈ factors, 0 < factor ∧ factor < prime) :
    prime ∣ original ↔ prime ∣ residual :=
  prime_dvd_stripped_iff is_prime factorization
    (prime_not_dvd_small_product is_prime factors small)

/-- A class containing three indices includes a positive residual away from its anchor. -/
theorem class_gcd_gt_one_of_large
    (indices : Finset ι) (value : ι → Nat) (anchor : ι) {prime : Nat}
    (is_prime : prime.Prime)
    (only_zero : ∀ index ∈ indices, value index = 0 → index = anchor)
    (large : 2 < (indices.filter (fun index => prime ∣ value index)).card) :
    1 < (indices.filter (fun index => prime ∣ value index)).gcd value := by
  have more_than_one :
      1 < (indices.filter (fun index => prime ∣ value index)).card := by omega
  obtain ⟨index, member, different⟩ := Finset.exists_mem_ne more_than_one anchor
  obtain ⟨in_indices, divides⟩ := Finset.mem_filter.mp member
  apply class_gcd_gt_one indices value is_prime.one_lt
  refine ⟨index, in_indices, divides, ?_⟩
  intro zero
  exact different (only_zero index in_indices zero)

/-- A finite closed gcd table captures every large prime-divisibility class. -/
theorem prime_class_captured [DecidableEq κ]
    (indices : Finset ι) (value : ι → Nat) (anchor : ι)
    (closure : Finset Nat) (allowed : Finset κ)
    (mask : κ → Finset ι) (label : κ → Int)
    (zero : 0 ∈ closure)
    (closed : ∀ index ∈ indices, ∀ divisor ∈ closure,
      Nat.gcd (value index) divisor ∈ closure)
    (only_zero : ∀ index ∈ indices, value index = 0 → index = anchor)
    (captures : ∀ divisor ∈ closure, 1 < divisor →
      2 < (indices.filter (fun index => divisor ∣ value index)).card →
      ∃ choice ∈ allowed, label choice < 0 ∧
        indices.filter (fun index => divisor ∣ value index) = mask choice)
    {prime : Nat} (is_prime : prime.Prime)
    (large : 2 < (indices.filter (fun index => prime ∣ value index)).card) :
    ∃ choice ∈ allowed, label choice < 0 ∧
      indices.filter (fun index => prime ∣ value index) = mask choice := by
  let selected := indices.filter (fun index => prime ∣ value index)
  let divisor := selected.gcd value
  have member : divisor ∈ closure :=
    gcd_mem_of_closed indices value closure zero closed selected (Finset.filter_subset _ _)
  have greater : 1 < divisor :=
    class_gcd_gt_one_of_large indices value anchor is_prime only_zero large
  have same : selected = indices.filter (fun index => divisor ∣ value index) :=
    class_eq_gcd_profile indices value prime
  have profile_large : 2 < (indices.filter (fun index => divisor ∣ value index)).card := by
    rw [← same]
    exact large
  obtain ⟨choice, permitted, negative, exact_mask⟩ :=
    captures divisor member greater profile_large
  exact ⟨choice, permitted, negative, same.trans exact_mask⟩

/-- Recorded factors transfer arbitrary large-prime residue classes to the finite gcd table. -/
theorem residue_class_captured [DecidableEq κ]
    (indices : Finset ι) (values residual : ι → Nat) (anchor : ι)
    (factors : ι → List Nat) (cutoff : Nat)
    (closure : Finset Nat) (allowed : Finset κ)
    (mask : κ → Finset ι) (label : κ → Int)
    (factorizations : ∀ index ∈ indices,
      ((values anchor : Int) - (values index : Int)).natAbs =
        (factors index).prod * residual index)
    (bounds : ∀ index ∈ indices, ∀ factor ∈ factors index,
      0 < factor ∧ factor < cutoff)
    (zero : 0 ∈ closure)
    (closed : ∀ index ∈ indices, ∀ divisor ∈ closure,
      Nat.gcd (residual index) divisor ∈ closure)
    (only_zero : ∀ index ∈ indices, residual index = 0 → index = anchor)
    (captures : ∀ divisor ∈ closure, 1 < divisor →
      2 < (indices.filter (fun index => divisor ∣ residual index)).card →
      ∃ choice ∈ allowed, label choice < 0 ∧
        indices.filter (fun index => divisor ∣ residual index) = mask choice)
    {prime : Nat} (is_prime : prime.Prime) (large_prime : cutoff ≤ prime)
    (large_class :
      2 < (indices.filter (fun index => values index % prime = values anchor % prime)).card) :
    ∃ choice ∈ allowed, label choice < 0 ∧
      indices.filter (fun index => values index % prime = values anchor % prime) = mask choice := by
  have preserved : ∀ index ∈ indices,
      values index % prime = values anchor % prime ↔ prime ∣ residual index := by
    intro index member
    apply (residue_iff_dvd_difference prime (values index) (values anchor)).trans
    apply prime_dvd_factor_witness_iff is_prime (factors index) (factorizations index member)
    intro factor factor_member
    have bound := bounds index member factor factor_member
    exact ⟨bound.1, lt_of_lt_of_le bound.2 large_prime⟩
  have same :
      indices.filter (fun index => values index % prime = values anchor % prime) =
        indices.filter (fun index => prime ∣ residual index) := by
    ext index
    simp only [Finset.mem_filter]
    exact and_congr_right (fun member => preserved index member)
  have residual_large :
      2 < (indices.filter (fun index => prime ∣ residual index)).card := by
    rw [← same]
    exact large_class
  obtain ⟨choice, permitted, negative, exact_mask⟩ :=
    prime_class_captured indices residual anchor closure allowed mask label zero closed
      only_zero captures is_prime residual_large
  exact ⟨choice, permitted, negative, same.trans exact_mask⟩

#print axioms gcd_mem_of_closed
#print axioms prime_not_dvd_small_product
#print axioms prime_dvd_factor_witness_iff
#print axioms class_gcd_gt_one_of_large
#print axioms prime_class_captured
#print axioms residue_class_captured

end A154258.FiniteGcdCapture
