import FiniteGcdCapture

namespace A154258.CanonicalGcdCapture

open FiniteDivisibilityProfiles FiniteGcdCapture

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A support containing the complete prime class suffices for its gcd closure. -/
theorem prime_class_captured
    (indices support : Finset ι) (value : ι → Nat) (anchor : ι)
    (closure : Finset Nat) (allowed : Finset κ)
    (mask : κ → Finset ι) (label : κ → Int)
    (zero : 0 ∈ closure)
    (closed : ∀ index ∈ support, ∀ divisor ∈ closure,
      Nat.gcd (value index) divisor ∈ closure)
    (only_zero : ∀ index ∈ indices, value index = 0 → index = anchor)
    (captures : ∀ divisor ∈ closure, 1 < divisor →
      indices.filter (fun index => divisor ∣ value index) ⊆ support →
      2 < (indices.filter (fun index => divisor ∣ value index)).card →
      ∃ choice ∈ allowed, label choice < 0 ∧
        indices.filter (fun index => divisor ∣ value index) = mask choice)
    {prime : Nat} (is_prime : prime.Prime)
    (supported : indices.filter (fun index => prime ∣ value index) ⊆ support)
    (large : 2 < (indices.filter (fun index => prime ∣ value index)).card) :
    ∃ choice ∈ allowed, label choice < 0 ∧
      indices.filter (fun index => prime ∣ value index) = mask choice := by
  let selected := indices.filter (fun index => prime ∣ value index)
  let divisor := selected.gcd value
  have member : divisor ∈ closure :=
    gcd_mem_of_closed support value closure zero closed selected supported
  have greater : 1 < divisor :=
    class_gcd_gt_one_of_large indices value anchor is_prime only_zero large
  have same : selected = indices.filter (fun index => divisor ∣ value index) :=
    class_eq_gcd_profile indices value prime
  have divisor_supported :
      indices.filter (fun index => divisor ∣ value index) ⊆ support := by
    rw [← same]
    exact supported
  have divisor_large : 2 < (indices.filter (fun index => divisor ∣ value index)).card := by
    rw [← same]
    exact large
  obtain ⟨choice, permitted, negative, exact_mask⟩ :=
    captures divisor member greater divisor_supported divisor_large
  exact ⟨choice, permitted, negative, same.trans exact_mask⟩

/-- Factor witnesses and a supported anchor transfer the exact full residue class. -/
theorem residue_class_captured
    (indices support : Finset ι) (values residual : ι → Nat) (anchor : ι)
    (factors : ι → List Nat) (cutoff : Nat)
    (closure : Finset Nat) (allowed : Finset κ)
    (mask : κ → Finset ι) (label : κ → Int)
    (factorizations : ∀ index ∈ indices,
      ((values anchor : Int) - (values index : Int)).natAbs =
        (factors index).prod * residual index)
    (bounds : ∀ index ∈ indices, ∀ factor ∈ factors index,
      0 < factor ∧ factor < cutoff)
    (zero : 0 ∈ closure)
    (closed : ∀ index ∈ support, ∀ divisor ∈ closure,
      Nat.gcd (residual index) divisor ∈ closure)
    (only_zero : ∀ index ∈ indices, residual index = 0 → index = anchor)
    (captures : ∀ divisor ∈ closure, 1 < divisor →
      indices.filter (fun index => divisor ∣ residual index) ⊆ support →
      2 < (indices.filter (fun index => divisor ∣ residual index)).card →
      ∃ choice ∈ allowed, label choice < 0 ∧
        indices.filter (fun index => divisor ∣ residual index) = mask choice)
    {prime : Nat} (is_prime : prime.Prime) (large_prime : cutoff ≤ prime)
    (supported :
      indices.filter (fun index => values index % prime = values anchor % prime) ⊆ support)
    (large :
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
  have residual_supported :
      indices.filter (fun index => prime ∣ residual index) ⊆ support := by
    rw [← same]
    exact supported
  have residual_large :
      2 < (indices.filter (fun index => prime ∣ residual index)).card := by
    rw [← same]
    exact large
  obtain ⟨choice, permitted, negative, exact_mask⟩ :=
    prime_class_captured indices support residual anchor closure allowed mask label
      zero closed only_zero captures is_prime residual_supported residual_large
  exact ⟨choice, permitted, negative, same.trans exact_mask⟩

/-- Distinct generators cover the strict suffix while the anchor contributes zero. -/
theorem suffix_closed_of_generators
    (indices : Finset Nat) (residual : Nat → Nat) (anchor : Nat)
    (generators closure : Finset Nat)
    (anchor_zero : residual anchor = 0)
    (enumerates : ∀ index ∈ indices, anchor < index → residual index ∈ generators)
    (closed : ∀ value ∈ generators, ∀ divisor ∈ closure,
      Nat.gcd value divisor ∈ closure) :
    ∀ index ∈ indices.filter (fun index => anchor ≤ index), ∀ divisor ∈ closure,
      Nat.gcd (residual index) divisor ∈ closure := by
  intro index member divisor in_closure
  obtain ⟨in_indices, lower⟩ := Finset.mem_filter.mp member
  by_cases equal : index = anchor
  · simpa only [equal, anchor_zero, Nat.gcd_zero_left] using in_closure
  · have strict : anchor < index := by omega
    exact closed (residual index) (enumerates index in_indices strict) divisor in_closure

#print axioms prime_class_captured
#print axioms residue_class_captured
#print axioms suffix_closed_of_generators

end A154258.CanonicalGcdCapture
