module

public import FormalConjectures.ErdosProblems.«647»
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.ModEq

/-!
# Exact shift adapter and finite divisor certificates for Erdős 647

These helpers retain the canonical supremum and divisor-count definitions.
They do not prove or refute the full existence question.
-/

@[expose] public section

namespace W13Erdos647

open ArithmeticFunction.sigma

/-- The exact inequality in the canonical Erdős 647 existence question. -/
def Good (n : ℕ) : Prop :=
  (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2

/-- Reflecting `m < n` to the positive shift `k = n - m` preserves the full condition.
The equivalence also holds at zero, where both sides are vacuous. -/
theorem good_iff_shift (n : ℕ) :
    Good n ↔ ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2 := by
  rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove]
  constructor
  · intro h k hk hkn
    have hlt : n - k < n := by omega
    have hm := h ⟨n - k, hlt⟩
    change n - k + σ 0 (n - k) ≤ n + 2 at hm
    omega
  · intro h m
    have hk : 0 < n - (m : ℕ) := by omega
    have hkn : n - (m : ℕ) ≤ n := Nat.sub_le _ _
    have hm := h (n - (m : ℕ)) hk hkn
    have hsub : n - (n - (m : ℕ)) = (m : ℕ) := by omega
    rw [hsub] at hm
    omega

/-- A failed supremum inequality has one exact shifted witness. -/
theorem not_good_iff_exists_shift (n : ℕ) :
    ¬ Good n ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ k + 2 < σ 0 (n - k) := by
  rw [good_iff_shift]
  simp only [not_forall, exists_prop, not_le]

/-- A finite set of divisors and its distinct complementary divisors give a lower bound. -/
theorem two_mul_card_le_divisors_card_of_disjoint
    {m : ℕ} (hm : m ≠ 0) (s : Finset ℕ)
    (hdiv : ∀ d ∈ s, d ∣ m)
    (hdisjoint : Disjoint s (s.image fun d => m / d)) :
    2 * s.card ≤ m.divisors.card := by
  have hsubset : s ∪ s.image (fun d => m / d) ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_divisors.mpr ⟨hdiv d hd, hm⟩
    · rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv a ha), hm⟩
  have hcard : (s.image fun d => m / d).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm (hdiv a ha) (hdiv b hb)).mp hab
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, hcard] at hle
  omega

/-- If all listed divisors are at most `B` and `B² < m`, their complements are
strictly above `B`, so every listed divisor contributes two distinct divisors. -/
theorem two_mul_card_le_divisors_card_of_sq_lt
    {m B : ℕ} (s : Finset ℕ) (hm : B ^ 2 < m)
    (hdiv : ∀ d ∈ s, d ∣ m) (hbound : ∀ d ∈ s, d ≤ B) :
    2 * s.card ≤ m.divisors.card := by
  have hm0 : m ≠ 0 := by omega
  apply two_mul_card_le_divisors_card_of_disjoint hm0 s hdiv
  apply Finset.disjoint_left.mpr
  intro d hd himage
  rcases Finset.mem_image.mp himage with ⟨a, ha, rfl⟩
  have hlarge : B < m / a := by
    apply (Nat.lt_div_iff_mul_lt' (hdiv a ha) B).mpr
    calc
      a * B ≤ B * B := Nat.mul_le_mul_right B (hbound a ha)
      _ < m := by simpa [pow_two] using hm
  exact (Nat.not_le_of_gt hlarge) (hbound (m / a) hd)

/-- A strict finite divisor certificate at one positive shift rules out `Good n`. -/
theorem not_good_of_shift_certificate
    {n k B : ℕ} (s : Finset ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hsquare : B ^ 2 < n - k)
    (hdiv : ∀ d ∈ s, d ∣ n - k) (hbound : ∀ d ∈ s, d ≤ B)
    (hcard : k + 2 < 2 * s.card) :
    ¬ Good n := by
  intro hgood
  have hu := (good_iff_shift n).mp hgood k hk hkn
  have hl := two_mul_card_le_divisors_card_of_sq_lt s hsquare hdiv hbound
  rw [← ArithmeticFunction.sigma_zero_apply] at hl
  omega

/-- A divisibility condition at a backward shift lifts from a residue class. -/
theorem shift_divisor_of_modEq
    {n r q k d : ℕ} (hn : n ≡ r [MOD q]) (hd : d ∣ q)
    (hr : r ≡ k [MOD d]) :
    d ∣ n - k := by
  exact ((hn.of_dvd hd).trans hr).symm.dvd'

/-- A residue certificate excludes every sufficiently large member of its class.
This certifies one residue class; it makes no assumption that a finite cover exists. -/
theorem not_good_of_residue_certificate
    {n r q k B : ℕ} (s : Finset ℕ) (hn : n ≡ r [MOD q])
    (hk : 0 < k) (hkn : k ≤ n) (hsquare : B ^ 2 < n - k)
    (hmod : ∀ d ∈ s, d ∣ q) (hshift : ∀ d ∈ s, r ≡ k [MOD d])
    (hbound : ∀ d ∈ s, d ≤ B) (hcard : k + 2 < 2 * s.card) :
    ¬ Good n := by
  apply not_good_of_shift_certificate s hk hkn hsquare ?_ hbound hcard
  intro d hd
  exact shift_divisor_of_modEq hn (hmod d hd) (hshift d hd)

/-- The full canonical target has exactly the stated `Good` predicate.  This
uses only the type of the upstream question, never its placeholder proof. -/
theorem canonical_target_iff :
    (type_of% @Erdos647.erdos_647) ↔ (∃ n > 24, Good n) := Iff.rfl

/-- The complete canonical target expressed through the exact shift adapter. -/
theorem canonical_target_iff_shift :
    (type_of% @Erdos647.erdos_647) ↔
      (∃ n > 24, ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2) := by
  rw [canonical_target_iff]
  simp only [good_iff_shift]

#print axioms canonical_target_iff
#print axioms canonical_target_iff_shift

#print axioms good_iff_shift
#print axioms not_good_iff_exists_shift
#print axioms two_mul_card_le_divisors_card_of_disjoint
#print axioms two_mul_card_le_divisors_card_of_sq_lt
#print axioms not_good_of_shift_certificate
#print axioms shift_divisor_of_modEq
#print axioms not_good_of_residue_certificate

end W13Erdos647
