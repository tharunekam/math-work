module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Indexing the terminal donors in the even-exponent abundance search.
The coordinates are the valuations of p+1 at 2, w and z.  A terminal is
recognized by the support of that factorization. -/
public section

namespace WitegTerminalCoverage

abbrev Exponents := ℕ × ℕ × ℕ

def exponents (w z p : ℕ) : Exponents :=
  ((p+1).factorization 2, (p+1).factorization w, (p+1).factorization z)

def value (w z : ℕ) (x : Exponents) : ℕ := 2^x.1 * w^x.2.1 * z^x.2.2

def terminal (w z p : ℕ) : Prop := (p+1).primeFactors ⊆ {2,w,z}

/-- Reconstruction uses actual prime divisors of the successor and requires
no assumed exponent representation. -/
theorem reconstruct {w z p : ℕ} (hw : 2 < w) (hz : w < z) (hp : terminal w z p) :
    p+1 = value w z (exponents w z p) := by
  have h₂w : (2 : ℕ) ≠ w := by omega
  have h₂z : (2 : ℕ) ≠ z := by omega
  have hwz : w ≠ z := by omega
  calc
    p+1 = ∏ q ∈ (p+1).primeFactors, q ^ (p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero _)
    _ = ∏ q ∈ ({2,w,z} : Finset ℕ), q ^ (p+1).factorization q := by
      apply Finset.prod_subset hp
      intro q _ hq
      have hzero : (p+1).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hq
      simp [hzero]
    _ = _ := by simp [value, exponents, h₂w, h₂z, hwz, mul_assoc]

theorem index_injOn {w z : ℕ} (hw : 2 < w) (hz : w < z) :
    Set.InjOn (exponents w z) {p | terminal w z p} := by
  intro p hp q hq h
  have hsum := (reconstruct hw hz hp).trans ((congrArg (value w z) h).trans
    (reconstruct hw hz hq).symm)
  exact Nat.succ.inj hsum

theorem positive_binary_index {w z p : ℕ} (h : 2 ∣ p+1) :
    0 < (exponents w z p).1 :=
  Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h

/-- The finite rectangle used to form the Python terminals, before sorting.
The filter argument is the source program's admissibility test. -/
def enumerated (w K I : ℕ) (possible : ℕ → Bool) : Finset ℕ :=
  (((Finset.range K).product (Finset.range (I+1))).image
    (fun x : ℕ × ℕ => 2^(x.1+1) * w^x.2 - 1)).filter (fun p => possible p = true)

/-- The alternatives implement the three disjoint strips of omitted_boxes_le.
In the last strip, a binary exponent k corresponds to geometric index k-1. -/
def omitted (K I : ℕ) (x : Exponents) : Prop :=
  0 < x.2.2 ∨ (x.2.2 = 0 ∧ I < x.2.1) ∨
    (x.2.2 = 0 ∧ x.2.1 ≤ I ∧ K < x.1)

theorem enumerated_or_omitted {w z p K I : ℕ} {possible : ℕ → Bool}
    (hw : 2 < w) (hz : w < z) (hp : terminal w z p)
    (evenSucc : 2 ∣ p+1) (accepted : possible p = true) :
    p ∈ enumerated w K I possible ∨ omitted K I (exponents w z p) := by
  let x := exponents w z p
  have hpositive : 0 < x.1 := positive_binary_index (w := w) (z := z) evenSucc
  have hrec : p+1 = value w z x := reconstruct hw hz hp
  by_cases hj : 0 < x.2.2
  · exact Or.inr (Or.inl hj)
  have hj0 : x.2.2 = 0 := by omega
  by_cases hi : I < x.2.1
  · exact Or.inr (Or.inr (Or.inl ⟨hj0, hi⟩))
  have hi' : x.2.1 ≤ I := by omega
  by_cases hk : K < x.1
  · exact Or.inr (Or.inr (Or.inr ⟨hj0, hi', hk⟩))
  left
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(x.1-1,x.2.1), ?_, ?_⟩, accepted⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · change 2 ^ (x.1 - 1 + 1) * w ^ x.2.1 - 1 = p
    have hx : x.1 - 1 + 1 = x.1 := by omega
    rw [hx]
    simp only [value, hj0, pow_zero, mul_one] at hrec
    omega

/-- No double charge is possible when summing omitted costs over a cover
of exponent triples. Any nonnegative coordinate weight can be used. -/
theorem sum_le_index_cover {w z : ℕ} (hw : 2 < w) (hz : w < z)
    (donors : Finset ℕ) (cover : Finset Exponents)
    (supported : ∀ p ∈ donors, terminal w z p)
    (covered : ∀ p ∈ donors, exponents w z p ∈ cover)
    {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (weight : Exponents → M) (nonneg : ∀ x ∈ cover, 0 ≤ weight x) :
    ∑ p ∈ donors, weight (exponents w z p) ≤ ∑ x ∈ cover, weight x := by
  calc
    _ = ∑ x ∈ donors.image (exponents w z), weight x := by
      apply Eq.symm
      apply Finset.sum_image
      intro p hp q hq hpq
      exact index_injOn hw hz (supported p hp) (supported q hq) hpq
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact covered p hp
      · exact fun x hx _ => nonneg x hx

#print axioms reconstruct
#print axioms index_injOn
#print axioms positive_binary_index
#print axioms enumerated_or_omitted
#print axioms sum_le_index_cover
end WitegTerminalCoverage
