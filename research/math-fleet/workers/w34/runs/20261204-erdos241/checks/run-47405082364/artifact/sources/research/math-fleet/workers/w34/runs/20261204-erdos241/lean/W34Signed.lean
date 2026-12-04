import Mathlib

namespace W34Signed

/-- The exact cardinality-three uniqueness condition used in Erdos241.f. -/
def IsB3 (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) →
    (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- A signed triple whose negative entry differs from both positive entries
has a unique negative entry and unique unordered positive pair. Repetitions
within the positive pair are allowed. -/
theorem signedTriple_unique
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b c d e f : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hsum : a + b + f = d + e + c)
    (hca : c ≠ a) (hcb : c ≠ b) :
    c = f ∧
      (a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
        (d ::ₘ e ::ₘ (0 : Multiset ℕ)) := by
  have htrip :
      (f ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
        (c ::ₘ d ::ₘ e ::ₘ (0 : Multiset ℕ)) := by
    apply hB3
    · simp
    · simp
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simpa [add_assoc, add_comm, add_left_comm] using hsum
  have hcmem : c ∈ f ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by
    rw [htrip]
    simp
  have hcf : c = f := by
    simpa [hca, hcb] using hcmem
  refine ⟨hcf, ?_⟩
  rw [← hcf] at htrip
  exact (Multiset.cons_inj_right c).mp htrip

/-- Equality of unordered pairs has exactly the two usual ordered forms. -/
theorem pair_eq_cases
    {a b d e : ℕ}
    (hpair :
      (a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
        (d ::ₘ e ::ₘ (0 : Multiset ℕ))) :
    (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  have hamem : a ∈ d ::ₘ e ::ₘ (0 : Multiset ℕ) := by
    rw [← hpair]
    simp
  have ha : a = d ∨ a = e := by
    simpa using hamem
  rcases ha with had | hae
  · left
    refine ⟨had, ?_⟩
    rw [had] at hpair
    have hs :
        (b ::ₘ (0 : Multiset ℕ)) = (e ::ₘ (0 : Multiset ℕ)) :=
      (Multiset.cons_inj_right d).mp hpair
    exact (Multiset.cons_inj_left (0 : Multiset ℕ)).mp hs
  · right
    refine ⟨hae, ?_⟩
    rw [hae] at hpair
    rw [Multiset.cons_swap d e (0 : Multiset ℕ)] at hpair
    have hs :
        (b ::ₘ (0 : Multiset ℕ)) = (d ::ₘ (0 : Multiset ℕ)) :=
      (Multiset.cons_inj_right e).mp hpair
    exact (Multiset.cons_inj_left (0 : Multiset ℕ)).mp hs

/-- Sorting the positive pair removes the remaining swap ambiguity. -/
theorem signedTriple_unique_sorted
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b c d e f : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hsum : a + b + f = d + e + c)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hab : a ≤ b) (hde : d ≤ e) :
    c = f ∧ a = d ∧ b = e := by
  obtain ⟨hcf, hpair⟩ :=
    signedTriple_unique hB3 ha hb hc hd he hf hsum hca hcb
  rcases pair_eq_cases hpair with ⟨had, hbe⟩ | ⟨hae, hbd⟩
  · exact ⟨hcf, had, hbe⟩
  · exact ⟨hcf, by omega, by omega⟩

/-- Integer-valued signed representations of a point outside A are unique. -/
theorem signedTriple_unique_of_outside
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b c d e f : ℕ} {x : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hx : ∀ n ∈ A, x ≠ (n : ℤ))
    (hrep : (a : ℤ) + (b : ℤ) - (c : ℤ) = x)
    (hrep' : (d : ℤ) + (e : ℤ) - (f : ℤ) = x) :
    c = f ∧
      (a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
        (d ::ₘ e ::ₘ (0 : Multiset ℕ)) := by
  have hca : c ≠ a := by
    intro h
    apply hx b hb
    omega
  have hcb : c ≠ b := by
    intro h
    apply hx a ha
    omega
  have hsum : a + b + f = d + e + c := by
    omega
  exact signedTriple_unique hB3 ha hb hc hd he hf hsum hca hcb

/-- A nondegenerate signed triple cannot return to the original set. -/
theorem signedTriple_ne_mem
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b c y : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hy : y ∈ A)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (a : ℤ) + (b : ℤ) - (c : ℤ) ≠ (y : ℤ) := by
  intro heq
  have hsum : a + b + c = y + c + c := by omega
  obtain ⟨_, hpair⟩ :=
    signedTriple_unique hB3 ha hb hc hy hc hc hsum hca hcb
  have hcmem : c ∈ a ::ₘ b ::ₘ (0 : Multiset ℕ) := by
    rw [hpair]
    simp
  simpa [hca, hcb] using hcmem

end W34Signed
