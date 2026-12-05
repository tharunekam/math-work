import BoundedCount

namespace HouZengCertificate

open Finset OMA.S_oeis_a154404

def WitnessAt (n : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  x.1.Prime ∧ Odd x.1 ∧ 2 ≤ x.2.1 ∧ x.2.1 ≤ n + 1 ∧
    1 ≤ x.2.2 ∧ x.2.2 ≤ n ∧ x.1 + Nat.fib x.2.1 + catalan x.2.2 = n

/-- Check the counted-set inclusion once with symbolic variables. Instantiating this theorem
does not enumerate the registered input's prime range or either of its index intervals. -/
theorem count_ge_witnesses (n : ℕ) (hits : Finset (ℕ × ℕ × ℕ))
    (h : ∀ x ∈ hits, WitnessAt n x) : hits.card ≤ a n := by
  classical
  unfold a
  apply Finset.card_le_card
  rintro ⟨p, s, t⟩ hx
  obtain ⟨hp, ho, hslo, hshi, htlo, hthi, hsum⟩ := h (p, s, t) hx
  change p + Nat.fib s + catalan t = n at hsum
  have hpn : p < n + 1 := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hpn,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hslo, hshi⟩,
      Finset.mem_Icc.mpr ⟨htlo, hthi⟩⟩⟩, hp, ho, hsum⟩

end HouZengCertificate
