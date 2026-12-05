import WitnessRows

/-! At a fixed sum, deleting one point removes at most two ordered representations. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates

theorem sumRep_le_after_deletions (F : Finset ℕ) (A : Set ℕ) (n : ℕ) :
    sumRep (F : Set ℕ) n ≤ sumRep A n + 2 * (F.filter fun x => x ∉ A).card := by
  classical
  let pairs (B : Set ℕ) := (Finset.HasAntidiagonal.antidiagonal n).filter
    fun p : ℕ × ℕ => p.1 ∈ B ∧ p.2 ∈ B
  have hcard (B : Set ℕ) : sumRep B n = (pairs B).card := by
    simp only [pairs, sumRep_def]
  have mem_pairs {B : Set ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs B) :
      p ∈ Finset.HasAntidiagonal.antidiagonal n ∧ p.1 ∈ B ∧ p.2 ∈ B :=
    Finset.mem_filter.mp hp
  let missing := F.filter fun x => x ∉ A
  let first := missing.image fun x => (x, n-x)
  let second := missing.image fun x => (n-x, x)
  have hcover : pairs (F : Set ℕ) ⊆ (pairs A ∪ first) ∪ second := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hd,ha,hb⟩ := mem_pairs hp
    have h : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    by_cases hA : a ∈ A
    · by_cases hB : b ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,hA,hB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨hb,hB⟩, Prod.ext (by change n-b=a; omega) rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨ha,hA⟩, Prod.ext rfl (by change n-a=b; omega)⟩))
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_union_le (pairs A ∪ first) second
  have h₃ := Finset.card_union_le (pairs A) first
  have h₄ : first.card ≤ missing.card := Finset.card_image_le
  have h₅ : second.card ≤ missing.card := Finset.card_image_le
  rw [hcard, hcard]
  change (pairs (F : Set ℕ)).card ≤ (pairs A).card + 2 * missing.card
  omega

/-- Excess in one donor row forces deletions regardless of how many points are inserted. -/
theorem forced_deletions (F : Finset ℕ) (A : Set ℕ) (n cap t : ℕ)
    (hexc : cap + 2*t ≤ sumRep (F : Set ℕ) n) (hcap : sumRep A n ≤ cap) :
    t ≤ (F.filter fun x => x ∉ A).card := by
  have h := sumRep_le_after_deletions F A n
  omega

end Erdos66Certificates

#print axioms Erdos66Certificates.sumRep_le_after_deletions
#print axioms Erdos66Certificates.forced_deletions
