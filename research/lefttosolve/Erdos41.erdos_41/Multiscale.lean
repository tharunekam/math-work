import FormalConjectures.ErdosProblems.«41»

/-!
# Additive relations among positive differences of a B₃ set

The endpoints of two increasing pairs determine which of their short linear
combinations occur again as differences, ruling out a four-term Brauer pattern.
-/

namespace Erdos41

/-- Lengths of increasing pairs of points in `A`. -/
def positiveDifferences (A : Set ℕ) : Set ℕ :=
  {k | ∃ u ∈ A, ∃ v ∈ A, u < v ∧ k = v - u}

/-- Two positive differences add to a difference exactly when their directed
intervals concatenate. The endpoints are part of the hypotheses, so this also
asserts that no alternative choice of edges can create an extra sum. -/
theorem difference_add_mem_iff {A : Set ℕ} (hA : NtupleCondition A 3)
    {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) :
    (b - a) + (d - c) ∈ positiveDifferences A ↔ b = c ∨ d = a := by
  constructor
  · rintro ⟨u, hu, v, hv, huv, he⟩
    let I : Multiset ℕ := b ::ₘ d ::ₘ u ::ₘ 0
    let J : Multiset ℕ := a ::ₘ c ::ₘ v ::ₘ 0
    have hIJ : I = J := by
      apply hA I J
      · simpa [I] using And.intro hb (And.intro hd hu)
      · simpa [J] using And.intro ha (And.intro hc hv)
      · simp [I]
      · simp [J]
      · simp [I,J]; omega
    have hbJ : b ∈ J := hIJ ▸ (by simp [I] : b ∈ I)
    have hdJ : d ∈ J := hIJ ▸ (by simp [I] : d ∈ I)
    have haI : a ∈ I := hIJ.symm ▸ (by simp [J] : a ∈ J)
    simp only [I, J, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hbJ hdJ haI
    omega
  · rintro (h | h)
    · exact ⟨a, ha, d, hd, by omega, by omega⟩
    · exact ⟨c, hc, b, hb, by omega, by omega⟩

/-- The entire intersection of three translated positive difference sets. -/
theorem three_difference_profile {A : Set ℕ} (hA : NtupleCondition A 3)
    {a b c d x : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) :
    (x ∈ positiveDifferences A ∧ x + (b-a) ∈ positiveDifferences A ∧
      x + (d-c) ∈ positiveDifferences A) ↔
      (b = d ∧ ∃ v ∈ A, b < v ∧ x = v-b) ∨
      (a = c ∧ ∃ u ∈ A, u < a ∧ x = a-u) ∨
      (b < c ∧ x = c-b) ∨ (d < a ∧ x = a-d) := by
  constructor
  · rintro ⟨⟨u,hu,v,hv,huv,rfl⟩,hx₁,hx₂⟩
    rcases (difference_add_mem_iff hA hu hv ha hb huv hab).mp hx₁ with h | h <;>
      rcases (difference_add_mem_iff hA hu hv hc hd huv hcd).mp hx₂ with h' | h'
    · exact Or.inr (Or.inl ⟨by omega, u, hu, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl ⟨by omega, v, hv, by omega, by omega⟩
  · rintro (⟨h,v,hv,hbv,rfl⟩ | ⟨h,u,hu,hua,rfl⟩ | ⟨hbc,rfl⟩ | ⟨hda,rfl⟩)
    · exact ⟨⟨b,hb,v,hv,hbv,rfl⟩,
        (difference_add_mem_iff hA hb hv ha hb hbv hab).2 (Or.inr rfl),
        (difference_add_mem_iff hA hb hv hc hd hbv hcd).2 (Or.inr h.symm)⟩
    · exact ⟨⟨u,hu,a,ha,hua,rfl⟩,
        (difference_add_mem_iff hA hu ha ha hb hua hab).2 (Or.inl rfl),
        (difference_add_mem_iff hA hu ha hc hd hua hcd).2 (Or.inl h)⟩
    · exact ⟨⟨b,hb,c,hc,hbc,rfl⟩,
        (difference_add_mem_iff hA hb hc ha hb hbc hab).2 (Or.inr rfl),
        (difference_add_mem_iff hA hb hc hc hd hbc hcd).2 (Or.inl rfl)⟩
    · exact ⟨⟨d,hd,a,ha,hda,rfl⟩,
        (difference_add_mem_iff hA hd ha ha hb hda hab).2 (Or.inl rfl),
        (difference_add_mem_iff hA hd ha hc hd hda hcd).2 (Or.inr rfl)⟩

/-- The positive difference set avoids a three-term arithmetic progression
whose common difference also lies in that set (a Brauer configuration). -/
theorem no_brauer_in_positiveDifferences {A : Set ℕ} (hA : NtupleCondition A 3)
    {x h : ℕ} (hx : x ∈ positiveDifferences A) (hh : h ∈ positiveDifferences A)
    (hstep : x + h ∈ positiveDifferences A) : x + h + h ∉ positiveDifferences A := by
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := hx
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hh
  rcases (difference_add_mem_iff hA hu hv ha hb huv hab).mp hstep with hjoin | hjoin
  · have hlen : v-u + (b-a) = b-u := by omega
    rw [hlen]
    intro hsum
    have hchoice := (difference_add_mem_iff hA hu hb ha hb (by omega) hab).mp hsum
    omega
  · have hlen : v-u + (b-a) = v-a := by omega
    rw [hlen]
    intro hsum
    have hchoice := (difference_add_mem_iff hA ha hv ha hb (by omega) hab).mp hsum
    omega

end Erdos41
