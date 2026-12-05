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


/-- If a four-term shift inside a subset is an ordinary positive difference of
the whole B₃ set, both endpoints must already belong to the subset. -/
theorem four_term_difference_forces_endpoints {A P : Set ℕ}
    (hA : NtupleCondition A 3) (hP : P ⊆ A)
    {u v x y a b : ℕ} (hu : u ∈ P) (hv : v ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a < b)
    (hs : u + v + a = x + y + b) : a ∈ P ∧ b ∈ P := by
  let I : Multiset ℕ := u ::ₘ v ::ₘ a ::ₘ 0
  let J : Multiset ℕ := x ::ₘ y ::ₘ b ::ₘ 0
  have hIJ : I = J := by
    apply hA I J
    · simpa [I] using And.intro (hP hu) (And.intro (hP hv) ha)
    · simpa [J] using And.intro (hP hx) (And.intro (hP hy) hb)
    · simp [I]
    · simp [J]
    · simp [I, J]
      omega
  have haJ : a ∈ J := hIJ ▸ (by simp [I] : a ∈ I)
  have hbI : b ∈ I := hIJ.symm ▸ (by simp [J] : b ∈ J)
  simp only [I, J, Multiset.mem_cons, Multiset.notMem_zero, or_false] at haJ hbI
  constructor
  · rcases haJ with h | h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
    · exact (hab.ne h).elim
  · rcases hbI with h | h | h
    · exact h.symm ▸ hu
    · exact h.symm ▸ hv
    · exact (hab.ne h.symm).elim

/-- A common nonzero fourth-correlation shift of two disjoint subsets cannot
be an ordinary positive difference anywhere in the ambient B₃ set. -/
theorem common_four_term_shift_notMem_positiveDifferences {A P Q : Set ℕ}
    (hA : NtupleCondition A 3) (hP : P ⊆ A) (hQ : Q ⊆ A) (hPQ : Disjoint P Q)
    {u v x y r s t w d : ℕ}
    (hu : u ∈ P) (hv : v ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (hr : r ∈ Q) (hs : s ∈ Q) (ht : t ∈ Q) (hw : w ∈ Q)
    (hp : u + v = x + y + d) (hq : r + s = t + w + d) :
    d ∉ positiveDifferences A := by
  rintro ⟨a,ha,b,hb,hab,hd⟩
  have hp' := four_term_difference_forces_endpoints hA hP hu hv hx hy ha hb hab
    (by omega)
  have hq' := four_term_difference_forces_endpoints hA hQ hr hs ht hw ha hb hab
    (by omega)
  exact Set.disjoint_left.mp hPQ hp'.1 hq'.1

#print axioms four_term_difference_forces_endpoints
#print axioms common_four_term_shift_notMem_positiveDifferences

/-- Equal four-term sums with a common marked summand have identical
remaining triples. Thus distinct four-sum representations cannot share
a summand (after permuting to put it first). -/
theorem four_sum_cancel_common {A : Set ℕ} (hA : NtupleCondition A 3)
    {a b c d e f g : ℕ} (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (he : e ∈ A) (hf : f ∈ A) (hg : g ∈ A)
    (hs : a + b + c + d = a + e + f + g) :
    (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ) = e ::ₘ f ::ₘ g ::ₘ 0 := by
  let I : Multiset ℕ := b ::ₘ c ::ₘ d ::ₘ 0
  let J : Multiset ℕ := e ::ₘ f ::ₘ g ::ₘ 0
  change I = J
  apply hA I J
  · simpa [I] using And.intro hb (And.intro hc hd)
  · simpa [J] using And.intro he (And.intro hf hg)
  · simp [I]
  · simp [J]
  · simp [I, J]
    omega

/-- With disjoint blocks, two distinct mixed four-sum representations
cannot share the marked vertex on the first side. -/
theorem mixed_four_sum_marked_injective {A P Q : Set ℕ}
    (hA : NtupleCondition A 3) (hP : P ⊆ A) (hQ : Q ⊆ A)
    (hPQ : Disjoint P Q)
    {a b c d e f g : ℕ} (hb : b ∈ P) (he : e ∈ P)
    (hc : c ∈ Q) (hd : d ∈ Q) (hf : f ∈ Q) (hg : g ∈ Q)
    (hs : a + b + c + d = a + e + f + g) :
    b = e := by
  have h := four_sum_cancel_common hA (hP hb) (hQ hc) (hQ hd)
    (hP he) (hQ hf) (hQ hg) hs
  have hm : b ∈ (e ::ₘ f ::ₘ g ::ₘ 0 : Multiset ℕ) :=
    h ▸ (by simp : b ∈ (b ::ₘ c ::ₘ d ::ₘ 0 : Multiset ℕ))
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
  rcases hm with hbe | hbf | hbg
  · exact hbe
  · exact (Set.disjoint_left.mp hPQ hb (hbf.symm ▸ hf)).elim
  · exact (Set.disjoint_left.mp hPQ hb (hbg.symm ▸ hg)).elim

#print axioms four_sum_cancel_common
#print axioms mixed_four_sum_marked_injective


/-- A five-term certificate for an element in a larger B₃ set forces that
element into the subset supplying the five summands. -/
theorem five_term_certificate_forces_membership {G : Type*} [AddCommMonoid G]
    {A S : Set G} (hA : NtupleCondition A 3) (hS : S ⊆ A)
    {x a b c d e : G} (hx : x ∈ A)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hs : x + d + e = a + b + c) : x ∈ S := by
  let I : Multiset G := x ::ₘ d ::ₘ e ::ₘ 0
  let J : Multiset G := a ::ₘ b ::ₘ c ::ₘ 0
  have hIJ : I = J := by
    apply hA I J
    · simpa [I] using And.intro hx (And.intro (hS hd) (hS he))
    · simpa [J] using And.intro (hS ha) (And.intro (hS hb) (hS hc))
    · simp [I]
    · simp [J]
    · simpa [I, J, add_assoc] using hs
  have hm : x ∈ J := hIJ ▸ (by simp [I] : x ∈ I)
  simp only [J, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
  rcases hm with h | h | h
  · exact h.symm ▸ ha
  · exact h.symm ▸ hb
  · exact h.symm ▸ hc

/-- A two-sum difference cover outside an exceptional set, together with
an escape from that exception by translating each external point, excludes
every B₃ extension outside the designated ambient model. This abstracts
the combinatorial implication in BoseSaturation.md from its character-sum
hypothesis; it applies to arbitrary abelian groups. -/
theorem difference_cover_no_external {G : Type*} [AddCommGroup G]
    {A S B E : Set G} (hA : NtupleCondition A 3) (hSA : S ⊆ A)
    (hSB : S ⊆ B)
    (hCover : ∀ z ∉ E, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      z = a + b - c - d)
    (hEscape : ∀ x ∉ B, ∃ t ∈ S, x - t ∉ E) : A ⊆ B := by
  classical
  intro x hx
  by_contra hxb
  obtain ⟨t, ht, hE⟩ := hEscape x hxb
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hEq⟩ := hCover (x - t) hE
  have hs : x + c + d = t + a + b := by
    calc
      x + c + d = (x - t) + t + c + d := by abel
      _ = t + a + b := by rw [hEq]; abel
  exact hxb (hSB (five_term_certificate_forces_membership hA hSA hx ht ha hb hc hd hs))

/-- A modular five-term certificate of an external integer must have a
nonzero carry in any genuine integer B₃ extension. -/
theorem exact_lift_requires_nonzero_carry {A S : Set ℕ}
    (hA : NtupleCondition A 3) (hS : S ⊆ A)
    {x a b c d e : ℕ} (hx : x ∈ A) (hxS : x ∉ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    {M k : ℤ}
    (hcert : (a : ℤ) + b + c = (x : ℤ) + d + e + k * M) :
    k ≠ 0 := by
  intro hk
  have hs : x + d + e = a + b + c := by
    simp [hk] at hcert
    omega
  exact hxS (five_term_certificate_forces_membership hA hS hx ha hb hc hd he hs)

#print axioms five_term_certificate_forces_membership
#print axioms difference_cover_no_external
#print axioms exact_lift_requires_nonzero_carry

end Erdos41
