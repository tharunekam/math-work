import Mathlib

namespace W34B3

/-- The repeated-multiset predicate used in the definition of Erdos241.f. -/
def IsBh (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

theorem isBh_mono_set {A B : Finset ℕ} {r : ℕ}
    (hA : IsBh A r) (hBA : B ⊆ A) : IsBh B r := by
  intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ hs
  exact hA m₁ m₂ hc₁ hc₂
    (fun x hx => hBA (hm₁ x hx))
    (fun x hx => hBA (hm₂ x hx)) hs

theorem isBh_zero (A : Finset ℕ) : IsBh A 0 := by
  intro m₁ m₂ hc₁ hc₂ _ _ _
  exact (Multiset.card_eq_zero.mp hc₁).trans
    (Multiset.card_eq_zero.mp hc₂).symm

/-- Repeating one member pads both multisets; no nonemptiness hypothesis is needed. -/
theorem isBh_succ_down {A : Finset ℕ} {r : ℕ}
    (hA : IsBh A (r + 1)) : IsBh A r := by
  by_cases hr : r = 0
  · subst r
    exact isBh_zero A
  · intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ hs
    have hp : 0 < m₁.card := by omega
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hp
    have haA : a ∈ A := hm₁ a ha
    apply (Multiset.cons_inj_right a).mp
    apply hA (a ::ₘ m₁) (a ::ₘ m₂)
    · simpa only [Multiset.card_cons, hc₁]
    · simpa only [Multiset.card_cons, hc₂]
    · exact Multiset.forall_mem_cons.mpr ⟨haA, hm₁⟩
    · exact Multiset.forall_mem_cons.mpr ⟨haA, hm₂⟩
    · simpa only [Multiset.sum_cons] using
        congrArg (fun n : ℕ => a + n) hs

theorem isBh_three_implies_two {A : Finset ℕ}
    (hA : IsBh A 3) : IsBh A 2 :=
  isBh_succ_down hA

/-- Every multiset supported on an image has a supported multiset of preimages. -/
theorem multiset_lift_image (A : Finset ℕ) (f : ℕ → ℕ) (m : Multiset ℕ) :
    (∀ x ∈ m, x ∈ A.image f) →
      ∃ n : Multiset ℕ, (∀ x ∈ n, x ∈ A) ∧ n.map f = m := by
  induction m using Multiset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp, by simp⟩
  | cons a m ih =>
      intro hm
      obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp
        (hm a (Multiset.mem_cons_self a m))
      obtain ⟨n, hn, hnmap⟩ := ih
        (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
      refine ⟨b ::ₘ n, Multiset.forall_mem_cons.mpr ⟨hb, hn⟩, ?_⟩
      simp only [Multiset.map_cons, hnmap, hfb]

theorem multiset_sum_map_affine (m : Multiset ℕ) (c d : ℕ) :
    (m.map (fun x => c * x + d)).sum = c * m.sum + m.card * d := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
      ring

theorem isBh_image_affine {A : Finset ℕ} {r c d : ℕ}
    (hA : IsBh A r) (hc : 0 < c) :
    IsBh (A.image (fun x => c * x + d)) r := by
  intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ hs
  obtain ⟨n₁, hn₁, he₁⟩ :=
    multiset_lift_image A (fun x => c * x + d) m₁ hm₁
  obtain ⟨n₂, hn₂, he₂⟩ :=
    multiset_lift_image A (fun x => c * x + d) m₂ hm₂
  have hncard₁ : n₁.card = r := by
    simpa only [← he₁, Multiset.card_map] using hc₁
  have hncard₂ : n₂.card = r := by
    simpa only [← he₂, Multiset.card_map] using hc₂
  have hsaff : c * n₁.sum + n₁.card * d = c * n₂.sum + n₂.card * d := by
    rw [← multiset_sum_map_affine n₁ c d, ← multiset_sum_map_affine n₂ c d, he₁, he₂]
    exact hs
  rw [hncard₁, hncard₂] at hsaff
  have hnsum : n₁.sum = n₂.sum :=
    mul_left_cancel₀ (ne_of_gt hc) (Nat.add_right_cancel hsaff)
  have hneq : n₁ = n₂ :=
    hA n₁ n₂ hncard₁ hncard₂ hn₁ hn₂ hnsum
  calc
    m₁ = n₁.map (fun x => c * x + d) := he₁.symm
    _ = n₂.map (fun x => c * x + d) :=
      congrArg (Multiset.map (fun x => c * x + d)) hneq
    _ = m₂ := he₂

theorem isBh_affine_iff (A : Finset ℕ) (r c d : ℕ) (hc : 0 < c) :
    IsBh (A.image (fun x => c * x + d)) r ↔ IsBh A r := by
  constructor
  · intro hA m₁ m₂ hc₁ hc₂ hm₁ hm₂ hs
    have hmmap₁ : ∀ x ∈ m₁.map (fun x => c * x + d),
        x ∈ A.image (fun x => c * x + d) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨y, hm₁ y hy, rfl⟩
    have hmmap₂ : ∀ x ∈ m₂.map (fun x => c * x + d),
        x ∈ A.image (fun x => c * x + d) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨y, hm₂ y hy, rfl⟩
    have hsmap :
        (m₁.map (fun x => c * x + d)).sum =
          (m₂.map (fun x => c * x + d)).sum := by
      simp only [multiset_sum_map_affine, hc₁, hc₂, hs]
    have hmeq := hA
      (m₁.map (fun x => c * x + d)) (m₂.map (fun x => c * x + d))
      (by simpa only [Multiset.card_map] using hc₁)
      (by simpa only [Multiset.card_map] using hc₂)
      hmmap₁ hmmap₂ hsmap
    have hf : Function.Injective (fun x : ℕ => c * x + d) := by
      intro x y hxy
      exact mul_left_cancel₀ (ne_of_gt hc) (Nat.add_right_cancel hxy)
    exact Multiset.map_injective hf hmeq
  · intro hA
    exact isBh_image_affine hA hc

theorem isBh_translate_iff (A : Finset ℕ) (r d : ℕ) :
    IsBh (A.image (fun x => x + d)) r ↔ IsBh A r := by
  simpa using isBh_affine_iff A r 1 d (by decide)

theorem isBh_dilate_iff (A : Finset ℕ) (r c : ℕ) (hc : 0 < c) :
    IsBh (A.image (fun x => c * x)) r ↔ IsBh A r := by
  simpa using isBh_affine_iff A r c 0 hc

end W34B3
