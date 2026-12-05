import FormalConjecturesUtil

/-! Removing the larger summand of each represented forbidden sum, including doubles. -/

namespace W96SumDeletion

/-- The set of upper endpoints representing a finite sum mask has at most one mark per sum. -/
theorem upper_sum_endpoints {T : Set ℕ} (hT : IsSidon T) (D : Finset ℕ) :
    ∃ R : Finset ℕ, R.card ≤ D.card ∧
      ∀ y, y ∈ R ↔ y ∈ T ∧ ∃ x ∈ T, x ≤ y ∧ x+y ∈ D := by
  classical
  let occurs (s : ℕ) := ∃ y ∈ T, ∃ x ∈ T, x ≤ y ∧ x+y = s
  let live := D.filter occurs
  have realized (s : live) : occurs s.val := (Finset.mem_filter.mp s.property).2
  let top (s : live) : ℕ := Classical.choose (realized s)
  have spec (s : live) : top s ∈ T ∧ ∃ x ∈ T, x ≤ top s ∧ x+top s = s.val :=
    Classical.choose_spec (realized s)
  let R := live.attach.image top
  refine ⟨R, ?_, ?_⟩
  · calc
      R.card ≤ live.attach.card := Finset.card_image_le
      _ = live.card := by simp
      _ ≤ D.card := Finset.card_le_card (Finset.filter_subset occurs D)
  · intro y
    constructor
    · intro hy
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨ht, u, hu, hle, he⟩ := spec s
      have hs : s.val ∈ D := (Finset.mem_filter.mp s.property).1
      exact ⟨ht, u, hu, hle, he.symm ▸ hs⟩
    · rintro ⟨hy, x, hx, hxy, hD⟩
      have hs : x+y ∈ live := Finset.mem_filter.mpr ⟨hD, y, hy, x, hx, hxy, rfl⟩
      let s : live := ⟨x+y, hs⟩
      obtain ⟨ht, u, hu, hle, he⟩ := spec s
      change u + top s = x + y at he
      have eqTop : top s = y := by
        rcases hT u hu x hx (top s) ht y hy he with h | h <;> omega
      exact Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, eqTop⟩

/-- Removing these upper endpoints eliminates the forbidden sums in both summand orders. -/
theorem all_sums_avoid {T : Set ℕ} {R D : Finset ℕ}
    (endpoints : ∀ y, y ∈ R ↔ y ∈ T ∧ ∃ x ∈ T, x ≤ y ∧ x+y ∈ D)
    {x y : ℕ} (hx : x ∈ T ∖ (R : Set ℕ)) (hy : y ∈ T ∖ (R : Set ℕ)) :
    x+y ∉ D := by
  intro bad
  rcases le_total x y with h | h
  · exact hy.2 ((endpoints y).mpr ⟨hy.1, x, hx.1, h, bad⟩)
  · exact hx.2 ((endpoints x).mpr ⟨hx.1, y, hy.1, h, by simpa [Nat.add_comm] using bad⟩)

/-- Sums formed by the newly inserted mark and a member of the old finite part,
together with the double of the new mark. -/
def newSums (F : Finset ℕ) (m : ℕ) : Finset ℕ :=
  insert (2*m) (F.image (fun f => m+f))

/-- For `m = t+g`, absence of the gap from old finite marks to tail marks protects `t`.
Every required deletion lies at or above half the location of the newly inserted mark. -/
theorem protected_sum_deletion {T : Set ℕ} (hT : IsSidon T) (F : Finset ℕ)
    {t g m : ℕ} (hg : 0 < g) (hm : m = t+g) (missing : ∀ f ∈ F, f+g ∉ T) :
    ∃ R : Finset ℕ, R.card ≤ F.card+1 ∧ t ∉ R ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      ∀ x ∈ T ∖ (R : Set ℕ), ∀ y ∈ T ∖ (R : Set ℕ), x+y ∉ newSums F m := by
  obtain ⟨R, hcard, endpoints⟩ := upper_sum_endpoints hT (newSums F m)
  have casesSum {s : ℕ} (hs : s ∈ newSums F m) :
      s = 2*m ∨ ∃ f ∈ F, m+f = s := by
    rcases Finset.mem_insert.mp hs with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mp h)
  refine ⟨R, ?_, ?_, ?_, fun _ hx _ hy => all_sums_avoid endpoints hx hy⟩
  · calc
      R.card ≤ (newSums F m).card := hcard
      _ ≤ (F.image (fun f => m+f)).card + 1 := Finset.card_insert_le _ _
      _ ≤ F.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  · intro bad
    obtain ⟨_, x, hx, hle, hs⟩ := (endpoints t).mp bad
    rcases casesSum hs with h | ⟨f, hf, he⟩
    · omega
    · have hx' : x = f+g := by omega
      exact missing f hf (hx' ▸ hx)
  · intro y hy
    obtain ⟨ht, x, _, hle, hs⟩ := (endpoints y).mp hy
    refine ⟨ht, ?_⟩
    rcases casesSum hs with h | ⟨f, _, he⟩ <;> omega

end W96SumDeletion
