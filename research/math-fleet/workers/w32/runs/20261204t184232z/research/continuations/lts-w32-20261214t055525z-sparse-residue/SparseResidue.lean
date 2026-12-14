import Mathlib

namespace W32SparseResidue

def commonNeighbors {α : Type*} (W : Finset α) (R : α → α → Prop)
    [DecidableRel R] (a u : α) : Finset α :=
  W.filter fun v => R a v ∧ R u v

def anchorCandidates {α : Type*} [DecidableEq α] (W : Finset α)
    (R : α → α → Prop) [DecidableRel R] (n : ℕ) (a b : α) : Finset α :=
  W.filter fun u => R u b ∧ (u = a ∨ n ≤ (commonNeighbors W R a u).card)

theorem common_card_of_biclique {α : Type*} (W A B : Finset α)
    (R : α → α → Prop) [DecidableRel R] (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) {a u : α} (ha : a ∈ A) (hu : u ∈ A) :
    B.card ≤ (commonNeighbors W R a u).card := by
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨hB hv, hAB a ha v hv, hAB u hu v hv⟩

theorem anchor_subset_of_biclique {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hn : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    A ⊆ anchorCandidates W R n a b := by
  intro u hu
  exact Finset.mem_filter.mpr ⟨hA hu, hAB u hu b hb,
    Or.inr (hn.trans (common_card_of_biclique W A B R hB hAB ha hu))⟩

theorem anchor_card_of_biclique {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hn : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    A.card ≤ (anchorCandidates W R n a b).card :=
  Finset.card_le_card (anchor_subset_of_biclique W A B R n hA hB hAB hn ha hb)

theorem rectangle_witness {α : Type*} [DecidableEq α]
    (W A B : Finset α) (R : α → α → Prop) [DecidableRel R] (n : ℕ)
    (hA : A ⊆ W) (hB : B ⊆ W) (hSymm : Symmetric R)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, R a b) (hnA : n ≤ A.card) (hnB : n ≤ B.card)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) (bad : α → α → Prop)
    (hw : ∃ u ∈ A, ∃ v ∈ B, ¬ bad u v) :
    ∃ u ∈ anchorCandidates W R n a b,
      ∃ v ∈ anchorCandidates W R n b a, R u v ∧ ¬ bad u v := by
  obtain ⟨u, hu, v, hv, hbad⟩ := hw
  have hBA : ∀ v ∈ B, ∀ u ∈ A, R v u :=
    fun v hv u hu => hSymm (hAB u hu v hv)
  exact ⟨u, anchor_subset_of_biclique W A B R n hA hB hAB hnB ha hb hu,
    v, anchor_subset_of_biclique W B A R n hB hA hBA hnA hb ha hv,
    hAB u hu v hv, hbad⟩

theorem double_slot_no_common {ι α : Type*}
    (A B : Finset (ι → α)) (b₀ : ι → α) (w : ι → ι → α)
    (hb₀ : b₀ ∈ B) (hw : ∀ s, w s ∈ B)
    (hvar : ∀ s, w s s ≠ b₀ s)
    (hcover : ∀ a ∈ A, ∀ b ∈ B, ∃ s, a s = b s) :
    ∀ a ∈ A, ∃ s t, s ≠ t ∧ a s = b₀ s ∧ a t = w s t := by
  intro a ha
  obtain ⟨s, hs⟩ := hcover a ha b₀ hb₀
  obtain ⟨t, ht⟩ := hcover a ha (w s) (hw s)
  refine ⟨s, t, ?_, hs, ht⟩
  intro he
  subst t
  exact hvar s (ht.symm.trans hs)

theorem double_slot_common {ι α : Type*}
    (A B : Finset (ι → α)) (a₀ : ι → α) (s : ι) (v : α)
    (ha₀ : a₀ ∈ A) (ha : a₀ s ≠ v) (hcommon : ∀ b ∈ B, b s = v)
    (hcover : ∀ a ∈ A, ∀ b ∈ B, ∃ t, a t = b t) :
    ∀ b ∈ B, ∃ t, s ≠ t ∧ b s = v ∧ a₀ t = b t := by
  intro b hb
  obtain ⟨t, ht⟩ := hcover a₀ ha₀ b hb
  refine ⟨t, ?_, hcommon b hb, ht⟩
  intro he
  subst t
  exact ha (ht.trans (hcommon b hb))

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

def seedA : Finset (ℤ × ℤ) := {(6,20), (6,-11), (2,21), (2,-10)}
def seedB : Finset (ℤ × ℤ) := {(-3,3), (11,7), (-7,4), (15,6)}
def seedPalette : Finset ℤ :=
  (seedA ×ˢ seedB).image fun p => en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 4 := by decide
theorem seedB_card : seedB.card = 4 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide
theorem seed_palette_exact : seedPalette = {217,259,403,589} := by decide

end W32SparseResidue
