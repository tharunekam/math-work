import W96FiniteDeletion
import W96PrefixTail

/-! Adjoin a prescribed finite prefix with a uniform finite loss at every input cutoff. -/

namespace W96UniformPrefix

open Set W96DigitEmbedding

/-- The finite set of all marks at most the cutoff, including zero. -/
noncomputable def through (S : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter (· ∈ S)

private theorem mem_through {S : Set ℕ} {x z : ℕ} : z ∈ through S x ↔ z ∈ S ∧ z ≤ x := by
  classical
  simp [through, Nat.lt_succ_iff, and_comm]

/-- Count both sides of a finite deletion at every image cutoff of an increasing map. -/
theorem count_after_embedding {S : Set ℕ} {F R : Finset ℕ} {f : ℕ → ℕ}
    (hf : StrictMono f) (before : ∀ a ∈ F, a < f 0) (x : ℕ) :
    let G := (F : Set ℕ) ∪ ((f '' S) ∖ (R : Set ℕ))
    (through S x).card + F.card ≤ (through G (f x)).card + R.card ∧
      (through G (f x)).card ≤ (through S x).card + F.card := by
  classical
  let G := (F : Set ℕ) ∪ ((f '' S) ∖ (R : Set ℕ))
  let I := (through S x).image f
  have cutoff : through G (f x) = F ∪ (I \ R) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzG, hzx⟩ := mem_through.mp hz
      rcases hzG with hzF | ⟨⟨y, hy, rfl⟩, hR⟩
      · exact Finset.mem_union_left _ hzF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_image.mpr ⟨y, mem_through.mpr ⟨hy, hf.le_iff_le.mp hzx⟩, rfl⟩, hR⟩)
    · intro hz
      rcases Finset.mem_union.mp hz with hzF | hIR
      · exact mem_through.mpr ⟨Or.inl hzF, (before z hzF).le.trans (hf.monotone (Nat.zero_le _))⟩
      · obtain ⟨hI, hR⟩ := Finset.mem_sdiff.mp hIR
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hI
        obtain ⟨hyS, hyx⟩ := mem_through.mp hy
        exact mem_through.mpr ⟨Or.inr ⟨⟨y, hyS, rfl⟩, hR⟩, hf.monotone hyx⟩
  have sep : Disjoint F (I \ R) := by
    apply Finset.disjoint_left.mpr
    intro z hz hIR
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hIR).1
    exact (not_lt_of_ge (hf.monotone (Nat.zero_le y))) (before _ hz)
  have partition : I ⊆ (I \ R) ∪ R := by
    intro z hz
    by_cases h : z ∈ R
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
  have lower := (Finset.card_le_card partition).trans (Finset.card_union_le _ _)
  have upper : (I \ R).card ≤ I.card := Finset.card_le_card Finset.sdiff_subset
  have original : I.card = (through S x).card := Finset.card_image_of_injective _ hf.injective
  change _ ≤ (through G (f x)).card + _ ∧ (through G (f x)).card ≤ _
  rw [cutoff, Finset.card_union_of_disjoint sep]
  omega

/-- The digit embedding loses at most one upper endpoint for every old positive
difference, uniformly in the input and simultaneously at every cutoff. -/
theorem exists_uniform_extension (F : Finset ℕ) {S : Set ℕ} {B m : ℕ}
    (hF : IsSidon (F : Set ℕ)) (hS : IsSidon S) (old : ∀ a ∈ F, a ≤ B)
    (hm : 2*B+2 < m) :
    let f := phi m (3*m+6*B) (m+2*B)
    ∃ R : Finset ℕ, (R : Set ℕ) ⊆ f '' S ∧ R.card ≤ (W96FiniteDeletion.positiveGaps F).card ∧
      let G := (F : Set ℕ) ∪ ((f '' S) ∖ (R : Set ℕ))
      IsSidon G ∧ G ∩ Iio (f 0) = (F : Set ℕ) ∧
      ∀ x, (through S x).card + F.card ≤ (through G (f x)).card + R.card ∧
        (through G (f x)).card ≤ (through S x).card + F.card := by
  let f := phi m (3*m+6*B) (m+2*B)
  have hincr : StrictMono f := strictMono_phi (by omega)
  have hpos : 0 < m := by omega
  have hT : IsSidon (f '' S) := sidon_image hpos (by omega) hS
  obtain ⟨R, sub, size, gap⟩ := W96FiniteDeletion.delete_for_prefix hT F
  let T := (f '' S) ∖ (R : Set ℕ)
  have hs : IsSidon T := by
    intro a ha b hb c hc d hd he
    exact hT a ha.1 b hb.1 c hc.1 d hd.1 he
  have before (a : ℕ) (ha : a ∈ F) : a < f 0 := by
    have := old a ha
    simp only [f, phi, Nat.zero_div, mul_zero, zero_add, Nat.zero_mod, add_zero]
    omega
  refine ⟨R, sub, size, ?_, ?_, count_after_embedding hincr before⟩
  · apply W96PrefixTail.sidon_union_of_separated_gaps hF hs old hm
    · rintro _ ⟨⟨a, _, rfl⟩, _⟩
      dsimp only [f]
      rw [phi_mod hpos (show m+2*B+m ≤ 3*m+6*B by omega)]
      have := Nat.mod_lt a hpos
      omega
    · intro a ha b hb x hx y hy
      exact gap a ha b hb x hx.1 y hy
  · ext z
    constructor
    · rintro ⟨hz | ⟨⟨y, _, rfl⟩, _⟩, hlt⟩
      · exact hz
      · exact False.elim ((not_lt_of_ge (hincr.monotone (Nat.zero_le y))) hlt)
    · intro hz
      exact ⟨Or.inl hz, before z hz⟩

end W96UniformPrefix
