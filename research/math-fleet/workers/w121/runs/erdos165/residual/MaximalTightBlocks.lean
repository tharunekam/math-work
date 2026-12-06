import Mathlib

namespace Erdos165.MaximalTightBlocks

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

/-- Unsplit labels with their entire trace in the chosen vertex set. -/
def internal (A : Finset Q) (trace : Q → Finset V) (X : Finset V) : Finset Q :=
  A.filter (fun c => trace c ⊆ X)

theorem internal_inter (A : Finset Q) (trace : Q → Finset V) (X Y : Finset V) :
    internal A trace (X ∩ Y) = internal A trace X ∩ internal A trace Y := by
  ext c
  simp only [internal, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨⟨hc, fun v hv => (Finset.mem_inter.mp (h hv)).1⟩,
      ⟨hc, fun v hv => (Finset.mem_inter.mp (h hv)).2⟩⟩
  · rintro ⟨⟨hc,hX⟩,⟨_,hY⟩⟩
    exact ⟨hc, fun v hv => Finset.mem_inter.mpr ⟨hX hv,hY hv⟩⟩

theorem internal_union_subset (A : Finset Q) (trace : Q → Finset V) (X Y : Finset V) :
    internal A trace X ∪ internal A trace Y ⊆ internal A trace (X ∪ Y) := by
  intro c hc
  simp only [internal, Finset.mem_filter, Finset.mem_union] at hc ⊢
  rcases hc with ⟨hA,h⟩ | ⟨hA,h⟩
  · exact ⟨hA, fun v hv => Finset.mem_union.mpr (Or.inl (h hv))⟩
  · exact ⟨hA, fun v hv => Finset.mem_union.mpr (Or.inr (h hv))⟩

/-- The internal-label count is supermodular. -/
theorem internal_supermodular (A : Finset Q) (trace : Q → Finset V) (X Y : Finset V) :
    (internal A trace X).card + (internal A trace Y).card ≤
      (internal A trace (X ∩ Y)).card + (internal A trace (X ∪ Y)).card := by
  have h := Finset.card_le_card (internal_union_subset A trace X Y)
  have hm := Finset.card_union_add_card_inter (internal A trace X) (internal A trace Y)
  rw [← internal_inter A trace X Y] at hm
  omega

/-- Intersecting tight sets have tight intersection and union, under strict
expansion of the unsplit family. -/
theorem tight_union_inter (A : Finset Q) (trace : Q → Finset V)
    (U X Y : Finset V)
    (hstrict : ∀ W ⊆ U, W.Nonempty → (internal A trace W).card + 1 ≤ W.card)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hn : (X ∩ Y).Nonempty)
    (htX : (internal A trace X).card + 1 = X.card)
    (htY : (internal A trace Y).card + 1 = Y.card) :
    (internal A trace (X ∪ Y)).card + 1 = (X ∪ Y).card ∧
      (internal A trace (X ∩ Y)).card + 1 = (X ∩ Y).card := by
  have hI : X ∩ Y ⊆ U := fun v hv => hX (Finset.mem_inter.mp hv).1
  have hU : X ∪ Y ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hX h
    · exact hY h
  obtain ⟨v,hv⟩ := hn
  have hnU : (X ∪ Y).Nonempty := ⟨v, Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hv).1)⟩
  have hi := hstrict (X ∩ Y) hI ⟨v,hv⟩
  have hu := hstrict (X ∪ Y) hU hnU
  have hc := Finset.card_union_add_card_inter X Y
  have hs := internal_supermodular A trace X Y
  constructor <;> omega

/-- Distinct maximal tight sets cannot meet. This is stated with inclusion
maximality on each of the two sets rather than a chosen partition. -/
theorem maximal_tight_disjoint (A : Finset Q) (trace : Q → Finset V)
    (U X Y : Finset V)
    (hstrict : ∀ W ⊆ U, W.Nonempty → (internal A trace W).card + 1 ≤ W.card)
    (hX : X ⊆ U) (hY : Y ⊆ U)
    (htX : (internal A trace X).card + 1 = X.card)
    (htY : (internal A trace Y).card + 1 = Y.card)
    (hmX : ∀ W ⊆ U, X ⊆ W → (internal A trace W).card + 1 = W.card → W = X)
    (hmY : ∀ W ⊆ U, Y ⊆ W → (internal A trace W).card + 1 = W.card → W = Y)
    (hne : X ≠ Y) : Disjoint X Y := by
  apply Finset.disjoint_left.mpr
  intro v hvX hvY
  have hu : X ∪ Y ⊆ U := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hX h
    · exact hY h
  have ht := (tight_union_inter A trace U X Y hstrict hX hY
    ⟨v,Finset.mem_inter.mpr ⟨hvX,hvY⟩⟩ htX htY).1
  have h1 := hmX (X ∪ Y) hu (fun w hw => Finset.mem_union.mpr (Or.inl hw)) ht
  have h2 := hmY (X ∪ Y) hu (fun w hw => Finset.mem_union.mpr (Or.inr hw)) ht
  exact hne (h1.symm.trans h2)

/-- Arithmetic kernel of the extra surplus after maximal contraction.
Here n is the size of the union of touched blocks, r their number, j the
number of crossing labels, and m the internal-label count in that union.
Maximality gives slack at least two whenever the union crosses blocks. -/
theorem crossing_extra_surplus (n r j m : ℕ)
    (hblocks : r ≤ n) (hcount : n - r + j ≤ m) (hslack : m + 2 ≤ n) :
    j + 2 ≤ r := by omega

end Erdos165.MaximalTightBlocks

#print axioms Erdos165.MaximalTightBlocks.internal_supermodular
#print axioms Erdos165.MaximalTightBlocks.tight_union_inter
#print axioms Erdos165.MaximalTightBlocks.maximal_tight_disjoint
#print axioms Erdos165.MaximalTightBlocks.crossing_extra_surplus
