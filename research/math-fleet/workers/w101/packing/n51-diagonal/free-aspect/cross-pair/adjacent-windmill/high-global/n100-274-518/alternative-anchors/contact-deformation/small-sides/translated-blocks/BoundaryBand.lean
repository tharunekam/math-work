module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace W101.BoundaryBand
open Finset

/-- The occupied unit columns or rows of one rectangular tile. -/
def extent (start size : ℕ) : Finset ℕ := Ico start (start + size)

@[simp] theorem card_extent (start size : ℕ) : (extent start size).card = size := by
  simp [extent]

/-- One axis suffices. A row of the band misses all small tiles. Every large
tile on that row meets a column which also misses all small tiles. Its owner
at the distinguished edge reaches across the whole band, so uniqueness
identifies the two owners. -/
theorem band {ι : Type*} [DecidableEq ι]
    (small big : Finset ι) (X Y : ι → Finset ℕ)
    (cols rows strip : Finset ℕ) (edge : ℕ)
    (partition : ∀ a ∈ cols, ∀ b ∈ rows,
      ∃! i, i ∈ small ∪ big ∧ a ∈ X i ∧ b ∈ Y i)
    (hfit : ∀ i ∈ big, X i ⊆ cols)
    (hwidth : ∀ i ∈ big, (small.biUnion X).card < (X i).card)
    (hheight : (small.biUnion Y).card < strip.card)
    (hstrip : strip ⊆ rows) (hedge : edge ∈ rows)
    (hreaches : ∀ i ∈ big, edge ∈ Y i → strip ⊆ Y i) :
    ∀ a ∈ cols, ∃ i ∈ big, a ∈ X i ∧ strip ⊆ Y i := by
  obtain ⟨b, hb, hsmallY⟩ := exists_mem_notMem_of_card_lt_card hheight
  intro a ha
  obtain ⟨p, hp, _⟩ := partition a ha b (hstrip hb)
  have hpBig : p ∈ big := by
    rcases mem_union.mp hp.1 with hs | hs
    · exact (hsmallY (mem_biUnion.mpr ⟨p, hs, hp.2.2⟩)).elim
    · exact hs
  obtain ⟨c, hc, hsmallX⟩ := exists_mem_notMem_of_card_lt_card (hwidth p hpBig)
  have hcol := hfit p hpBig hc
  obtain ⟨q, hq, _⟩ := partition c hcol edge hedge
  have hqBig : q ∈ big := by
    rcases mem_union.mp hq.1 with hs | hs
    · exact (hsmallX (mem_biUnion.mpr ⟨q, hs, hq.2.1⟩)).elim
    · exact hs
  have hqstrip := hreaches q hqBig hq.2.2
  have eq : p = q := (partition c hcol b (hstrip hb)).unique
    ⟨hp.1, hc, hp.2.2⟩ ⟨hq.1, hq.2.1, hqstrip hb⟩
  exact ⟨q, hqBig, eq ▸ hp.2.1, hqstrip⟩

/-- Both the lower and upper boundary bands have all their cells in big tiles
if the total widths and total heights of the small tiles are each below T,
and both dimensions of every big tile are at least T. Swapping the coordinate
functions gives the two vertical bands. -/
theorem two_strips {ι : Type*} [DecidableEq ι]
    (small big : Finset ι) (x y w h : ι → ℕ) (W H T : ℕ)
    (hpos : 0 < T) (hsize : T ≤ H)
    (hsw : (∑ i ∈ small, w i) < T) (hsh : (∑ i ∈ small, h i) < T)
    (hlong : ∀ i ∈ big, T ≤ w i ∧ T ≤ h i)
    (hfit : ∀ i ∈ big, x i + w i ≤ W ∧ y i + h i ≤ H)
    (partition : ∀ a ∈ range W, ∀ b ∈ range H, ∃! i, i ∈ small ∪ big ∧
      a ∈ extent (x i) (w i) ∧ b ∈ extent (y i) (h i)) :
    ∀ a ∈ range W,
      (∃ i ∈ big, a ∈ extent (x i) (w i) ∧ range T ⊆ extent (y i) (h i)) ∧
      (∃ i ∈ big, a ∈ extent (x i) (w i) ∧ Ico (H - T) H ⊆ extent (y i) (h i)) := by
  let X := fun i => extent (x i) (w i)
  let Y := fun i => extent (y i) (h i)
  have xsmall : (small.biUnion X).card < T := by
    have q : (small.biUnion X).card ≤ ∑ i ∈ small, (X i).card := card_biUnion_le
    exact q.trans_lt (by simpa [X] using hsw)
  have ysmall : (small.biUnion Y).card < T := by
    have q : (small.biUnion Y).card ≤ ∑ i ∈ small, (Y i).card := card_biUnion_le
    exact q.trans_lt (by simpa [Y] using hsh)
  have fitting (i : ι) (hi : i ∈ big) : X i ⊆ range W := by
    intro a ha
    exact mem_range.mpr ((mem_Ico.mp ha).2.trans_le (hfit i hi).1)
  have wide (i : ι) (hi : i ∈ big) : (small.biUnion X).card < (X i).card := by
    simpa [X] using xsmall.trans_le (hlong i hi).1
  intro a ha
  constructor
  · apply band small big X Y (range W) (range H) (range T) 0 partition fitting wide
      (by simpa using ysmall) (fun b hb => mem_range.mpr ((mem_range.mp hb).trans_le hsize))
      (mem_range.mpr (by omega)) ?_ a ha
    intro i hi hzero b hb
    have := (mem_Ico.mp hzero).1
    have := (hlong i hi).2
    have := mem_range.mp hb
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · have length : (Ico (H - T) H).card = T := by rw [Nat.card_Ico]; omega
    apply band small big X Y (range W) (range H) (Ico (H - T) H) (H - 1)
      partition fitting wide (by rw [length]; exact ysmall)
      (fun b hb => mem_range.mpr (mem_Ico.mp hb).2) (mem_range.mpr (by omega)) ?_ a ha
    intro i hi hend b hb
    have bnd := mem_Ico.mp hb
    have top := mem_Ico.mp hend
    have hh := (hlong i hi).2
    have fit := (hfit i hi).2
    exact mem_Ico.mpr ⟨by omega, by omega⟩

end W101.BoundaryBand

#print axioms W101.BoundaryBand.band
#print axioms W101.BoundaryBand.two_strips
