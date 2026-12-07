import StripFlow
import StripCardinality

open scoped BigOperators

namespace OblongPacking

/-- An attainable scan uses distinct tile labels, with either side of each chosen tile. -/
def AttainableScanCount (K : Finset ℕ) (side count : ℕ) : Prop :=
  ∃ T ⊆ K, T.card = count ∧ ∃ d : ℕ → ℕ,
    (∀ k ∈ T, d k = k ∨ d k = k + 1) ∧ ∑ k ∈ T, d k = side

/-- The labels of a nonempty tiled square admit at least two different scan counts.
The two scan equalities say the horizontal and vertical scans are filled.
Only the size, bounds, scan, and area consequences of a coordinate tiling are needed. -/
theorem alternative_scan_count (K : Finset ℕ) (S : ℕ) (nonempty : K.Nonempty)
    (left bottom width height : ℕ → ℕ)
    (positive : ∀ k ∈ K, 0 < k)
    (sizes : ∀ k ∈ K, (width k = k ∧ height k = k+1) ∨
      (width k = k+1 ∧ height k = k))
    (rightBound : ∀ k ∈ K, left k + width k ≤ S)
    (topBound : ∀ k ∈ K, bottom k + height k ≤ S)
    (fillRows : ∀ t < S,
      (∑ k ∈ K.filter (fun i => bottom i ≤ t ∧ t < bottom i + height i), width k) = S)
    (fillCols : ∀ t < S,
      (∑ k ∈ K.filter (fun i => left i ≤ t ∧ t < left i + width i), height k) = S)
    (area : (∑ k ∈ K, k*(k+1)) = S^2) (r : ℕ) :
    ∃ t, AttainableScanCount K S t ∧ t ≠ r := by
  classical
  by_contra no
  have unique (t) (ht : AttainableScanCount K S t) : t = r := by
    by_contra h
    exact no ⟨t,ht,h⟩
  have wside (k) (hk : k ∈ K) : width k = k ∨ width k = k+1 := by
    rcases sizes k hk with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hside (k) (hk : k ∈ K) : height k = k ∨ height k = k+1 := by
    rcases sizes k hk with h | h
    · exact Or.inr h.2
    · exact Or.inl h.2
  have count_cut (lo d across : ℕ → ℕ)
      (facets : ∀ k ∈ K, across k = k ∨ across k = k+1)
      (filled : ∀ t < S, (∑ k ∈ K.filter (fun i => lo i ≤ t ∧ t < lo i + d i), across k) = S)
      (t : ℕ) (ht : t < S) :
      (K.filter fun i => lo i ≤ t ∧ t < lo i + d i).card = r := by
    apply unique
    exact ⟨_, Finset.filter_subset _ _, rfl, across,
      fun k hk => facets k (Finset.mem_filter.mp hk).1, filled t ht⟩
  have rowCount := count_cut bottom height width wside fillRows
  have colCount := count_cut left width height hside fillCols
  have yb (k) (hk : k ∈ K) : bottom k < bottom k + height k ∧ bottom k + height k ≤ S := by
    have hp := positive k hk
    rcases hside k hk with h | h <;> exact ⟨by omega,topBound k hk⟩
  have xb (k) (hk : k ∈ K) : left k < left k + width k ∧ left k + width k ≤ S := by
    have hp := positive k hk
    rcases wside k hk with h | h <;> exact ⟨by omega,rightBound k hk⟩
  have count : K.card = r^2 := by
    apply strip_card_of_equal_paths K bottom (fun k => bottom k + height k) S r yb rowCount
    intro m path
    obtain ⟨T, hT, hm, hs, _⟩ := path.support (fun k hk => (yb k hk).1)
    apply unique m
    refine ⟨T,hT,hm,height,fun k hk => hside k (hT hk),?_⟩
    simpa using hs
  have total_length (lo d : ℕ → ℕ)
      (hb : ∀ k ∈ K, lo k < lo k + d k ∧ lo k + d k ≤ S)
      (hc : ∀ t < S, (K.filter fun i => lo i ≤ t ∧ t < lo i + d i).card = r) :
      (∑ k ∈ K, d k) = r*S := by
    have hz := strip_cut_telescope K lo (fun k => lo k+d k) S r hb hc (fun y => (y : ℤ))
    have hz' : (∑ k ∈ K, (d k : ℤ)) = (r : ℤ)*S := by simpa using hz
    exact_mod_cast hz'
  have perimeter : (∑ k ∈ K, (2*k+1)) = 2*r*S := by
    calc
      _ = ∑ k ∈ K, (width k + height k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rcases sizes k hk with ⟨hw,hh⟩ | ⟨hw,hh⟩ <;> omega
      _ = (∑ k ∈ K, width k) + (∑ k ∈ K, height k) := Finset.sum_add_distrib
      _ = 2*r*S := by rw [total_length left width xb colCount, total_length bottom height yb rowCount]; ring
  exact nonempty.ne_empty (strip_labels_empty K r S count perimeter area)

end OblongPacking
