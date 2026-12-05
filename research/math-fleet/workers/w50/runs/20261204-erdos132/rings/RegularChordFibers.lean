import RegularChordOrder

namespace Erdos132.RegularChordOrder

/-- The unique upper-semicircle index is the smaller of k and n-k-p.
When p=k=0, the unused value n simply lies outside the original residue range. -/
theorem folded_cosine {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k < n) :
    min k (n-(k+p)) < count n p ∧
    Real.cos (angle n p (min k (n-(k+p)))) = Real.cos (angle n p k) := by
  obtain ⟨j,which,same⟩ := representative hn hp hk
  have bound := j.isLt
  unfold count at bound
  have low : 2*j.val+p ≤ n := by omega
  have eq : j.val = min k (n-(k+p)) := by
    rcases which with eq | eq
    · rw [eq] at low ⊢
      exact (Nat.min_eq_left (by omega)).symm
    · rw [eq] at low ⊢
      exact (Nat.min_eq_right (by omega)).symm
  rw [←eq]
  exact ⟨j.isLt,same⟩

theorem folded_square {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (hk : k < n) (r s : ℝ) :
    sqChord n p r s (min k (n-(k+p))) = sqChord n p r s k := by
  unfold sqChord
  rw [(folded_cosine hn hp hk).2]

/-- Equality at a positive pair of radii is exactly equality of the
arithmetic folded residues. This identifies geometric fibers with the
one- or two-element integer fibers. -/
theorem square_eq_iff_fold {n p u v : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hu : u<n) (hv : v<n) :
    sqChord n p r s u = sqChord n p r s v ↔
      min u (n-(u+p)) = min v (n-(v+p)) := by
  let i : Fin (count n p) := ⟨_,(folded_cosine hn hp hu).1⟩
  let j : Fin (count n p) := ⟨_,(folded_cosine hn hp hv).1⟩
  have cu : sqChord n p r s i.val = sqChord n p r s u := folded_square hn hp hu r s
  have cv : sqChord n p r s j.val = sqChord n p r s v := folded_square hn hp hv r s
  constructor
  · intro h
    have same : i=j := (chord_strict (n := n) (p := p) (by omega) hp hr hs).injective
      (cu.trans (h.trans cv.symm))
    exact congrArg Fin.val same
  · intro h
    exact cu.symm.trans ((congrArg (sqChord n p r s) h).trans cv)

/-- The fiber of a given sorted-list element is the single corresponding
folded-index class. -/
theorem square_eq_representative_iff {n p k : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hk : k<n) (i : Fin (count n p)) :
    sqChord n p r s k = sqChord n p r s i.val ↔ min k (n-(k+p)) = i.val := by
  have b := i.isLt
  unfold count at b
  have ni : i.val < n := by omega
  have low : i.val ≤ n-(i.val+p) := by omega
  rw [square_eq_iff_fold hn hp hr hs hk ni,Nat.min_eq_left low]

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.folded_cosine
#print axioms Erdos132.RegularChordOrder.folded_square
#print axioms Erdos132.RegularChordOrder.square_eq_iff_fold
#print axioms Erdos132.RegularChordOrder.square_eq_representative_iff
