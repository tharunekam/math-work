import PrefixConditions

namespace FourTermInterval.NeighborPacking

/-- The local branch goal used throughout the dense-width-32 classifier. -/
def DenseBranch (width code : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 58 → 17 ≤ count s 0 32 → Extrema.mask s 0 width = code →
    count s 0 58 ≤ 30

theorem split_dense {width code : Nat}
    (off : DenseBranch (width+1) code)
    (on : DenseBranch (width+1) (code+2^width)) : DenseBranch width code := by
  intro s free dense bits
  have join := mask_append s 0 width 1
  cases e : s width with
  | false =>
    apply off s free dense
    simpa [Extrema.mask, e, bits] using join
  | true =>
    apply on s free dense
    simpa [Extrema.mask, e, bits] using join

theorem conflict_dense {width code a d : Nat}
    (inside : width ≤ 58) (hd : 0 < d) (last : a+3*d < width)
    (present : (Packing.terms a d).all code.testBit = true) : DenseBranch width code := by
  intro s free _ bits
  have yes : ∀ j ∈ Packing.terms a d, j < width → s j = true := by
    intro j mem small
    exact (known_prefix_bits bits j small).trans (List.all_eq_true.mp present j mem)
  apply False.elim
  exact free a d hd (by omega) (yes _ (by simp [Packing.terms]) (by omega))
    (yes _ (by simp [Packing.terms]) (by omega)) (yes _ (by simp [Packing.terms]) (by omega))
    (yes _ (by simp [Packing.terms]) last)

theorem finish_dense (root : DenseBranch 0 0) {s : Nat → Bool} (h : Free s 58)
    (card : 17 ≤ count s 0 32) : count s 0 58 ≤ 30 := root s h card rfl

#print axioms split_dense
#print axioms conflict_dense
end FourTermInterval.NeighborPacking
