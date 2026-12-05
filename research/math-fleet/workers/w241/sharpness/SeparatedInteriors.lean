import OrderedRun

namespace W241Bounds.OrderedRun

open W40Coloring

/-- Two oppositely colored increasing sequences sharing their outer entries
cannot share an interior entry. The conflicting triple uses those outer entries. -/
theorem opposite_interiors_disjoint {h : Coloring} {xs ys : List Point}
    (neg : OrderedMonochromatic h false xs) (pos : OrderedMonochromatic h true ys)
    (first : entry xs 0 = entry ys 0)
    (last : entry xs (xs.length - 1) = entry ys (ys.length - 1))
    {i j : Nat} (hi : 0 < i) (hix : i + 1 < xs.length)
    (hj : 0 < j) (hjy : j + 1 < ys.length) :
    entry xs i ≠ entry ys j := by
  intro shared
  have a := neg.2 0 i (xs.length - 1) hi (by omega) (by omega)
  have b := pos.2 0 j (ys.length - 1) hj (by omega) (by omega)
  rw [first, last, shared] at a
  exact Bool.false_ne_true (a.symm.trans b)

/-- For opposite monochromatic sequences of length at least two, every
common point is the initial point of both or the final point of both. -/
theorem shared_entry_is_common_endpoint {h : Coloring} {xs ys : List Point}
    (neg : OrderedMonochromatic h false xs) (pos : OrderedMonochromatic h true ys)
    (nx : 1 < xs.length) (ny : 1 < ys.length)
    (first : entry xs 0 = entry ys 0)
    (last : entry xs (xs.length - 1) = entry ys (ys.length - 1))
    {i j : Nat} (ix : i < xs.length) (jy : j < ys.length)
    (shared : entry xs i = entry ys j) :
    (i = 0 ∧ j = 0) ∨ (i + 1 = xs.length ∧ j + 1 = ys.length) := by
  by_cases iz : i = 0
  · subst i
    left
    refine ⟨rfl, ?_⟩
    by_cases jz : j = 0
    · exact jz
    · have lt := pos.1 0 j (by omega) jy
      rw [← first, shared] at lt
      exact (Nat.lt_irrefl _ lt).elim
  by_cases ilast : i + 1 = xs.length
  · right
    refine ⟨ilast, ?_⟩
    by_cases jlast : j + 1 = ys.length
    · exact jlast
    · have lt := pos.1 j (ys.length - 1) (by omega) (by omega)
      have ii : xs.length - 1 = i := by omega
      rw [← last, ii, shared] at lt
      exact (Nat.lt_irrefl _ lt).elim
  by_cases jz : j = 0
  · subst j
    have lt := neg.1 0 i (by omega) ix
    rw [first, shared] at lt
    exact (Nat.lt_irrefl _ lt).elim
  by_cases jlast : j + 1 = ys.length
  · have lt := neg.1 i (xs.length - 1) (by omega) (by omega)
    have jj : ys.length - 1 = j := by omega
    rw [last, jj, shared] at lt
    exact (Nat.lt_irrefl _ lt).elim
  exact (opposite_interiors_disjoint neg pos first last (by omega) (by omega)
    (by omega) (by omega) shared).elim

#print axioms opposite_interiors_disjoint
#print axioms shared_entry_is_common_endpoint

end W241Bounds.OrderedRun
