module

public import HostCubicBase

public section

namespace Erdos552.HostCubic

/-- Counting the four core vertices, the six distinct boundary vertices, and
at most one additional vertex determines the order of the host. -/
theorem order_from_frame {n : Nat} (core : Fin 4 → Fin n) (boundary : Fin 6 → Fin n)
    (hc : Injective core) (hb : Injective boundary)
    (disjoint : ∀ i j, core i ≠ boundary j)
    (unique : ∀ u v : Fin n, (∀ i, u ≠ core i) → (∀ j, u ≠ boundary j) →
      (∀ i, v ≠ core i) → (∀ j, v ≠ boundary j) → u = v) :
    n = 10 ∨ n = 11 := by
  let names := (List.finRange 4).map core ++ (List.finRange 6).map boundary
  have nodup : names.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map core (fun i j hij e => hij (hc e)) (List.nodup_finRange _),
      List.Pairwise.map boundary (fun i j hij e => hij (hb e)) (List.nodup_finRange _), ?_⟩
    intro a ha b hbb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hbb
    exact disjoint i j
  have ten : names.length = 10 := by simp [names]
  have lower := nodup.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  rw [List.length_finRange, ten] at lower
  have outside (v : Fin n) (hv : v ∉ names) : (∀ i, v ≠ core i) ∧ (∀ j, v ≠ boundary j) := by
    constructor
    · intro i eq
      apply hv
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange _, eq.symm⟩))
    · intro j eq
      apply hv
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, eq.symm⟩))
  by_cases ex : ∃ x : Fin n, x ∉ names
  · obtain ⟨x, hx⟩ := ex
    have covers : List.finRange n ⊆ x :: names := by
      intro v _
      by_cases hv : v ∈ names
      · exact List.mem_cons.mpr (.inr hv)
      · exact List.mem_cons.mpr (.inl (unique v x (outside v hv).1 (outside v hv).2
          (outside x hx).1 (outside x hx).2))
    have upper := (List.nodup_finRange n).length_le_of_subset covers
    simp only [List.length_finRange, List.length_cons, ten] at upper
    omega
  · have covers : List.finRange n ⊆ names := by
      intro v _
      apply Classical.byContradiction
      intro hv
      exact ex ⟨v, hv⟩
    have upper := (List.nodup_finRange n).length_le_of_subset covers
    rw [List.length_finRange, ten] at upper
    omega

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.order_from_frame
