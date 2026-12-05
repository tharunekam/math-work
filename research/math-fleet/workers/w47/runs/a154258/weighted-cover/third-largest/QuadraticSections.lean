prelude
import CyclicGap

open Lean.Grind

namespace A154258.SparseOrbit

section Quadratic

variable {R : Type} [CommRing R]

def polynomial (a b c x : R) := a*x*x + b*x + c

/-- Three roots of a genuine quadratic over an integral domain coincide
in at least one pair. This uses only the domain laws on products and
differences, so the field may depend on the original prime. -/
theorem quadratic_root_collision (a b c x y z : R) (ha : a ≠ 0)
    (zero_product : ∀ l r : R, l*r=0 ↔ l=0 ∨ r=0)
    (zero_difference : ∀ l r : R, l-r=0 ↔ l=r)
    (hx : polynomial a b c x=0) (hy : polynomial a b c y=0) (hz : polynomial a b c z=0) :
    x=y ∨ x=z ∨ y=z := by
  by_cases hxy : x=y
  · exact Or.inl hxy
  by_cases hxz : x=z
  · exact Or.inr (Or.inl hxz)
  have line (u v : R) (hu : polynomial a b c u=0) (hv : polynomial a b c v=0) (hne : u ≠ v) :
      a*(u+v)+b=0 := by
    have factor : (u-v)*(a*(u+v)+b)=polynomial a b c u-polynomial a b c v := by
      unfold polynomial
      grind
    have zero : (u-v)*(a*(u+v)+b)=0 := by
      rw [factor, hu, hv]
      grind
    exact ((zero_product _ _).mp zero).resolve_left (fun e => hne ((zero_difference _ _).mp e))
  have lhs := line x y hx hy hxy
  have rhs := line x z hx hz hxz
  have difference : a*(y-z)=0 := by grind
  exact Or.inr (Or.inr ((zero_difference _ _).mp (((zero_product _ _).mp difference).resolve_left ha)))

/-- A cyclically parameterized nonzero quadratic yields either no permitted
index or one pair of residue classes, with a repeated representative allowed. -/
theorem quadratic_section (d : Nat) (hd : 0 < d) (f : Nat → R)
    (faithful : ∀ i j, f i = f j ↔ i%d=j%d) (a b c : R) (ha : a ≠ 0)
    (zero_product : ∀ l r : R, l*r=0 ↔ l=0 ∨ r=0)
    (zero_difference : ∀ l r : R, l-r=0 ↔ l=r) :
    ∃ xs : List ClassPair, xs.length ≤ 1 ∧
      (∀ i, polynomial a b c (f i)=0 ↔ hitsAny xs i) := by
  by_cases found : ∃ i, polynomial a b c (f i)=0
  · obtain ⟨i, hi⟩ := found
    by_cases next : ∃ j, polynomial a b c (f j)=0 ∧ f i≠f j
    · obtain ⟨j, hj, diff⟩ := next
      refine ⟨[⟨d,hd,i,j⟩], Nat.le_refl 1, ?_⟩
      intro n
      simp only [hitsAny, List.mem_singleton, exists_eq_left, ClassPair.hits]
      constructor
      · intro hn
        have eqs := (quadratic_root_collision a b c (f i) (f j) (f n) ha
          zero_product zero_difference hi hj hn).resolve_left diff
        exact eqs.elim (fun e => Or.inl ((faithful n i).mp e.symm))
          (fun e => Or.inr ((faithful n j).mp e.symm))
      · rintro (h | h)
        · rw [(faithful n i).mpr h]; exact hi
        · rw [(faithful n j).mpr h]; exact hj
    · refine ⟨[⟨d,hd,i,i⟩], Nat.le_refl 1, ?_⟩
      intro n
      simp only [hitsAny, List.mem_singleton, exists_eq_left, ClassPair.hits, or_self]
      constructor
      · intro hn
        apply (faithful n i).mp
        apply Classical.byContradiction
        intro hne
        exact next ⟨n, hn, fun e => hne e.symm⟩
      · intro h
        rw [(faithful n i).mpr h]
        exact hi
  · refine ⟨[], by decide, ?_⟩
    intro i
    simp only [hitsAny, List.not_mem_nil, false_and, exists_false, iff_false]
    exact fun h => found ⟨i,h⟩

#print axioms quadratic_root_collision
#print axioms quadratic_section

end Quadratic
end A154258.SparseOrbit
