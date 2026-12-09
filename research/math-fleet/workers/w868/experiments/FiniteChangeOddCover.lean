import W868Draft.OddSupportCover

/-!
# FiniteChangeOddCover

Countable triangle-free covers for graphs with finite odd coordinate disagreement, using representatives of the finite-change equivalence classes.
-/

namespace W868.OddSupport

/-- Infinitely supported records may be used as vertices. Finite odd
disagreement on every edge suffices: choose an origin separately in each
equivalence class modulo finite disagreement. -/
theorem cover_of_finite_odd_disagreement {X J D : Type*} [AddGroup D] [Countable D]
    (G : SimpleGraph X) (v : X → J → D)
    (edge : ∀ x y, G.Adj x y → ∃ s : Finset J, Odd s.card ∧
      ∀ j, j ∈ s ↔ v x j ≠ v y j) : Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let diff (x y : X) : Set J := {j | v x j ≠ v y j}
  let near : Setoid X := {
    r := fun x y => (diff x y).Finite
    iseqv := ⟨fun x => by simp [diff],fun {x y} h => by simpa [diff,ne_comm] using h,
      fun {x y z} h k => (h.union k).subset (by
        intro j hj
        by_cases changed : v x j = v y j
        · exact Or.inr (fun eq => hj (changed.trans eq))
        · exact Or.inl changed)⟩ }
  let root (x : X) : X := Quotient.out (Quotient.mk near x)
  have nearRoot (x : X) : (diff x (root x)).Finite :=
    near.symm (@Quotient.exact _ near _ _ (Quotient.out_eq (Quotient.mk near x)))
  let record (x : X) : J →₀ D := ⟨(nearRoot x).toFinset,fun j => v x j-v (root x) j,
    fun j => by simp [diff,sub_eq_zero]⟩
  apply cover_of_odd_difference G record
  intro x y xy
  obtain ⟨s,odd,hs⟩ := edge x y xy
  have related : (diff x y).Finite := s.finite_toSet.subset (fun j hj => (hs j).mpr hj)
  have same : root x = root y := congrArg Quotient.out (@Quotient.sound _ near x y related)
  have support : (record x - record y).support = s := by
    ext j
    rw [Finsupp.mem_support_iff,Finsupp.sub_apply,hs]
    change (v x j-v (root x) j) - (v y j-v (root y) j) ≠ 0 ↔ v x j ≠ v y j
    simp [same,sub_eq_zero]
  rw [support]
  exact odd

end W868.OddSupport

#print axioms W868.OddSupport.cover_of_finite_odd_disagreement
