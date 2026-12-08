import Mathlib

namespace W163.ProjectedRankClusters

/-- Two members of the same shifted rank ball differ by a member of the
unshifted twice-radius ball, with the strict threshold used in the proof. -/
theorem exceptional_difference {E G : Type*}
    [AddCommGroup E] [AddCommGroup G]
    (M : E →+ G) (rank : G → ℕ)
    (subadd : ∀ x y, rank (x + y) ≤ rank x + rank y)
    (T : G) (hT : T + T = 0) {R : ℕ} {a b : E}
    (ha : 2 * rank (M a + T) < R)
    (hb : 2 * rank (M b + T) < R) :
    rank (M (a + b)) < R := by
  have he : (M a + T) + (M b + T) = M (a + b) := by
    rw [map_add]
    calc
      (M a + T) + (M b + T) = (M a + M b) + (T + T) := by abel
      _ = M a + M b := by rw [hT, add_zero]
  have hh := subadd (M a + T) (M b + T)
  rw [he] at hh
  omega

/-- A projected translated cluster lies inside one translate of the
projected unshifted ball. No assumption that either set is a subspace. -/
theorem projected_translate {E P : Type*}
    [AddCommGroup E] [AddCommGroup P]
    (pi : E →+ P) (A B : Set E) (a0 : E)
    (h0 : a0 + a0 = 0)
    (h : ∀ a ∈ A, a + a0 ∈ B) :
    pi '' A ⊆ (fun x : E => pi x + pi a0) '' B := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a + a0, h a ha, ?_⟩
  rw [map_add, add_assoc, ← map_add, h0, map_zero, add_zero]

/-- Restricting an additive map to any subgroup embeds its kernel into the
unrestricted kernel; this is the finite-cardinality input to rank loss. -/
theorem restricted_kernel_card {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (S : AddSubgroup V) [Fintype S] (f : V →+ W) :
    Fintype.card {s : S // f (s : V) = 0} ≤
      Fintype.card {v : V // f v = 0} := by
  let code : {s : S // f (s : V) = 0} → {v : V // f v = 0} :=
    fun s => ⟨s.val.val, s.property⟩
  have hi : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Subtype.val h
  exact Fintype.card_le_of_injective code hi

/-- After rank-nullity the restriction loss is bounded by the codimension,
even if different coordinate blocks were restricted differently. -/
theorem mixed_rank_loss (n n' r r' z z' : ℕ)
    (hfull : r + z = n) (hrest : r' + z' = n')
    (hker : z' ≤ z) : r ≤ r' + (n - n') := by
  omega

#print axioms exceptional_difference
#print axioms projected_translate
#print axioms restricted_kernel_card
#print axioms mixed_rank_loss

end W163.ProjectedRankClusters
