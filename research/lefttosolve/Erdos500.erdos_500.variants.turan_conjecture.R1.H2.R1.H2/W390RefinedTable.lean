import W390Blocks
import W390OrderedEdits
import W390Approximation

/-! Bounding the cost of a table when the vertex coloring changes on a small set. -/

namespace W390RefinedTable

open W390Representatives W390AnchorBlocks

variable {V I J : Type*} [Fintype V]

theorem prediction_change (c d : V → I) (T : I → I → I → Bool) (E : Finset V)
    (h : ∀ v, v ∉ E → d v = c v) :
    tripleError (fun a b z => T (c a) (c b) (c z)) (fun a b z => T (d a) (d b) (d z)) ≤
      3 * (Fintype.card V)^2 * E.card := by
  classical
  let mark (x : V) : ℕ := if x ∈ E then 1 else 0
  have sumMark : (∑ v : V, mark v) = E.card := by
    unfold mark
    rw [← Finset.sum_filter]
    simp
  have point (a b z : V) : disagreement (T (c a) (c b) (c z)) (T (d a) (d b) (d z)) ≤
      mark a + mark b + mark z := by
    have small : disagreement (T (c a) (c b) (c z)) (T (d a) (d b) (d z)) ≤ 1 := by
      unfold disagreement
      split <;> decide
    by_cases ha : a ∈ E
    · simp only [mark, if_pos ha]; omega
    by_cases hb : b ∈ E
    · simp only [mark, if_pos hb]; omega
    by_cases hz : z ∈ E
    · simp only [mark, if_pos hz]; omega
    simp [h a ha, h b hb, h z hz, disagreement]
  calc
    _ ≤ ∑ a : V, ∑ b : V, ∑ z : V, (mark a + mark b + mark z) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum (fun z _ => point a b z)))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, sumMark, Nat.cast_id]
      ring

variable [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype V] in
private theorem absolute_error_as_bit (G : Finset (Finset V)) (a b z : V) (y : Bool) :
    |edgeValue G a b z - (y.toNat : ℝ)| =
      (disagreement (W390Quartets.color G a b z) y : ℝ) := by
  by_cases h : ({a,b,z} : Finset V) ∈ G <;> cases y <;>
    simp [edgeValue, W390Quartets.color, disagreement, h]

theorem tableError_le_tripleError (G : Finset (Finset V)) (c : V → I) (T : I → I → I → Bool) :
    originalTableError c (edgeValue G) (fun i j k => ((T i j k).toNat : ℝ)) ≤
      (tripleError (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z)) : ℝ) := by
  classical
  let loss (t : LabelTriple V) : ℝ :=
    |edgeValue G t.1 t.2.1 t.2.2 - ((T (c t.1) (c t.2.1) (c t.2.2)).toNat : ℝ)|
  calc
    _ ≤ ∑ t : LabelTriple V, loss t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t _ _
      exact abs_nonneg _
    _ = _ := by
      simp only [LabelTriple, Fintype.sum_prod_type, loss, absolute_error_as_bit,
        tripleError, Nat.cast_sum]

omit [Fintype I] [DecidableEq I] in
/-- Even if the new labels merge all exceptional vertices into one block, the
error penalty is at most three times their mass. -/
theorem refined_error (G : Finset (Finset V)) (c : V → I) (f : V → J) (old : J → I)
    (T : I → I → I → Bool) (E : Finset V) (h : ∀ v, v ∉ E → old (f v) = c v) :
    originalTableError f (edgeValue G)
        (fun i j k => ((T (old i) (old j) (old k)).toNat : ℝ)) ≤
      (tripleError (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z)) : ℝ) +
      3 * (Fintype.card V : ℝ)^2 * (E.card : ℝ) := by
  have change := prediction_change c (fun v => old (f v)) T E h
  have tri := triple_triangle (W390Quartets.color G) (fun a b z => T (c a) (c b) (c z))
    (fun a b z => T (old (f a)) (old (f b)) (old (f z)))
  have hnat := tri.trans (Nat.add_le_add_left change _)
  apply (tableError_le_tripleError G f (fun i j k => T (old i) (old j) (old k))).trans
  exact_mod_cast hnat

end W390RefinedTable
