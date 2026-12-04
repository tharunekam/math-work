import ModelCertificate
import ProjectionsData

namespace PerkelCertificate

noncomputable section

deriving instance Inhabited for Data.ProjectionRange

theorem bounds_on_hull {vs : List GVec} {n : GVec} {lo hi : Golden}
    (h : ∀ v ∈ vs, Golden.Nonnegative ((n.dot v).sub lo) ∧
      Golden.Nonnegative (hi.sub (n.dot v))) :
    ∀ x ∈ hull vs, lo.eval ≤ n.linear x ∧ n.linear x ≤ hi.eval := by
  have hl : hull vs ⊆ {x | lo.eval ≤ n.linear x} := by
    apply convexHull_min _ (convex_halfSpace_ge n.linear.isLinear lo.eval)
    rintro x ⟨v, hv, rfl⟩
    have hh := Golden.nonnegative_sound _ (h v hv).1
    simp only [Golden.eval_sub, ← GVec.linear_eval] at hh
    dsimp
    linarith only [hh]
  have hu : hull vs ⊆ {x | n.linear x ≤ hi.eval} := by
    apply convexHull_min _ (convex_halfSpace_le n.linear.isLinear hi.eval)
    rintro x ⟨v, hv, rfl⟩
    have hh := Golden.nonnegative_sound _ (h v hv).2
    simp only [Golden.eval_sub, ← GVec.linear_eval] at hh
    dsimp
    linarith only [hh]
  intro x hx
  exact ⟨hl hx, hu hx⟩

noncomputable def RangeValid (r : Data.ProjectionRange) : Prop :=
  r.object < 228 ∧ r.axis < Data.normals.size ∧
  ∀ v ∈ objectVertices witness r.object,
    Golden.Nonnegative ((Data.normals[r.axis]!.dot v).sub r.low) ∧
    Golden.Nonnegative (r.high.sub (Data.normals[r.axis]!.dot v))

noncomputable instance (r : Data.ProjectionRange) : Decidable (RangeValid r) := by
  unfold RangeValid; infer_instance

noncomputable def CacheValid : Prop :=
  ∀ k ∈ List.range Data.projectionCache.size, RangeValid Data.projectionCache[k]!
noncomputable instance : Decidable CacheValid := by unfold CacheValid; infer_instance

noncomputable def Gap (a b : Data.ProjectionRange) : Prop :=
  a.axis = b.axis ∧ (Golden.Positive (b.low.sub a.high) ∨ Golden.Positive (a.low.sub b.high))
noncomputable instance (a b : Data.ProjectionRange) : Decidable (Gap a b) := by unfold Gap; infer_instance

theorem range_sound {r : Data.ProjectionRange} (h : RangeValid r) :
    ∀ x ∈ objectSolid witness r.object,
      r.low.eval ≤ Data.normals[r.axis]!.linear x ∧
      Data.normals[r.axis]!.linear x ≤ r.high.eval :=
  bounds_on_hull h.2.2

theorem range_gap_sound {a b : Data.ProjectionRange} (ha : RangeValid a) (hb : RangeValid b)
    (hgap : Gap a b) : Disjoint (objectSolid witness a.object) (objectSolid witness b.object) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  obtain ⟨hal, hau⟩ := range_sound ha x hxa
  obtain ⟨hbl, hbu⟩ := range_sound hb x hxb
  have he : a.axis = b.axis := hgap.1
  rw [he] at hal hau
  rcases hgap.2 with hg | hg
  · have hh := Golden.positive_sound _ hg
    rw [Golden.eval_sub] at hh
    linarith only [hh, hau, hbl]
  · have hh := Golden.positive_sound _ hg
    rw [Golden.eval_sub] at hh
    linarith only [hh, hbu, hal]

noncomputable def PairCheck (i j : Nat) : Prop :=
  ∃ a ∈ Data.slots[i]!, ∃ b ∈ Data.slots[j]!,
    a < Data.projectionCache.size ∧ b < Data.projectionCache.size ∧
    Data.projectionCache[a]!.object = i ∧ Data.projectionCache[b]!.object = j ∧
    Gap Data.projectionCache[a]! Data.projectionCache[b]!

noncomputable instance (i j : Nat) : Decidable (PairCheck i j) := by unfold PairCheck; infer_instance

theorem pair_check_sound (hcache : CacheValid) {i j : Nat} (h : PairCheck i j) :
    Disjoint (objectSolid witness i) (objectSolid witness j) := by
  obtain ⟨a, _, b, _, ha, hb, hia, hib, hgap⟩ := h
  have h := range_gap_sound (hcache a (List.mem_range.mpr ha))
    (hcache b (List.mem_range.mpr hb)) hgap
  simpa only [hia, hib] using h

noncomputable def CoverageRow (i : Nat) : Prop :=
  ∀ j ∈ List.range 228, i < j → ¬related witness i j → PairCheck i j
noncomputable instance (i : Nat) : Decidable (CoverageRow i) := by unfold CoverageRow; infer_instance

theorem related_symm (m : Model) (i j : Nat) : related m i j ↔ related m j i := by
  unfold related isEnd
  aesop

theorem coverage_sound (hcache : CacheValid)
    (hrows : ∀ i ∈ List.range 228, CoverageRow i) :
    ∀ i : Fin 228, ∀ j : Fin 228, ¬related witness i j →
      Disjoint (objectSolid witness i) (objectSolid witness j) := by
  intro i j hn
  rcases lt_trichotomy i.val j.val with hl | he | hg
  · exact pair_check_sound hcache (hrows i (List.mem_range.mpr i.isLt)
      j (List.mem_range.mpr j.isLt) hl hn)
  · exact False.elim (hn (Or.inl he))
  · have hn' : ¬related witness j i := by rw [related_symm]; exact hn
    exact (pair_check_sound hcache (hrows j (List.mem_range.mpr j.isLt)
      i (List.mem_range.mpr i.isLt) hg hn')).symm

end

end PerkelCertificate
