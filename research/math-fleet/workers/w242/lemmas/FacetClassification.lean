import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

namespace DurerFleet

open Set

/-- A supporting plane selects exactly the face spanned by the vertices that it contains. -/
theorem exposed_eq_hull_vertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset E) (F : Set E) (hF : IsExposed ℝ (convexHull ℝ (S : Set E)) F) :
    F = convexHull ℝ ((S : Set E) ∩ F) := by
  have hcomp := hF.isCompact (S.finite_toSet.isCompact_convexHull ℝ)
  have hconv := hF.convex (convex_convexHull ℝ (S : Set E))
  have hext : F.extremePoints ℝ ⊆ (S : Set E) ∩ F := by
    intro x hx
    exact ⟨extremePoints_convexHull_subset (hF.isExtreme.extremePoints_subset_extremePoints hx),
      extremePoints_subset hx⟩
  refine Set.Subset.antisymm ?_ (convexHull_min inter_subset_right hconv)
  exact (closure_convexHull_extremePoints hcomp hconv).symm.subset.trans <|
    closure_minimal (convexHull_mono hext)
      ((S.finite_toSet.subset inter_subset_left).isClosed_convexHull ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spanning family of n+1 points in dimension n is an affine basis. -/
noncomputable def basisOfHullInterior [FiniteDimensional ℝ E] {n : ℕ}
    (p : Fin (n + 1) → E) (hdim : Module.finrank ℝ E = n)
    (h : (interior (convexHull ℝ (range p))).Nonempty) : AffineBasis (Fin (n + 1)) ℝ E := by
  have hs : affineSpan ℝ (range p) = ⊤ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp h
  have hv : vectorSpan ℝ (range p) = ⊤ := by
    rw [← direction_affineSpan, hs, AffineSubspace.direction_top]
  refine ⟨p, (affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin _)).2 ?_, hs⟩
  rw [hv, finrank_top]
  exact hdim

/-- The hull of an indexed set of vertices. -/
def vertexHull {ι : Type*} (p : ι → E) (t : Finset ι) : Set E :=
  convexHull ℝ (p '' (t : Set ι))

/-- Every exposed face is indexed by exactly the original vertices that lie on it. -/
theorem exposed_eq_vertexHull {ι : Type*} [Fintype ι] (p : ι → E)
    (F : Set E) (hF : IsExposed ℝ (convexHull ℝ (range p)) F) :
    ∃ t : Finset ι, F = vertexHull p t ∧ ∀ i, i ∈ t ↔ p i ∈ F := by
  classical
  let S := Finset.univ.image p
  let t := Finset.univ.filter (fun i => p i ∈ F)
  have hS : (S : Set E) = range p := by simp [S]
  have heq : ((S : Set E) ∩ F) = p '' (t : Set ι) := by
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      rw [hS] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, by simpa [t] using hxF, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by rw [hS]; exact ⟨i, rfl⟩, (Finset.mem_filter.mp hi).2⟩
  refine ⟨t, ?_, fun i => by simp [t]⟩
  calc F = convexHull ℝ ((S : Set E) ∩ F) :=
          exposed_eq_hull_vertices S F (by rwa [hS])
       _ = vertexHull p t := by rw [heq]; rfl

/-- In a simplex the dimension of a nonempty indexed hull counts its vertices minus one. -/
theorem finrank_vertexHull {ι : Type*} {p : ι → E} (hp : AffineIndependent ℝ p)
    {t : Finset ι} {k : ℕ} (hc : t.card = k + 1) :
    Module.finrank ℝ (vectorSpan ℝ (vertexHull p t)) = k := by
  classical
  unfold vertexHull
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [← Finset.coe_image]
  exact hp.finrank_vectorSpan_image_finset hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the barycentric coordinates indexed by t is maximized exactly on their face. -/
theorem exposed_vertexHull [FiniteDimensional ℝ E] (b : AffineBasis ι ℝ E)
    (t : Finset ι) (ht : t.Nonempty) :
    IsExposed ℝ (convexHull ℝ (range b)) (vertexHull b t) ∧
      ∀ j, b j ∈ vertexHull b t ↔ j ∈ t := by
  classical
  let P := convexHull ℝ (range b)
  let L : StrongDual ℝ E := ∑ i ∈ t, (b.coord i).linear.toContinuousLinearMap
  let F := L.toExposed P
  have hL (x : E) : L x = (∑ i ∈ t, b.coord i x) - ∑ i ∈ t, b.coord i 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [L, _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [LinearMap.coe_toContinuousLinearMap\']
    simpa only [vsub_eq_sub, sub_zero] using (b.coord i).linearMap_vsub x (0 : E)
  have hv (j : ι) : (∑ i ∈ t, b.coord i (b j)) = if j ∈ t then 1 else 0 := by
    simp [AffineBasis.coord_apply]
  have hmemP (j : ι) : b j ∈ P := subset_convexHull ℝ _ ⟨j, rfl⟩
  have hbound {x : E} (hx : x ∈ P) : (∑ i ∈ t, b.coord i x) ≤ 1 := by
    have hx' : ∀ i, 0 ≤ b.coord i x := by
      change x ∈ convexHull ℝ (range b) at hx
      rw [b.convexHull_eq_nonneg_coord] at hx
      exact hx
    calc
      _ ≤ ∑ i, b.coord i x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
        (fun i _ _ => hx' i)
      _ = 1 := b.sum_coord_apply_eq_one x
  have agrees (j : ι) : b j ∈ F ↔ j ∈ t := by
    change (b j ∈ P ∧ ∀ y ∈ P, L y ≤ L (b j)) ↔ j ∈ t
    constructor
    · intro hj
      by_contra hj'
      obtain ⟨k, hk⟩ := ht
      have h := hj.2 (b k) (hmemP k)
      rw [hL, hL, hv, hv, if_pos hk, if_neg hj'] at h
      linarith
    · intro hj
      refine ⟨hmemP j, fun y hy => ?_⟩
      rw [hL, hL, hv, if_pos hj]
      exact sub_le_sub_right (hbound hy) _
  have hF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨u, hFu, hu⟩ := exposed_eq_vertexHull b F hF
  have hut : u = t := Finset.ext (fun i => (hu i).trans (agrees i))
  subst u
  rw [← hFu]
  exact ⟨hF, agrees⟩

/-- Intersecting two simplex faces retains their common vertices. -/
theorem inter_vertexHull (b : AffineBasis ι ℝ E) (s t : Finset ι) :
    vertexHull b s ∩ vertexHull b t = vertexHull b (s ∩ t) := by
  classical
  let S := Finset.univ.image b
  have hS : (S : Set E) = range b := by simp [S]
  have hi : AffineIndependent ℝ (fun x : (S : Set E) => x.val) := by
    rw [hS]
    exact b.ind.range
  have hs : s.image b ⊆ S := Finset.image_subset_image (Finset.subset_univ s)
  have ht : t.image b ⊆ S := Finset.image_subset_image (Finset.subset_univ t)
  simpa only [vertexHull, Finset.coe_inter, Finset.coe_image, Set.image_inter b.ind.injective]
    using (hi.convexHull_inter hs ht).symm

/-- Nonempty exposed faces of dimension k are spanned by exactly k+1 basis vertices. -/
theorem face_vertices_card (b : AffineBasis ι ℝ E) (F : Set E) {k : ℕ}
    (hF : IsExposed ℝ (convexHull ℝ (range b)) F) (hne : F.Nonempty)
    (hd : Module.finrank ℝ (vectorSpan ℝ F) = k) :
    ∃ t : Finset ι, t.card = k + 1 ∧ F = vertexHull b t := by
  obtain ⟨t, hFt, _⟩ := exposed_eq_vertexHull b F hF
  have ht : t.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hFt, he] at hne
    simpa only [vertexHull, Finset.coe_empty, Set.image_empty, convexHull_empty, Set.not_nonempty_empty] using hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr ht))
  have hdim := finrank_vertexHull b.ind (show t.card = m + 1 from hm)
  rw [← hFt, hd] at hdim
  exact ⟨t, hdim.symm ▸ hm, hFt⟩

/-- The facet opposite a given vertex. -/
def tetraFacet (b : AffineBasis (Fin 4) ℝ E) (i : Fin 4) : Set E :=
  vertexHull b (Finset.univ.erase i)

private lemma three_vertices (i : Fin 4) : (Finset.univ.erase i).card = 3 := by
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem mem_tetraFacet_vertex [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    (i j : Fin 4) : b j ∈ tetraFacet b i ↔ j ≠ i := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [three_vertices]; decide)
  simpa [tetraFacet] using (exposed_vertexHull b (Finset.univ.erase i) hne).2 j

theorem tetraFacet_injective [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    Function.Injective (tetraFacet b) := by
  intro i j hij
  by_contra h
  have hm := (mem_tetraFacet_vertex b j i).2 h
  rw [← hij] at hm
  exact (mem_tetraFacet_vertex b i i).1 hm rfl

private lemma indexed_hull_nonempty (p : ι → E) {t : Finset ι} (ht : t.Nonempty) :
    (vertexHull p t).Nonempty := by
  obtain ⟨i, hi⟩ := ht
  exact ⟨p i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

/-- These predicates are definitionally the face conditions in the registered problem. -/
def faceFamily (P : Set E) (k : ℕ) : Set (Set E) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

theorem tetraFacet_mem [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) (i : Fin 4) :
    tetraFacet b i ∈ faceFamily (convexHull ℝ (range b)) 2 := by
  have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by rw [three_vertices]; decide)
  exact ⟨(exposed_vertexHull b _ hne).1, indexed_hull_nonempty b hne,
    finrank_vertexHull b.ind (three_vertices i)⟩

theorem eq_tetraFacet_of_mem (b : AffineBasis (Fin 4) ℝ E) {F : Set E}
    (hF : F ∈ faceFamily (convexHull ℝ (range b)) 2) : ∃ i, tetraFacet b i = F := by
  obtain ⟨t, ht, hFt⟩ := face_vertices_card b F hF.1 hF.2.1 hF.2.2
  have hco : tᶜ.card = 1 := by rw [Finset.card_compl, ht]; decide
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hco
  have ht' : t = Finset.univ.erase i := by
    calc
      t = tᶜᶜ := (compl_compl t).symm
      _ = ({i} : Finset (Fin 4))ᶜ := by rw [hi]
      _ = Finset.univ.erase i := by ext j; simp
  exact ⟨i, by simpa [tetraFacet, ht'] using hFt.symm⟩

/-- Enumerate all exposed facets by the omitted vertex. -/
noncomputable def tetraFacetEquiv [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    Fin 4 ≃ faceFamily (convexHull ℝ (range b)) 2 :=
  Equiv.ofBijective (fun i => ⟨tetraFacet b i, tetraFacet_mem b i⟩)
    ⟨fun _ _ h => tetraFacet_injective b (congrArg Subtype.val h), fun F => by
      obtain ⟨i, hi⟩ := eq_tetraFacet_of_mem b F.property
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The base facet is opposite vertex 3. Each other facet is hinged to it. -/
def baseHinges (b : AffineBasis (Fin 4) ℝ E) : Set (Set E) :=
  {e | ∃ i : Fin 4, i ≠ 3 ∧ e = tetraFacet b i ∩ tetraFacet b 3}

theorem tetraFacet_inter_is_edge [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    {i j : Fin 4} (hij : i ≠ j) :
    tetraFacet b i ∩ tetraFacet b j ∈ faceFamily (convexHull ℝ (range b)) 1 := by
  let t := Finset.univ.erase i ∩ Finset.univ.erase j
  have heq : t = (Finset.univ.erase i).erase j := by
    ext k
    simp [t, and_comm]
  have hcard : t.card = 2 := by
    have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
    rw [heq, Finset.card_erase_of_mem hj, three_vertices]
  have ht : t.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  have hface : tetraFacet b i ∩ tetraFacet b j = vertexHull b t :=
    inter_vertexHull b _ _
  rw [hface]
  exact ⟨(exposed_vertexHull b t ht).1, indexed_hull_nonempty b ht,
    finrank_vertexHull b.ind hcard⟩

theorem baseHinges_subset_edges [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    baseHinges b ⊆ faceFamily (convexHull ℝ (range b)) 1 := by
  rintro e ⟨i, hi, rfl⟩
  exact tetraFacet_inter_is_edge b hi

theorem facet_inter_mem_baseHinges_iff [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    {i j : Fin 4} (hij : i ≠ j) :
    (tetraFacet b i ∩ tetraFacet b j) ∈ baseHinges b ↔ i = 3 ∨ j = 3 := by
  constructor
  · rintro ⟨k, _, heq⟩
    by_cases hi : i = 3
    · exact Or.inl hi
    right
    by_contra hj
    have hm : b 3 ∈ tetraFacet b i ∩ tetraFacet b j :=
      ⟨(mem_tetraFacet_vertex b i 3).2 (Ne.symm hi),
       (mem_tetraFacet_vertex b j 3).2 (Ne.symm hj)⟩
    rw [heq] at hm
    exact (mem_tetraFacet_vertex b 3 3).1 hm.2 rfl
  · rintro (rfl | rfl)
    · exact ⟨j, Ne.symm hij, Set.inter_comm _ _⟩
    · exact ⟨i, hij, rfl⟩

theorem facet_index_val [FiniteDimensional ℝ E] (b : AffineBasis (Fin 4) ℝ E)
    (F : faceFamily (convexHull ℝ (range b)) 2) :
    tetraFacet b ((tetraFacetEquiv b).symm F) = F.val :=
  congrArg Subtype.val ((tetraFacetEquiv b).apply_symm_apply F)

end DurerFleet
