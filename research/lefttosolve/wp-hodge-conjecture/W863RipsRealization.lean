import W863PrismCoordinates
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-! A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

def Carrier (c : ι → E) (δ : ℝ) : Set (Point ι) :=
  {t | ∀ i j, 0 < t.val i → 0 < t.val j → dist (c i) (c j) < δ}

def face (F : Finset ι) : Set (Point ι) :=
  {t | ∀ i, i ∉ F → t.val i = 0}

omit [Fintype ι] in
/-- Nonempty cliques, including all singletons, form an actual finite-vertex
abstract simplicial complex when the radius is positive. -/
def complex (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : AbstractSimplicialComplex ι where
  faces := {F | F.Nonempty ∧ ∀ i ∈ F, ∀ j ∈ F, dist (c i) (c j) < δ}
  isRelLowerSet_faces := fun {_} hF =>
    ⟨hF.1, fun _ sub hn => ⟨hn, fun i hi j hj => hF.2 i (sub hi) j (sub hj)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    intro i hi j hj
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, dist_self]
    exact hδ

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero

theorem mem_carrier_iff_face (c : ι → E) {δ : ℝ} (hδ : 0 < δ) (t : Point ι) :
    t ∈ Carrier c δ ↔ ∃ F ∈ (complex c hδ).faces, t ∈ face F := by
  classical
  constructor
  · intro ht
    let F := Finset.univ.filter (fun i => 0 < t.val i)
    have memF (i : ι) : i ∈ F ↔ 0 < t.val i := by simp [F]
    obtain ⟨i, hi⟩ := positive_coordinate t
    refine ⟨F, ⟨⟨i, (memF i).mpr hi⟩, fun a ha b hb => ht _ _ ((memF _).mp ha) ((memF _).mp hb)⟩, ?_⟩
    intro a ha
    exact (le_of_not_gt (fun hp => ha ((memF a).mpr hp))).antisymm (t.property.1 a)
  · rintro ⟨F, hF, ht⟩ i j hi hj
    have contained (a : ι) (ha : 0 < t.val a) : a ∈ F := by
      by_contra hn
      exact ha.ne' (ht a hn)
    exact hF.2 i (contained i hi) j (contained j hj)

theorem carrier_eq (c : ι → E) {δ : ℝ} (hδ : 0 < δ) :
    Carrier c δ = ⋃ F : ↥(complex c hδ).faces, face F.val := by
  ext t
  rw [mem_carrier_iff_face c hδ, Set.mem_iUnion]
  constructor
  · rintro ⟨F, hF, ht⟩
    exact ⟨⟨F, hF⟩, ht⟩
  · rintro ⟨⟨F, hF⟩, ht⟩
    exact ⟨F, hF, ht⟩

theorem face_closed (F : Finset ι) : IsClosed (face F) := by
  classical
  have eqn : face F = ⋂ i : {i : ι // i ∉ F}, {t : Point ι | t.val i.val = 0} := by
    ext t
    change (∀ i, i ∉ F → t.val i = 0) ↔ _
    rw [Set.mem_iInter]
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [eqn]
  exact isClosed_iInter fun i =>
    isClosed_eq ((continuous_apply i.val).comp continuous_subtype_val) continuous_const

theorem carrier_closed (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsClosed (Carrier c δ) := by
  classical
  rw [carrier_eq c hδ]
  exact isClosed_iUnion_of_finite fun F => face_closed F.val

theorem carrier_compact (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsCompact (Carrier c δ) :=
  (carrier_closed c hδ).isCompact

end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]

/-- Retraction of the abstract carrier's barycentric realization into X. -/
noncomputable def realize {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E))
    (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X) :
    C(↥(Carrier c δ), X) := by
  let f : ↥(Carrier c δ) → E := fun t => R (barycenter c t.val)
  have hf : Continuous f :=
    R.continuous.comp ((continuous_barycenter c).comp continuous_subtype_val)
  have mem (t : ↥(Carrier c δ)) : f t ∈ X := by
    obtain ⟨j, hj⟩ := positive_coordinate t.val
    exact near (c j) (inX j) _ (dist_barycenter_lt c t.val (c j) fun i hi =>
      t.property i j hi hj)
  exact ⟨fun t => ⟨f t, mem t⟩, hf.subtype_mk mem⟩

theorem realize_apply {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E)) (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X)
    (t : Carrier c δ) : (realize c inX R near t).val = R (barycenter c t.val) := rfl

end W863RipsRealization
