import Mathlib
/- Diagnostic with canonical definitions and prior helper proof bodies. -/
open Set Metric EuclideanGeometry Filter
open scoped Classical Real BigOperators InnerProductSpace
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
namespace Erdos99
def HasMinDist1 (A : Finset ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
end Erdos99
namespace E99.ContactMinimal
def TriangleFreeMinimizer (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, P a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩
end E99.ContactMinimal
namespace E99.Skeleton
noncomputable def skeleton (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ∃ q ∈ A, dist p q = 1)
lemma mem_skeleton {A : Finset ℝ²} {p : ℝ²} :
    p ∈ skeleton A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = 1 :=
  Finset.mem_filter
lemma skeleton_subset (A : Finset ℝ²) : skeleton A ⊆ A :=
  Finset.filter_subset _ _
lemma mem_skeleton_of_dist_eq_one {A : Finset ℝ²} {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
    (hpq : dist p q = 1) : p ∈ skeleton A ∧ q ∈ skeleton A :=
  ⟨mem_skeleton.mpr ⟨hp, q, hq, hpq⟩, mem_skeleton.mpr ⟨hq, p, hp, (dist_comm q p).trans hpq⟩⟩
end E99.Skeleton

/-! First-contact extensions of triangle-free diameter minimizers. -/

open Set Metric EuclideanGeometry
open E99.ContactMinimal E99.Skeleton
open scoped Classical InnerProductSpace

namespace W57.ContactExtension

/-- Slide toward a nearest neighbor q until it is at distance one. Every other
old point at least as far from p as q is then strictly farther than one. -/
theorem nearest_slide {p q : ℝ²} (hm : 1 < dist p q) :
    ∃ x ∈ segment ℝ p q, dist x q = 1 ∧
      ∀ r : ℝ², q ≠ r → dist p q ≤ dist p r → 1 < dist x r := by
  let t := (dist p q)⁻¹
  have hd : 0 < dist p q := lt_trans zero_lt_one hm
  have ht : 0 < t := inv_pos.mpr hd
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ hm
  let x := q + t • (p - q)
  have hxq : x - q = t • (p - q) := by dsimp [x]; abel
  have hunit : dist x q = 1 := by
    rw [dist_eq_norm,hxq,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm p q]
    exact inv_mul_cancel₀ hd.ne'
  refine ⟨x,⟨t,1-t,ht.le,sub_nonneg.mpr ht1.le,by ring,?_⟩,hunit,?_⟩
  · dsimp [x]
    module
  · intro r hqr hpr
    have hxr : x - r = (q-r) + t • (p-q) := by dsimp [x]; abel
    have hsub : p-r = (q-r) + (p-q) := by abel
    have hid : dist x r ^ 2 - dist x q ^ 2 =
        t * (dist p r ^ 2 - dist p q ^ 2) + (1-t) * dist q r ^ 2 := by
      simp only [dist_eq_norm,hxr,hxq,hsub,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht,inner_smul_right]
      ring
    have hfirst := mul_nonneg ht.le (sub_nonneg.mpr
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hpr))
    have hsecond := mul_pos (sub_pos.mpr ht1) (sq_pos_of_ne_zero (dist_pos.mpr hqr).ne')
    rw [hunit,one_pow] at hid
    apply (sq_lt_sq₀ zero_le_one dist_nonneg).mp
    linarith

set_option maxHeartbeats 1600000 in
/-- Replace one isolated site by a point with exactly one old unit neighbor. The
old skeleton stays in place and strictly enlarges, with the same optimum diameter. -/
theorem extend_isolated_data {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊂ skeleton B ∧
      ∃ x q : ℝ², B = insert x (A.erase p) ∧ x ∉ A ∧ q ∈ A.erase p ∧ dist x q = 1 ∧
        ∀ r ∈ B, dist x r = 1 → r = q := by
  classical
  let C := A.erase p
  have hpunit (z : ℝ²) (hz : z ∈ A) : dist p z ≠ 1 :=
    fun h => hfree (mem_skeleton.mpr ⟨hp,z,hz,h⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := hA.2.1.2
  have hap : a ≠ p := by rintro rfl; exact hpunit b hb hab
  have hCne : C.Nonempty := ⟨a,Finset.mem_erase.mpr ⟨hap,ha⟩⟩
  obtain ⟨q,hq,hminq⟩ := Finset.exists_min_image C (dist p) hCne
  have hqA := (Finset.mem_erase.mp hq).2
  have hm : 1 < dist p q := lt_of_le_of_ne
    (hA.2.1.1 p hp q hqA (Finset.mem_erase.mp hq).1.symm) (hpunit q hqA).symm
  obtain ⟨x,hseg,hxq,hstrict⟩ := nearest_slide hm
  have hxsep (r : ℝ²) (hr : r ∈ C) : 1 ≤ dist x r := by
    by_cases he : q = r
    · rw [← he,hxq]
    · exact (hstrict r he (hminq r hr)).le
  have hxC : x ∉ C := by
    intro h
    have hsep := hxsep x h
    rw [dist_self] at hsep
    linarith
  let B := insert x C
  have hxB : x ∈ B := Finset.mem_insert_self _ _
  have hCB : C ⊆ B := Finset.subset_insert _ _
  have hCA : C ⊆ A := Finset.erase_subset _ _
  have hcard : B.card = n := by
    rw [show B = insert x C from rfl,Finset.card_insert_of_notMem hxC]
    exact (Finset.card_erase_add_one hp).trans hA.1
  have hsep (u : ℝ²) (hu : u ∈ B) (v : ℝ²) (hv : v ∈ B) (hne : u ≠ v) :
      1 ≤ dist u v := by
    by_cases hux : u = x
    · have hvx : v ≠ x := fun hvx => hne (hux.trans hvx.symm)
      rw [hux]
      exact hxsep v ((Finset.mem_insert.mp hv).resolve_left hvx)
    · have huC := (Finset.mem_insert.mp hu).resolve_left hux
      by_cases hvx : v = x
      · rw [hvx,dist_comm]
        exact hxsep u huC
      · exact hA.2.1.1 u (hCA huC) v (hCA ((Finset.mem_insert.mp hv).resolve_left hvx)) hne
  have hmd : Erdos99.HasMinDist1 B := ⟨hsep,x,hxB,q,hCB hq,hxq⟩
  have hxd (r : ℝ²) (hr : r ∈ C) : dist x r ≤ diam (A : Set ℝ²) :=
    (convex_closedBall r _).segment_subset
      (Metric.mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hp (hCA hr)))
      (Metric.mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hqA (hCA hr))) hseg
  have hle : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²) := by
    apply diam_le_of_forall_dist_le diam_nonneg
    intro u hu v hv
    by_cases hux : u = x
    · rw [hux]
      by_cases hvx : v = x
      · rw [hvx,dist_self]
        exact diam_nonneg
      · exact hxd v ((Finset.mem_insert.mp hv).resolve_left hvx)
    · have huC := (Finset.mem_insert.mp hu).resolve_left hux
      by_cases hvx : v = x
      · rw [hvx,dist_comm]
        exact hxd u huC
      · exact dist_le_diam_of_mem A.finite_toSet.isBounded (hCA huC)
          (hCA ((Finset.mem_insert.mp hv).resolve_left hvx))
  have heq := le_antisymm hle (hA.2.2.1 ⟨hcard,hmd⟩)
  have huniq (r : ℝ²) (hr : r ∈ B) (hrx : dist x r = 1) : r = q := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [dist_self] at hrx
      norm_num at hrx
    · by_contra h
      exact (hstrict r (Ne.symm h) (hminq r hr)).ne' hrx
  have htri : ¬ ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B,
      dist u v = 1 ∧ dist v w = 1 ∧ dist u w = 1 := by
    rintro ⟨u,hu,v,hv,w,hw,huv,hvw,huw⟩
    have hne {y z : ℝ²} (h : dist y z = 1) : y ≠ z := by rintro rfl; simpa using h
    by_cases hux : u = x
    · subst u
      exact hne hvw ((huniq v hv huv).trans (huniq w hw huw).symm)
    by_cases hvx : v = x
    · subst v
      exact hne huw ((huniq u hu ((dist_comm _ _).trans huv)).trans (huniq w hw hvw).symm)
    by_cases hwx : w = x
    · subst w
      exact hne huv ((huniq u hu ((dist_comm _ _).trans huw)).trans
        (huniq v hv ((dist_comm _ _).trans hvw)).symm)
    exact hA.2.2.2 ⟨u,hCA ((Finset.mem_insert.mp hu).resolve_left hux),
      v,hCA ((Finset.mem_insert.mp hv).resolve_left hvx),
      w,hCA ((Finset.mem_insert.mp hw).resolve_left hwx),huv,hvw,huw⟩
  have hold (r : ℝ²) (hr : r ∈ skeleton A) : r ∈ B :=
    hCB (Finset.mem_erase.mpr ⟨fun he => hfree (he ▸ hr),skeleton_subset A hr⟩)
  have hsub : skeleton A ⊆ skeleton B := by
    intro r hr
    obtain ⟨hra,z,hz,hrz⟩ := mem_skeleton.mp hr
    exact mem_skeleton.mpr ⟨hold r hr,z,hold z (mem_skeleton_of_dist_eq_one hra hz hrz).2,hrz⟩
  have hxA : x ∉ A := by
    intro h
    by_cases hxp : x = p
    · exact hpunit q hqA (hxp ▸ hxq)
    · exact hxC (Finset.mem_erase.mpr ⟨hxp,h⟩)
  refine ⟨B,⟨hcard,hmd,?_,htri⟩,heq,⟨hsub,?_⟩,x,q,rfl,hxA,hq,hxq,huniq⟩
  · intro T hT
    exact heq.le.trans (hA.2.2.1 hT)
  · intro hrev
    exact hxA (skeleton_subset A (hrev (mem_skeleton.mpr ⟨hxB,q,hCB hq,hxq⟩)))

/-- One isolated-site slide strictly grows the skeleton while retaining the optimum. -/
theorem extend_isolated {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A)
    {p : ℝ²} (hp : p ∈ A) (hfree : p ∉ skeleton A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊂ skeleton B := by
  obtain ⟨B,hB,heq,hgrow,_⟩ := extend_isolated_data hA hp hfree
  exact ⟨B,hB,heq,hgrow⟩

/-- Every triangle-free diameter minimizer extends at the same cardinality and
diameter to a triangle-free minimizer whose every site has a unit neighbor.
All sites of the initial unit-contact graph remain fixed. -/
theorem exists_full_contact {A : Finset ℝ²} {n : ℕ} (hA : TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², TriangleFreeMinimizer n B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B ∧ skeleton B = B := by
  classical
  let P (B : Finset ℝ²) := TriangleFreeMinimizer n B ∧
    diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧ skeleton A ⊆ skeleton B
  obtain ⟨B,hB,hmin⟩ := exists_min_nat P (fun B => n - (skeleton B).card)
    ⟨A,hA,rfl,Finset.Subset.rfl⟩
  obtain ⟨hb,hdiam,hsub⟩ := hB
  refine ⟨B,hb,hdiam,hsub,Finset.Subset.antisymm (skeleton_subset _) ?_⟩
  intro p hp
  by_contra hfree
  obtain ⟨C,hc,hcd,hgrow⟩ := extend_isolated hb hp hfree
  have hm := hmin C ⟨hc,hcd.trans hdiam,hsub.trans hgrow.1⟩
  have hlt := Finset.card_lt_card hgrow
  have hbound := Finset.card_le_card (skeleton_subset C)
  rw [hc.1] at hbound
  omega

#print axioms nearest_slide
#print axioms extend_isolated
#print axioms exists_full_contact

end W57.ContactExtension
#eval Lean.versionString
