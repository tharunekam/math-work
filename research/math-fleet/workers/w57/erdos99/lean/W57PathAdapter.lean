import W57Recursive
import SkeletonChain.SkeletonEHyp
import OMAReductions.R_Erdos99_erdos_99_R2

/-!
# Diameter endpoints in one unit-contact component

The geometric input is Naveen Stewart's release lemma in the verified Euclidean
transfer by the E-27 workstream. The recursive assembly of cuts and the
first-order necessary condition apply to every diameter minimizer.
-/

open Set Metric EuclideanGeometry
open scoped InnerProductSpace

namespace W57.PathAdapter

/-- A diameter endpoint of the original configuration stays a hull vertex
in every subset containing that endpoint, even if its partner was deleted. -/
theorem diameter_endpoint_in_restriction {A Y : Finset ℝ²} (hYA : Y ⊆ A) {p q : ℝ²}
    (hp : p ∈ Y) (hq : q ∈ A) (hne : p ≠ q) (hd : dist p q = diam (A : Set ℝ²)) :
    p ∈ Erdos99.hullVertices Y := by
  have he := E99.Skeleton.mem_extremePoints_of_dist_eq_diam (hYA hp) hq hd hne
  have hsub : convexHull ℝ (Y : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) :=
    convexHull_mono (Finset.coe_subset.mpr hYA)
  apply E99.Skeleton.mem_hullVertices.mpr
  refine ⟨hp, subset_convexHull ℝ _ (Finset.mem_coe.mpr hp), ?_⟩
  intro x hx y hy hseg
  exact he.2 (hsub hx) (hsub hy) hseg

/-- An original diameter pair lying in different components of the original
unit-contact graph. All membership and path witnesses refer to A. -/
def CrossDiameter (A : Finset ℝ²) (p q : ℝ²) : Prop :=
  ∃ (hp : p ∈ A) (hq : q ∈ A), dist p q = diam (A : Set ℝ²) ∧
    ¬ (Erdos99.contactGraph A).Reachable ⟨p,hp⟩ ⟨q,hq⟩

theorem cross_symmetric (A : Finset ℝ²) (p q : ℝ²) (h : CrossDiameter A p q) :
    CrossDiameter A q p := by
  obtain ⟨hp, hq, hd, hnr⟩ := h
  exact ⟨hq, hp, (dist_comm q p).trans hd, fun h => hnr h.symm⟩

/-- Stewart's cut applies on each restricted configuration carrying a crossed
original diameter. The subset need not contain entire original components. -/
theorem cut_on_restriction {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (Y : Finset ℝ²) (hYA : Y ⊆ A) (hbad : ∃ p ∈ Y, ∃ q ∈ Y, CrossDiameter A p q) :
    ∃ T : Finset ℝ², T ⊆ Y ∧ (∀ p ∈ T, ∀ q ∈ Y, dist p q = 1 → q ∈ T) ∧
      T.Nonempty ∧ (∃ q ∈ Y, q ∉ T) ∧ ∃ c : ℝ², ∀ p ∈ T, ∀ q ∈ Y, q ∉ T →
        CrossDiameter A p q → ⟪p - q,c⟫_ℝ < 0 := by
  obtain ⟨p, hp, q, hq, hpA, hqA, _, hnr⟩ := hbad
  let incl : Erdos99.contactGraph Y →g Erdos99.contactGraph A :=
    ⟨fun x => ⟨x.val, hYA x.property⟩, fun h => h⟩
  have hdisc : ¬ (Erdos99.contactGraph Y).Connected := by
    intro hc
    apply hnr
    exact (hc.preconnected (⟨p,hp⟩ : ↥Y) ⟨q,hq⟩).map incl
  obtain ⟨T, hTY, hclosed, hne, hout, c, _, hcut⟩ :=
    E99.Skeleton.exists_release
      (fun x hx y hy hxy => hA.1 x (hYA hx) y (hYA hy) hxy) ⟨p,hp⟩ hdisc
  refine ⟨T, hTY, hclosed, hne, hout, c, ?_⟩
  rintro x hx y hy hyout ⟨hxA, hyA, hd, hn⟩
  have hxy : x ≠ y := by
    rintro rfl
    exact hn SimpleGraph.Reachable.rfl
  exact hcut x hx y hy hyout
    (diameter_endpoint_in_restriction hYA (hTY hx) hyA hxy hd)
    (diameter_endpoint_in_restriction hYA hy hxA hxy.symm ((dist_comm y x).trans hd))

/-- All cross-component diameter chords can be contracted simultaneously by
velocities that are constant on unit contacts. -/
theorem contracts_cross_diameters {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) :
    ∃ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) ∧
      ∀ p ∈ A, ∀ q ∈ A, CrossDiameter A p q → ⟪p - q, v p - v q⟫_ℝ < 0 :=
  W57.Recursive.component_velocities (CrossDiameter A) (cross_symmetric A) (cut_on_restriction hA)

/-- Every actual diameter minimizer has a diametral pair joined by a path of
unit contacts. This conclusion applies to the given minimizer itself. -/
theorem exists_diameter_unit_path {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = A.card ∧ Erdos99.HasMinDist1 B} A) :
    ∃ p q : ↥A, dist p.val q.val = diam (A : Set ℝ²) ∧
      (Erdos99.contactGraph A).Reachable p q := by
  obtain ⟨v, hunit, hcontract⟩ := contracts_cross_diameters hA
  obtain ⟨p,hp,q,hq,hd,hn⟩ :=
    OMA.R_Erdos99_erdos_99_R2.no_contracting_velocity hA hmin v (by
      intro x hx y hy hxy
      simp [hunit x hx y hy hxy])
  refine ⟨⟨p,hp⟩,⟨q,hq⟩,hd,?_⟩
  by_contra h
  exact (not_lt_of_ge hn) (hcontract p hp q hq ⟨hp,hq,hd,h⟩)

/-- Any two diameter pairs which are separately joined by unit-contact paths
belong to the same unit component. The configuration need not be minimizing. -/
theorem internal_diameters_share_component {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    (p q r s : ↥A) (hpq : dist p.val q.val = diam (A : Set ℝ²))
    (hrs : dist r.val s.val = diam (A : Set ℝ²))
    (hpqPath : (Erdos99.contactGraph A).Reachable p q)
    (hrsPath : (Erdos99.contactGraph A).Reachable r s) :
    (Erdos99.contactGraph A).Reachable p r := by
  classical
  by_contra hpr
  let G := Erdos99.contactGraph A
  let selected (x : ↥A) := G.Reachable p x ∨ G.Reachable r x
  let Y := A.filter (fun z => ∃ hz : z ∈ A, selected ⟨z,hz⟩)
  have hYA : Y ⊆ A := Finset.filter_subset _ _
  have memY (x : ↥A) : x.val ∈ Y ↔ selected x := by
    constructor
    · intro hx
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hx).2
      exact h
    · intro hx
      exact Finset.mem_filter.mpr ⟨x.property,x.property,hx⟩
  have hpY : p.val ∈ Y := (memY p).mpr (Or.inl SimpleGraph.Reachable.rfl)
  have hqY : q.val ∈ Y := (memY q).mpr (Or.inl hpqPath)
  have hrY : r.val ∈ Y := (memY r).mpr (Or.inr SimpleGraph.Reachable.rfl)
  have hsY : s.val ∈ Y := (memY s).mpr (Or.inr hrsPath)
  let incl : Erdos99.contactGraph Y →g Erdos99.contactGraph A :=
    ⟨fun x => ⟨x.val,hYA x.property⟩, fun h => h⟩
  have hdisc : ¬ (Erdos99.contactGraph Y).Connected := fun h =>
    hpr ((h.preconnected (⟨p.val,hpY⟩ : ↥Y) ⟨r.val,hrY⟩).map incl)
  obtain ⟨T,hTY,hclosed,⟨z,hz⟩,⟨w,hw,hwout⟩,c,_,hcut⟩ :=
    E99.Skeleton.exists_release
      (fun x hx y hy hxy => hA.1 x (hYA hx) y (hYA hy) hxy) ⟨p.val,hpY⟩ hdisc
  have step {x y : ↥A} (hadj : G.Adj x y) (hx : x.val ∈ T) : y.val ∈ T := by
    have hxY := (memY x).mp (hTY hx)
    have hyY : y.val ∈ Y := (memY y).mpr
      (hxY.imp (fun h => h.trans hadj.reachable) (fun h => h.trans hadj.reachable))
    exact hclosed _ hx _ hyY hadj
  have along {x y : ↥A} (h : G.Walk x y) : x.val ∈ T → y.val ∈ T := by
    induction h with
    | nil => exact id
    | cons hadj _ ih => exact fun hx => ih (step hadj hx)
  have same {x y : ↥A} (h : G.Reachable x y) : x.val ∈ T ↔ y.val ∈ T :=
    ⟨fun hx => h.elim (fun walk => along walk hx),
     fun hy => h.symm.elim (fun walk => along walk hy)⟩
  have hout : ¬ (p.val ∈ T ∧ r.val ∈ T) := by
    rintro ⟨hp,hr⟩
    rcases (memY (⟨w,hYA hw⟩ : ↥A)).mp hw with h | h
    · exact hwout ((same h).mp hp)
    · exact hwout ((same h).mp hr)
  have hin : p.val ∈ T ∨ r.val ∈ T := by
    rcases (memY (⟨z,hYA (hTY hz)⟩ : ↥A)).mp (hTY hz) with h | h
    · exact Or.inl ((same h).mpr hz)
    · exact Or.inr ((same h).mpr hz)
  have hbound (a b : ↥A) : dist a.val b.val ≤ diam (A : Set ℝ²) :=
    dist_le_diam_of_mem A.finite_toSet.isBounded a.property b.property
  obtain ⟨a,ha,b,hb,hab⟩ := hA.2
  have hDpos : 0 < diam (A : Set ℝ²) := by
    have hle := hbound (⟨a,ha⟩ : ↥A) ⟨b,hb⟩
    change dist a b ≤ _ at hle
    linarith
  have extreme {a b : ↥A} (ha : a.val ∈ Y) (hd : dist a.val b.val = diam (A : Set ℝ²)) :
      a.val ∈ Erdos99.hullVertices Y := by
    apply diameter_endpoint_in_restriction hYA ha b.property _ hd
    intro he
    rw [he, dist_self] at hd
    linarith
  have ep := extreme hpY hpq
  have eq' := extreme hqY ((dist_comm q.val p.val).trans hpq)
  have er := extreme hrY hrs
  have es := extreme hsY ((dist_comm s.val r.val).trans hrs)
  rcases hin with hp | hr
  · have hr' : r.val ∉ T := fun hr => hout ⟨hp,hr⟩
    have hs' : s.val ∉ T := fun hs => hr' ((same hrsPath).mpr hs)
    have hq := (same hpqPath).mp hp
    exact E99.Skeleton.no_separated_diameters hpq hrs
      (hbound p r) (hbound p s) (hbound q r) (hbound q s)
      (hcut _ hp _ hrY hr' ep er) (hcut _ hp _ hsY hs' ep es)
      (hcut _ hq _ hrY hr' eq' er) (hcut _ hq _ hsY hs' eq' es)
  · have hp' : p.val ∉ T := fun hp => hout ⟨hp,hr⟩
    have hq' : q.val ∉ T := fun hq => hp' ((same hpqPath).mpr hq)
    have hs := (same hrsPath).mp hr
    exact E99.Skeleton.no_separated_diameters hrs hpq
      (hbound r p) (hbound r q) (hbound s p) (hbound s q)
      (hcut _ hr _ hpY hp' er ep) (hcut _ hr _ hqY hq' er eq')
      (hcut _ hs _ hpY hp' es ep) (hcut _ hs _ hqY hq' es eq')

#print axioms internal_diameters_share_component

#print axioms diameter_endpoint_in_restriction
#print axioms cut_on_restriction
#print axioms contracts_cross_diameters
#print axioms exists_diameter_unit_path

end W57.PathAdapter
