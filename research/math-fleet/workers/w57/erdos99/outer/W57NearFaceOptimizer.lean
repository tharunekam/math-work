import W57NearTriangleThreshold
import W57NearFaceGraph
import W57NearFacePlane

open Finset Set Metric EuclideanGeometry
open scoped Classical
namespace W57.NearFaceOptimizer

open W57.NearUnitTriangles

open W57.NearUnitLens

set_option maxHeartbeats 2000000 in
private noncomputable def enumSite (X : Finset ℂ) (i : ℕ) : ℂ :=
  if h : i < X.card then (X.equivFin.symm ⟨i,h⟩).val else 0

private theorem enum_mem {X : Finset ℂ} {i : ℕ} (hi : i < X.card) : enumSite X i ∈ X := by
  simp only [enumSite,dif_pos hi]
  exact Subtype.property _

private theorem enum_inj {X : Finset ℂ} {i j : ℕ} (hi : i < X.card) (hj : j < X.card)
    (he : enumSite X i = enumSite X j) : i = j := by
  have hu : X.equivFin.symm ⟨i,hi⟩ = X.equivFin.symm ⟨j,hj⟩ := by
    apply Subtype.ext
    simpa only [enumSite,dif_pos hi,dif_pos hj] using he
  exact congrArg Fin.val (X.equivFin.symm.injective hu)

private noncomputable def enumEdges (X : Finset ℂ) (P : ℝ → Prop) : Finset (Sym2 ℂ) :=
  symEdges (enumSite X) X.card (fun i j => P (dist (enumSite X i) (enumSite X j)))

set_option maxHeartbeats 2000000 in
private theorem enum_edge_mem (X : Finset ℂ) (P : ℝ → Prop) (a b : ℂ)
    (h : s(a,b) ∈ enumEdges X P) : a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ P (dist a b) := by
  change s(a,b) ∈ symEdges (enumSite X) X.card
    (fun i j => P (dist (enumSite X i) (enumSite X j))) at h
  obtain ⟨i,j,hj,hi,hp,he⟩ := mem_symEdges.mp h
  have hneq : enumSite X i ≠ enumSite X j := fun eq => hi.ne (enum_inj (hi.trans hj) hj eq)
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨enum_mem (hi.trans hj),enum_mem hj,hneq,hp⟩
  · exact ⟨enum_mem hj,enum_mem (hi.trans hj),hneq.symm,by
      simpa only [dist_comm (enumSite X j) (enumSite X i)] using hp⟩

private theorem enum_count (X : Finset ℂ) (P : ℝ → Prop) :
    ((enumEdges X P).card:ℝ) = pairCount X.card (fun i j => P (dist (enumSite X i) (enumSite X j))) :=
  card_symEdges (enumSite X) X.card _ (fun _ hi _ hj he => enum_inj hi hj he)

private theorem overlap_sq_lt_two {d : ℝ} (hd : 0 ≤ d) (hr : d < 2*radius) : d^2 < 2 := by
  have hn : 0 ≤ 2*radius := by unfold radius; positivity
  have hs := (sq_le_sq₀ hd hn).mpr hr.le
  unfold radius at hs
  nlinarith only [hs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

set_option maxHeartbeats 2000000 in
private theorem wide_count (X : Finset ℂ) (hne : X.Nonempty)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b) :
    pairCount X.card (fun i j => dist (enumSite X i) (enumSite X j) < 2*radius) ≤ 3*(X.card:ℝ) := by
  have hwide := W57.ShortEdges.isPlaneGraph_of_short hsep
    (E := enumEdges X (· < 2*radius)) (by
      intro a b h
      obtain ⟨ha,hb,hn,hd⟩ := enum_edge_mem X _ a b h
      exact ⟨ha,hb,hn,overlap_sq_lt_two dist_nonneg hd⟩)
  have hnat : (enumEdges X (· < 2*radius)).card ≤ 3*X.card :=
    (W57.PlaneGirth.plane_edge_bounds hwide hne).1
  rw [← enum_count X (· < 2*radius)]
  exact_mod_cast hnat

private noncomputable def enumPlane (X : Finset ℂ) (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (enumSite X i)

private theorem enum_dist (X : Finset ℂ) (i j : ℕ) :
    dist (enumPlane X i) (enumPlane X j) = dist (enumSite X i) (enumSite X j) :=
  Complex.orthonormalBasisOneI.repr.dist_map _ _

set_option maxHeartbeats 2000000 in
private theorem short_count (X : Finset ℂ) (hne : X.Nonempty) {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(X.card:ℝ)) :
    (5/2:ℝ)*X.card < ((enumEdges X (· ≤ 1+8/D)).card:ℝ) := by
  have hs (j : ℕ) (hj : j < X.card) (i : ℕ) (hi : i < j) : 1 ≤ dist (enumPlane X i) (enumPlane X j) := by
    rw [enum_dist]
    exact hsep _ (enum_mem (hi.trans hj)) _ (enum_mem hj) (fun he => hi.ne (enum_inj (hi.trans hj) hj he))
  have hb (i : ℕ) (hi : i < X.card) (j : ℕ) (hj : j < X.card) : dist (enumPlane X i) (enumPlane X j) ≤ D := by
    rw [enum_dist]
    exact hdiam _ (enum_mem hi) _ (enum_mem hj)
  have hp : pairCount X.card (fun i j => dist (enumPlane X i) (enumPlane X j) < 2*radius) ≤ 3*(X.card:ℝ) := by
    simpa only [enum_dist] using wide_count X hne hsep
  have he := plane_five_halves (enumPlane X) (card_pos.mpr hne) hD hs hb hdensity hp
  rw [enum_count X (· ≤ 1+8/D)]
  simpa only [enum_dist] using he

private theorem count_to_nat {n e : ℕ} (h : (5/2:ℝ)*n < (e:ℝ)) : 5*n < 2*e := by
  have h' : (5:ℝ)*n < 2*(e:ℝ) := by linarith only [h]
  exact_mod_cast h'

theorem complex_many (X : Finset ℂ) (hne : X.Nonempty) {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(X.card:ℝ)) :
    ∃ ts : List (Finset ℂ), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ X ∧ Triple (1+8/D) T) ∧ X.card < 14*ts.length := by
  have hr : 1+8/D ≤ 21/20 := by
    have ht : 8/D ≤ 1/20 := (div_le_iff₀ (by linarith : 0 < D)).mpr (by linarith)
    linarith
  apply graph_face_family X (enumEdges X (· ≤ 1+8/D)) hne hr hsep (enum_edge_mem X _)
  exact count_to_nat (short_count X hne hD hsep hdiam hdensity)

/-- An actual planar one-separated set at or above the triangular-lattice bulk count
has more than one disjoint almost-unit triangle per fourteen sites. -/
theorem plane_many (A : Finset (EuclideanSpace ℝ (Fin 2))) (hne : A.Nonempty)
    {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(A.card:ℝ)) :
    ∃ ts : List (Finset (EuclideanSpace ℝ (Fin 2))), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ Triple (1+8/D) T) ∧ A.card < 14*ts.length := by
  classical
  let f := Complex.orthonormalBasisOneI.repr
  let X := A.image f.symm
  have hcard : X.card = A.card := Finset.card_image_of_injective _ f.symm.injective
  have hxsep (a : ℂ) (ha : a ∈ X) (b : ℂ) (hb : b ∈ X) (hne : a ≠ b) : 1 ≤ dist a b := by
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    rw [f.symm.dist_map]
    exact hsep _ ha' _ hb' (fun e => hne (congrArg f.symm e))
  have hxdiam (a : ℂ) (ha : a ∈ X) (b : ℂ) (hb : b ∈ X) : dist a b ≤ D := by
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    rw [f.symm.dist_map]
    exact hdiam _ ha' _ hb'
  obtain ⟨ts,hpair,htris,hsize⟩ := W57.NearFaceOptimizer.complex_many X (hne.image _) hD hxsep hxdiam (by simpa only [hcard] using hdensity)
  let back (T : Finset ℂ) := T.image f
  refine ⟨ts.map back,?_,?_,by simpa [hcard] using hsize⟩
  · rw [List.pairwise_map]
    apply hpair.imp
    intro S T hdis
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,he⟩ := mem_image.mp hy
    exact (Finset.disjoint_left.mp hdis) hs (f.injective he ▸ ht)
  · intro U hU
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hU
    obtain ⟨hSX,htrip⟩ := htris S hS
    constructor
    · intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hSX hs)
      simpa using ha
    · obtain ⟨a,b,c,hab,hac,hbc,rfl,dab,dac,dbc⟩ := htrip
      refine ⟨f a,f b,f c,(fun h => hab (f.injective h)),(fun h => hac (f.injective h)),
        (fun h => hbc (f.injective h)),?_,?_,?_,?_⟩
      · ext v
        simp only [back,Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
          Finset.mem_singleton] <;> rfl
      · simpa only [f.dist_map] using dab
      · simpa only [f.dist_map] using dac
      · simpa only [f.dist_map] using dbc

/-- All three unordered distances, expressed directly as an interval for each pair. -/
theorem plane_many_sides (A : Finset (EuclideanSpace ℝ (Fin 2))) (hne : A.Nonempty)
    {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(A.card:ℝ)) :
    ∃ ts : List (Finset (EuclideanSpace ℝ (Fin 2))), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ T.card = 3 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist a b ∈ Set.Icc 1 (1+8/D)) ∧
      A.card < 14*ts.length := by
  obtain ⟨ts,hp,ht,hn⟩ := W57.NearFaceOptimizer.plane_many A hne hD hsep hdiam hdensity
  refine ⟨ts,hp,?_,hn⟩
  intro T hT
  obtain ⟨hsub,a,b,c,hab,hac,hbc,rfl,dab,dac,dbc⟩ := ht T hT
  refine ⟨hsub,by simp [hab,hac,hbc],?_⟩
  intro u hu v hv hne'
  refine ⟨hsep u (hsub hu) v (hsub hv) hne',?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | assumption | rw [dist_comm]; assumption | contradiction

#print axioms plane_many_sides
#print axioms complex_many
#print axioms plane_many

end W57.NearFaceOptimizer

open Metric Set
namespace W57.NearFaceOptimizer

/-- Every canonical optimizer of diameter at least 160 contains more than one
pairwise vertex-disjoint triangle per fourteen sites, with every side between one and
one plus eight divided by its diameter. -/
theorem optimizer_many_near_unit_triangles {n : ℕ} {A : Finset ℝ²}
    (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hD : 160 ≤ diam (A : Set ℝ²)) :
    ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ T.card = 3 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist a b ∈ Set.Icc 1 (1+8/diam (A : Set ℝ²))) ∧
      n < 14*ts.length := by
  obtain ⟨a,ha,_,_,_⟩ := hA.2
  have hρ := W57.NearUnitLens.optimizer_disk_density hcard hA hmin
  rw [← hcard] at hρ ⊢
  exact W57.NearFaceOptimizer.plane_many_sides A ⟨a,ha⟩ hD hA.1
    (fun _ hp _ hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hρ

#print axioms optimizer_many_near_unit_triangles

end W57.NearFaceOptimizer

namespace W57.NearFaceOptimizer
/-- Every canonical optimal configuration of at least 23,801 planar sites contains
more than n/14 disjoint triples whose three sides lie between one and 1+8/D. -/
theorem optimizer_many_near_unit_triangles_of_card {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A) :
    ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ T.card=3 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist a b ∈ Set.Icc 1 (1+8/diam (A : Set ℝ²))) ∧
      n < 14*ts.length :=
  optimizer_many_near_unit_triangles hcard hA hmin (W57.NearUnitTriangles.diameter_ge_160_of_card hn hcard hA)

#print axioms optimizer_many_near_unit_triangles_of_card

end W57.NearFaceOptimizer
