import W57NearTriangleThreshold
import W57NearFaceGraph
import W57NearFacePlane
import W57DefectCoverSix
import W57NearUnitQuantization

open Finset Set Metric EuclideanGeometry
open scoped Classical
namespace W57.DefectCoverOptimizer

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


/-- In the short graph the cover condition may be given as exact distances outside B.
The original finite placement, not a modified optimum, contains an exact triangle. -/
theorem complex_exact_of_cover (X B : Finset ℂ) (hne : X.Nonempty)
    {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(X.card:ℝ))
    (hBX : B ⊆ X) (hbad : 6*B.card ≤ X.card)
    (hunit : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → a ∉ B → b ∉ B →
      dist a b ≤ 1+8/D → dist a b = 1) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, dist a b=1 ∧ dist b c=1 ∧ dist a c=1 := by
  classical
  by_contra hn
  have hr : 1+8/D ≤ 21/20 := by
    have ht : 8/D ≤ 1/20 := (div_le_iff₀ (by linarith : 0 < D)).mpr (by linarith)
    linarith
  let E := enumEdges X (· ≤ 1+8/D)
  have hc : 5*X.card < 2*E.card :=
    count_to_nat (short_count X hne hD hsep hdiam hdensity)
  have hb := W57.FacePacking.short_defect_cover_budget X E hne hr hsep
    (enum_edge_mem X _) B hBX (by
      intro a b he haB hbB
      obtain ⟨ha,hb,hnab,hd⟩ := enum_edge_mem X (· ≤ 1+8/D) a b he
      exact hunit a ha b hb hnab haB hbB hd) hn
  omega

/-- The exact conditional conclusion for the canonical plane, with six rather
than fourteen in the exceptional-site count. -/
theorem plane_exact_of_cover (A B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hne : A.Nonempty) {D : ℝ} (hD : 160 ≤ D)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ dist a b)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D)
    (hdensity : Real.pi*D^2 ≤ 2*Real.sqrt 3*(A.card:ℝ))
    (hbad : 6*B.card ≤ A.card)
    (hunit : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a ∉ B → b ∉ B →
      dist a b ≤ 1+8/D → dist a b = 1) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, dist a b=1 ∧ dist b c=1 ∧ dist a c=1 := by
  classical
  let f := Complex.orthonormalBasisOneI.repr
  let X := A.image f.symm
  let C := (A ∩ B).image f.symm
  have hcard : X.card = A.card := Finset.card_image_of_injective _ f.symm.injective
  have hCX : C ⊆ X := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨a,(mem_inter.mp ha).1,rfl⟩
  have hcardC : C.card ≤ B.card := by
    apply Finset.card_image_le.trans
    exact Finset.card_le_card (fun _ ha => (mem_inter.mp ha).2)
  have hxsep (a : ℂ) (ha : a ∈ X) (b : ℂ) (hb : b ∈ X) (hne : a ≠ b) : 1 ≤ dist a b := by
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    rw [f.symm.dist_map]
    exact hsep _ ha' _ hb' (fun he => hne (congrArg f.symm he))
  have hxdiam (a : ℂ) (ha : a ∈ X) (b : ℂ) (hb : b ∈ X) : dist a b ≤ D := by
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    rw [f.symm.dist_map]
    exact hdiam _ ha' _ hb'
  have hxunit (a : ℂ) (ha : a ∈ X) (b : ℂ) (hb : b ∈ X)
      (hne : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C) (hd : dist a b ≤ 1+8/D) :
      dist a b = 1 := by
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    rw [f.symm.dist_map] at hd ⊢
    exact hunit a' ha' b' hb' (fun he => hne (congrArg f.symm he))
      (fun haB => haC (mem_image.mpr ⟨a',mem_inter.mpr ⟨ha',haB⟩,rfl⟩))
      (fun hbB => hbC (mem_image.mpr ⟨b',mem_inter.mpr ⟨hb',hbB⟩,rfl⟩)) hd
  obtain ⟨a,ha,b,hb,c,hc,dab,dbc,dac⟩ :=
    complex_exact_of_cover X C (hne.image _) hD hxsep hxdiam
      (by simpa only [hcard] using hdensity) hCX (by omega) hxunit
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
  exact ⟨a',ha',b',hb',c',hc',
    by simpa only [f.symm.dist_map] using dab,
    by simpa only [f.symm.dist_map] using dbc,
    by simpa only [f.symm.dist_map] using dac⟩

/-- At least 23,801 sites. Outside at most floor(n/6) exceptions, each short
pair may have its own positive denominator, provided it obeys the cutoff. -/
theorem exact_optimizer_of_pairwise_quantized_squares {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    (B : Finset ℝ²) (hbad : 6*B.card ≤ n)
    (hnum : ∀ x∈A, x∉B → ∀ y∈A, y∉B → dist x y ≤ 1+8/diam (A : Set ℝ²) →
      ∃ q : ℕ, 0 < q ∧ 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²) ∧
        ∃ k : ℤ, (q:ℝ)*(dist x y)^2=(k:ℝ)) :
    ∃ p∈A, ∃ r∈A, ∃ s∈A, dist p r=1 ∧ dist r s=1 ∧ dist p s=1 := by
  obtain ⟨a,ha,_,_,_⟩ := hA.2
  have hρ := W57.NearUnitLens.optimizer_disk_density hcard hA hmin
  rw [← hcard] at hρ
  apply plane_exact_of_cover A B ⟨a,ha⟩
    (W57.NearUnitTriangles.diameter_ge_160_of_card hn hcard hA) hA.1
    (fun _ hp _ hq => dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hρ
    (by simpa only [hcard] using hbad)
  intro x hx y hy hne hxB hyB hshort
  obtain ⟨q,hq,hD,hk⟩ := hnum x hx hxB y hy hyB hshort
  exact W57.NearUnitQuantization.short_side_eq_one hq hD (hA.1 x hx y hy hne) hshort hk

#print axioms complex_exact_of_cover
#print axioms plane_exact_of_cover
#print axioms exact_optimizer_of_pairwise_quantized_squares

end W57.DefectCoverOptimizer
