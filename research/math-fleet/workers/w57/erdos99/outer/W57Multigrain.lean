import W57ColoredCircle
import W57EndpointColors
import W57LocalDifferences
import W57LatticeDiameter

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.Multigrain

open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences

/-- Every sufficiently populated triangle-free optimizer has at least
twice its diameter in distinct oriented diameter vectors of its original sites. -/
theorem original_vectors_count {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) :
    2 * diam (A : Set ℝ²) ≤ ((vectors A).card : ℝ) := by
  obtain ⟨C,hCA,hD,_,hcount⟩ := W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  have hcard := Finset.card_le_card (vectors_subset hCA hD)
  rw [card_vectors] at hcard
  have hreal : 2 * ((Erdos99.diamPairs C).card : ℝ) ≤ ((vectors A).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- A finite alphabet of all within-label short differences is enough to
bound the diameter, even if different labels have incommensurate lattices. -/
theorem finite_increment_bound {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) :
    let m := k * k
    let H := alphabet A label (13 * (m : ℝ))
    diam (A : Set ℝ²) ≤ max (2 * (m : ℝ)) (2 * (H.card : ℝ)) := by
  exact W57.ColoredArcs.radius_le_of_step_alphabet (Nat.mul_pos hk hk) _ _
    (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
    (fun _ hx _ hy he hd => mem_alphabet_of_short hx hy he hd)

end W57.Multigrain

#print axioms W57.Multigrain.finite_increment_bound

namespace W57.Multigrain

open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences

/-- The endpoint cover allows k unrelated translates, each of a separate
one-separated additive subgroup. No site away from the diameter is restricted. -/
theorem bound_of_covered_endpoints {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hsep : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    (hcovers : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      ∃ i, Erdos99.toC p - o i ∈ G i) :
    let m := k*k
    diam (A : Set ℝ²) ≤ max (2 * (m : ℝ)) (2 * ((k : ℝ) * (26 * (m : ℝ) + 1)^2)^2) := by
  classical
  let m := k*k
  let L : ℝ := 13 * (m : ℝ)
  let label (p : ℝ²) : Fin k :=
    if h : ∃ i, Erdos99.toC p - o i ∈ G i then h.choose else ⟨0,hk⟩
  have hlab {p : ℝ²} (hp : ∃ i, Erdos99.toC p - o i ∈ G i) :
      Erdos99.toC p - o (label p) ∈ G (label p) := by
    simpa only [label,dif_pos hp] using hp.choose_spec
  let X (i : Fin k) := (A.image Erdos99.toC).filter (fun z => z-o i ∈ G i)
  have hX : ∀ u ∈ oriented A,
      Erdos99.toC u.1 ∈ X (label u.1) ∧ Erdos99.toC u.2 ∈ X (label u.2) := by
    intro u hu
    obtain ⟨huA,_,hd⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp huA
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hlab (hcovers _ hp _ hq hd)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq,hlab (hcovers _ hq _ hp ((dist_comm _ _).trans hd))⟩⟩
  let F := patchIncrements X L
  let H := patchAlphabet X L
  have hbound : diam (A : Set ℝ²) ≤ max (2*(m : ℝ)) (2*(H.card : ℝ)) :=
    W57.ColoredArcs.radius_le_of_step_alphabet (Nat.mul_pos hk hk) (vectors A) H
      (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
      (fun _ hx _ hy he hdist => mem_patchAlphabet_of_color_eq hX hx hy he hdist.le)
  have hf := biUnion_shortDifferences_card (Finset.univ : Finset (Fin k)) X G o
    (show 0 ≤ L by dsimp [L]; positivity)
    (fun i _ z hz => (Finset.mem_filter.mp hz).2) (fun i _ => hsep i)
  have hfr : (F.card : ℝ) ≤ (k : ℝ) * (26*(m : ℝ)+1)^2 := by
    simpa only [F,patchIncrements,Finset.card_univ,Fintype.card_fin,L,
      show (2:ℝ)* (13 * (m : ℝ)) = 26 * (m : ℝ) by ring] using hf
  have hnat : H.card ≤ (F ×ˢ F).card := Finset.card_image_le
  rw [Finset.card_product] at hnat
  have hreal : (H.card : ℝ) ≤ (F.card : ℝ) * (F.card : ℝ) := by exact_mod_cast hnat
  have hs : (F.card : ℝ) * (F.card : ℝ) ≤ ((k : ℝ) * (26*(m : ℝ)+1)^2)^2 := by
    rw [pow_two ((k : ℝ) * _)]
    exact mul_le_mul hfr hfr (Nat.cast_nonneg _) (by positivity)
  exact hbound.trans (max_le_max_left _ (mul_le_mul_of_nonneg_left (hreal.trans hs) (by norm_num)))

end W57.Multigrain

#print axioms W57.Multigrain.bound_of_covered_endpoints

namespace W57.Multigrain

/-- For every fixed number of lattice patches there is one cardinality cutoff
that works for all choices of orientations, translations and separated subgroups.
Only diameter endpoints must be covered. -/
theorem eventually_triangle_of_covered_endpoints (k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
      ∀ (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ),
      (∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
        ∃ i, Erdos99.toC p - o i ∈ G i) →
      ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  let m := k*k
  let B : ℝ := max (2*(m : ℝ)) (2*((k : ℝ)*(26*(m : ℝ)+1)^2)^2)
  let c := Real.pi / (2 * Real.sqrt 3)
  obtain ⟨t, ht⟩ := exists_nat_gt (c*(B+2)^2)
  refine ⟨max t 3,?_⟩
  intro n hn A hcard hmin hopt G o hG hcover
  by_contra hno
  have htf : E99.ContactMinimal.TriangleFreeMinimizer n A := ⟨hcard,hmin,hopt,hno⟩
  have hd : diam (A : Set ℝ²) ≤ B := bound_of_covered_endpoints htf
    ((le_max_right t 3).trans hn) hk G o hG hcover
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hs : (diam (A : Set ℝ²) + 2)^2 ≤ (B+2)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hs (show 0 ≤ c by dsimp [c]; positivity)
  have hpack := E99.DensityBound.card_le_density_mul_sq A hmin.1
  change (A.card : ℝ) ≤ c*(diam (A : Set ℝ²)+2)^2 at hpack
  rw [hcard] at hpack
  have hnt : t ≤ n := (le_max_left t 3).trans hn
  have hnt' : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
  linarith only [ht,hbound,hpack,hnt']

end W57.Multigrain

#print axioms W57.Multigrain.eventually_triangle_of_covered_endpoints

namespace W57.Multigrain

open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences

/-- The actual critical sites in complex coordinates, taking both ends of all
original diameters. -/
noncomputable def diameterSites (A : Finset ℝ²) : Finset ℂ :=
  (oriented A).image (fun u => Erdos99.toC u.1) ∪
  (oriented A).image (fun u => Erdos99.toC u.2)

/-- Unrestricted local complexity of every sufficiently large triangle-free
optimizer. Even among its diameter endpoints, the distinct realized vector
differences of norm at most 13 number at least sqrt(D/2). -/
theorem many_short_endpoint_steps {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hD : 2 < diam (A : Set ℝ²)) :
    diam (A : Set ℝ²) ≤ 2 * (((shortDifferences (diameterSites A) 13).card : ℝ)^2) := by
  classical
  let X : Fin 1 → Finset ℂ := fun _ => diameterSites A
  let label : ℝ² → Fin 1 := fun _ => 0
  have hcover : ∀ u ∈ oriented A,
      Erdos99.toC u.1 ∈ X (label u.1) ∧ Erdos99.toC u.2 ∈ X (label u.2) := by
    intro u hu
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  let F := shortDifferences (diameterSites A) 13
  let H := patchAlphabet X 13
  have hfact : patchIncrements X 13 = F := by
    ext z
    simp [patchIncrements,X,F]
  have hcount : H.card ≤ (F ×ˢ F).card := by
    change ((patchIncrements X 13 ×ˢ patchIncrements X 13).image _).card ≤ _
    rw [hfact]
    exact Finset.card_image_le
  have hnat : H.card ≤ F.card * F.card := by simpa using hcount
  have hr : (H.card : ℝ) ≤ (F.card : ℝ) * (F.card : ℝ) := by exact_mod_cast hnat
  have hd : diam (A : Set ℝ²) ≤ max 2 (2*(H.card : ℝ)) := by
    have hb := W57.ColoredArcs.radius_le_of_step_alphabet (m := 1*1) (by decide) (vectors A) H
      (fun _ hz => norm_vector hz) (original_vectors_count hA hn) (color A label)
      (fun _ hx _ hy he hclose => mem_patchAlphabet_of_color_eq (L := 13) hcover hx hy he
        (by norm_num at hclose; exact hclose.le))
    simpa using hb
  rcases le_max_iff.mp hd with h | h
  · exact False.elim ((not_le_of_gt hD) h)
  · change diam (A : Set ℝ²) ≤ 2 * (F.card : ℝ)^2
    nlinarith only [hr,h]

end W57.Multigrain
#print axioms W57.Multigrain.many_short_endpoint_steps
