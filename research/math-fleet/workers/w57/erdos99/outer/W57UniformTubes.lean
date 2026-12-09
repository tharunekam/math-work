import W57RobustGrains

/-! At fixed k, the diameter endpoints of a sufficiently large triangle-free
optimizer cannot all lie in a fixed positive tolerance of k arbitrary
translated, one-separated additive subgroups. The subgroups, translations,
and endpoint assignments may all vary with the optimizer. -/

open Set Metric EuclideanGeometry
open scoped Classical
open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences

namespace W57.Multigrain

/-- Uniform upper bound on the finite difference alphabet. -/
def tubeAlphabetBudget (k : ℕ) : ℝ :=
  ((k : ℝ) * (26 * ((k*k : ℕ) : ℝ) + 2)^2)^2

/-- A positive endpoint tolerance depending only on the number of patches. -/
noncomputable def endpointTolerance (k : ℕ) : ℝ := min (1/16) (1 / (96 * (tubeAlphabetBudget k + 1)))

theorem endpointTolerance_pos (k : ℕ) : 0 < endpointTolerance k := by
  have hK : 0 ≤ tubeAlphabetBudget k := sq_nonneg _
  exact lt_min (by norm_num) (div_pos one_pos (by positivity))

private theorem small_error_times_budget (k : ℕ) :
    96 * tubeAlphabetBudget k * endpointTolerance k ≤ 1 := by
  have hK : 0 ≤ tubeAlphabetBudget k := sq_nonneg _
  have hd : 0 < 96 * (tubeAlphabetBudget k + 1) := by positivity
  have hmin : endpointTolerance k ≤ 1 / (96 * (tubeAlphabetBudget k + 1)) := min_le_right _ _
  have hmult := (le_div_iff₀ hd).mp hmin
  nlinarith only [hmult,(endpointTolerance_pos k).le]

private theorem patch_budget {k : ℕ} (X : Fin k → Finset ℂ) (G : Fin k → AddSubgroup ℂ)
    (o : Fin k → ℂ) (hX : ∀ i, ∀ z ∈ X i, z-o i ∈ G i)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/16) :
    ((patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)).card : ℝ)
      ≤ tubeAlphabetBudget k := by
  classical
  let L : ℝ := 13 * ((k*k : ℕ) : ℝ)
  let F := patchIncrements X (L+2*ε)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hf := biUnion_shortDifferences_card (Finset.univ : Finset (Fin k)) X G o
    (show 0 ≤ L+2*ε by positivity) (fun i _ => hX i) (fun i _ => hG i)
  have hfc : (F.card : ℝ) ≤ (k : ℝ) * (2*(L+2*ε)+1)^2 := by
    simpa only [F,patchIncrements,Finset.card_univ,Fintype.card_fin] using hf
  have hw : 2*(L+2*ε)+1 ≤ 26*((k*k : ℕ) : ℝ)+2 := by
    dsimp only [L]
    linarith only [he]
  have hs : (2*(L+2*ε)+1)^2 ≤ (26*((k*k : ℕ) : ℝ)+2)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hw
  have hfr := hfc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k))
  have hnat : (patchAlphabet X (L+2*ε)).card ≤ (F ×ˢ F).card := Finset.card_image_le
  rw [Finset.card_product] at hnat
  have hr : ((patchAlphabet X (L+2*ε)).card : ℝ) ≤ (F.card : ℝ)*(F.card : ℝ) := by
    exact_mod_cast hnat
  have hfrsq : (F.card : ℝ)^2 ≤ ((k : ℝ)*(26*((k*k : ℕ) : ℝ)+2)^2)^2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hfr
  exact hr.trans (by simpa only [tubeAlphabetBudget,pow_two] using hfrsq)

/-- A diameter bound uniform over all subgroup choices and even all
assignments of diameter endpoints to those subgroups. -/
theorem bound_of_endpoint_tubes {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖)
    (hc : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ endpointTolerance k) :
    diam (A : Set ℝ²) ≤
      max (4*(13*((k*k : ℕ) : ℝ)+1)) (4*tubeAlphabetBudget k) := by
  classical
  by_cases hd : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²)
  · let P (p : ℝ²) (j : Fin k × ℂ) : Prop :=
      j.2-o j.1 ∈ G j.1 ∧ ‖Erdos99.toC p-j.2‖ ≤ endpointTolerance k
    let pick (p : ℝ²) : Fin k × ℂ :=
      if h : ∃ j, P p j then h.choose else (⟨0,hk⟩,0)
    let label (p : ℝ²) : Fin k := (pick p).1
    let site (p : ℝ²) : ℂ := (pick p).2
    let X (i : Fin k) : Finset ℂ := (A.image site).filter (fun z => z-o i ∈ G i)
    have hpick {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A)
        (hdiam : dist p q = diam (A : Set ℝ²)) :
        site p - o (label p) ∈ G (label p) ∧
        ‖Erdos99.toC p-site p‖ ≤ endpointTolerance k := by
      obtain ⟨i,z,hzi,hnear⟩ := hc p hp q hq hdiam
      have hex : ∃ j, P p j := ⟨(i,z),hzi,hnear⟩
      change P p (pick p)
      simpa only [pick,dif_pos hex] using hex.choose_spec
    have hcover : ∀ u ∈ oriented A,
        (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ endpointTolerance k) ∧
        (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ endpointTolerance k) := by
      intro u hu
      obtain ⟨hum,_,huD⟩ := Finset.mem_filter.mp hu
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hum
      have hs := hpick hp hq huD
      have ht := hpick hq hp ((dist_comm _ _).trans huD)
      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem site hp,hs.1⟩,hs.2⟩,
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem site hq,ht.1⟩,ht.2⟩⟩
    have hbudget := patch_budget X G o (fun _ _ hz => (Finset.mem_filter.mp hz).2) hG
      (endpointTolerance_pos k).le (min_le_left _ _)
    have hb := diameter_le_four_alphabet hA hn hk label site X (endpointTolerance_pos k).le
      (show endpointTolerance k ≤ 1/16 from min_le_left _ _) hd hcover hbudget
      (small_error_times_budget k)
    exact hb.trans (le_max_right _ _)
  · exact (lt_of_not_ge hd).le.trans (le_max_left _ _)

/-- For every fixed positive k, one strictly positive tolerance and one
cardinality threshold work for all choices of k translates of
one-separated additive subgroups. Only diameter endpoints are tested. -/
theorem eventually_triangle_of_endpoint_tubes (k : ℕ) (hk : 0 < k) :
    0 < endpointTolerance k ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², A.card = n → Erdos99.HasMinDist1 A →
        IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
          {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
        ∀ (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ),
          (∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) →
          (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
            ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ endpointTolerance k) →
          ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
  let B : ℝ := max (4*(13*((k*k : ℕ) : ℝ)+1)) (4*tubeAlphabetBudget k)
  let c := Real.pi / (2*Real.sqrt 3)
  obtain ⟨t,ht⟩ := exists_nat_gt (c*(B+2)^2)
  refine ⟨endpointTolerance_pos k,max t 3,?_⟩
  intro n hn A hcard hmin hopt G o hG hc
  by_contra hno
  have htf : E99.ContactMinimal.TriangleFreeMinimizer n A := ⟨hcard,hmin,hopt,hno⟩
  have hd : diam (A : Set ℝ²) ≤ B :=
    bound_of_endpoint_tubes htf ((le_max_right t 3).trans hn) hk G o hG hc
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have hs : (diam (A : Set ℝ²)+2)^2 ≤ (B+2)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hs (show 0 ≤ c by dsimp [c]; positivity)
  have hpack := E99.DensityBound.card_le_density_mul_sq A hmin.1
  change (A.card : ℝ) ≤ c*(diam (A : Set ℝ²)+2)^2 at hpack
  rw [hcard] at hpack
  have hnt : t ≤ n := (le_max_left t 3).trans hn
  have hnt' : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
  linarith only [ht,hbound,hpack,hnt']

#print axioms bound_of_endpoint_tubes
#print axioms eventually_triangle_of_endpoint_tubes

end W57.Multigrain

namespace W57.Multigrain

/-- Unordered original diameter chords for which both original endpoints
belong to S. Reversing the orientation leaves the element of Sym2 unchanged. -/
noncomputable def coveredDiameterPairs (A S : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  ((oriented A).filter (fun u => u.1 ∈ S ∧ u.2 ∈ S)).image (fun u => s(u.1,u.2))

private theorem covered_subset (A S : Finset ℝ²) : coveredDiameterPairs A S ⊆ Erdos99.diamPairs A := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨huA,_⟩ := Finset.mem_filter.mp hu
  obtain ⟨hpq,hne,hd⟩ := Finset.mem_filter.mp huA
  exact E99.Skeleton.mem_diamPairs_iff.mpr ⟨u,⟨Finset.mem_product.mp hpq,hne,hd⟩,rfl⟩

private theorem covered_card_le {n k : ℕ} {A S : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hk : 0 < k) (hSA : S ⊆ A)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/16) (hprod : 192*tubeAlphabetBudget k*ε ≤ 1)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hDK : 8*tubeAlphabetBudget k ≤ diam (A : Set ℝ²))
    (hc : ∀ p ∈ S, ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε) :
    ((coveredDiameterPairs A S).card : ℝ) ≤ 3*diam (A : Set ℝ²)/4 := by
  classical
  by_cases hnon : (coveredDiameterPairs A S).Nonempty
  · obtain ⟨e,helem⟩ := hnon
    obtain ⟨a,ha,_⟩ := Finset.mem_image.mp helem
    obtain ⟨haA,hap,haq⟩ := Finset.mem_filter.mp ha
    have had := (Finset.mem_filter.mp haA).2.2
    have hDS : diam (S : Set ℝ²) = diam (A : Set ℝ²) := by
      apply le_antisymm (diam_mono (Finset.coe_subset.mpr hSA) A.finite_toSet.isBounded)
      rw [← had]
      exact dist_le_diam_of_mem S.finite_toSet.isBounded hap haq
    have hsub : coveredDiameterPairs A S ⊆ Erdos99.diamPairs S := by
      intro e helem
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp helem
      obtain ⟨huA,hp,hq⟩ := Finset.mem_filter.mp hu
      obtain ⟨_,hne,hd⟩ := Finset.mem_filter.mp huA
      exact E99.Skeleton.mem_diamPairs_iff.mpr ⟨u,⟨⟨hp,hq⟩,hne,hd.trans hDS.symm⟩,rfl⟩
    let P (p : ℝ²) (j : Fin k × ℂ) : Prop :=
      j.2-o j.1 ∈ G j.1 ∧ ‖Erdos99.toC p-j.2‖ ≤ ε
    let pick (p : ℝ²) : Fin k × ℂ :=
      if h : ∃ j, P p j then h.choose else (⟨0,hk⟩,0)
    let label (p : ℝ²) : Fin k := (pick p).1
    let site (p : ℝ²) : ℂ := (pick p).2
    let X (i : Fin k) := (S.image site).filter (fun z => z-o i ∈ G i)
    have hpick (p : ℝ²) (hp : p ∈ S) :
        site p ∈ X (label p) ∧ ‖Erdos99.toC p-site p‖ ≤ ε := by
      obtain ⟨i,z,hzi,hnear⟩ := hc p hp
      have hex : ∃ j, P p j := ⟨(i,z),hzi,hnear⟩
      have hw : P p (pick p) := by simpa only [pick,dif_pos hex] using hex.choose_spec
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,hw.1⟩,hw.2⟩
    have hcover : ∀ u ∈ oriented S,
        (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
        (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε) := by
      intro u hu
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
      exact ⟨hpick _ hp,hpick _ hq⟩
    let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
    have hK : (H.card : ℝ) ≤ tubeAlphabetBudget k :=
      patch_budget X G o (fun _ _ hz => (Finset.mem_filter.mp hz).2) hG hε he
    have hVS := vectors_subset hSA hDS
    have hcount := W57.ColoredArcs.card_le_of_approx_alphabet (Nat.mul_pos hk hk)
      (vectors S) H hD (show 0 ≤ 4*ε by linarith) (show 4*ε ≤ 1/4 by linarith)
      (fun _ hz => (norm_vector hz).trans hDS)
      (fun _ hz _ hw hne => vector_separation hA.2.1 (hVS hz) (hVS hw) hne)
      (color S label) (fun _ hz _ hw hcol hd =>
        exists_near_patchAlphabet_of_color_eq hcover hz hw hcol hd.le)
    rw [card_vectors] at hcount
    push_cast at hcount
    have hd0 : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
    have hstep := mul_le_mul_of_nonneg_right hK
      (show 0 ≤ 12*diam (A : Set ℝ²)*(4*ε)+2 by positivity)
    have hp := mul_le_mul_of_nonneg_right hprod hd0
    have hs : ((coveredDiameterPairs A S).card : ℝ) ≤ ((Erdos99.diamPairs S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    nlinarith only [hcount,hstep,hp,hDK,hs]
  · have hc : (coveredDiameterPairs A S).card = 0 := by
      have hzero : ¬ 0 < (coveredDiameterPairs A S).card := fun h => hnon (Finset.card_pos.mp h)
      omega
    rw [hc,Nat.cast_zero]
    have hd0 : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
    positivity

/-- For each prescribed family of k tubes, at least D/4 unordered original
diameter chords have an endpoint outside the tubes under the displayed
large-diameter and small-error bounds. -/
theorem many_diameter_chords_outside_tubes {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (G : Fin k → AddSubgroup ℂ) (o : Fin k → ℂ)
    (hG : ∀ i z, z ∈ G i → z ≠ 0 → 1 ≤ ‖z‖) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/16) (hprod : 192*tubeAlphabetBudget k*ε ≤ 1)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hDK : 8*tubeAlphabetBudget k ≤ diam (A : Set ℝ²)) :
    let S := A.filter fun p => ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε
    diam (A : Set ℝ²)/4 ≤ ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ) := by
  classical
  let S := A.filter fun p => ∃ i : Fin k, ∃ z : ℂ, z-o i ∈ G i ∧ ‖Erdos99.toC p-z‖ ≤ ε
  have hc := covered_card_le (S := S) hA hk (Finset.filter_subset _ _) G o hG hε he
    hprod hD hDK (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hs := Finset.card_sdiff_add_card_eq_card (covered_subset A S)
  have hsc : ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ) +
      ((coveredDiameterPairs A S).card : ℝ) = ((Erdos99.diamPairs A).card : ℝ) := by exact_mod_cast hs
  have ht := original_vectors_count hA hn
  rw [card_vectors] at ht
  push_cast at ht
  change diam (A : Set ℝ²)/4 ≤ ((Erdos99.diamPairs A \ coveredDiameterPairs A S).card : ℝ)
  linarith only [hsc,ht,hc]

#print axioms many_diameter_chords_outside_tubes

end W57.Multigrain
