import W57EndpointColors

/-! Replace each original diameter endpoint by a site in its assigned
finite patch. Error in each endpoint increment is at most twice the
endpoint error, and error in the difference of the two increments is at
most four times the endpoint error. -/

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.EndpointColors

open W57.DisplacementCluster

/-- Subtraction is Lipschitz in each of its two entries. -/
private theorem sub_error {a b u v : ℂ} {δ : ℝ}
    (ha : ‖a-u‖ ≤ δ) (hb : ‖b-v‖ ≤ δ) :
    ‖(a-b)-(u-v)‖ ≤ 2*δ := by
  rw [show (a-b)-(u-v) = (a-u)-(b-v) by abel]
  linarith only [norm_sub_le (a-u) (b-v),ha,hb]

/-- A short same-label physical increment has a nearby short increment
in the finite patch. The label's patch is independent of other patches. -/
private theorem approximate_increment {k : ℕ} {X : Fin k → Finset ℂ}
    {label : ℝ² → Fin k} {site : ℝ² → ℂ} {L ε : ℝ} {a b : ℝ²}
    (ha : site a ∈ X (label a)) (hna : ‖Erdos99.toC a-site a‖ ≤ ε)
    (hb : site b ∈ X (label b)) (hnb : ‖Erdos99.toC b-site b‖ ≤ ε)
    (hl : label a = label b) (hd : ‖a-b‖ ≤ L) :
    site a-site b ∈ patchIncrements X (L+2*ε) ∧
      ‖Erdos99.toC (a-b)-(site a-site b)‖ ≤ 2*ε := by
  have herr := sub_error hna hnb
  rw [← map_sub Erdos99.toC a b] at herr
  have hbase : ‖Erdos99.toC (a-b)‖ ≤ L := by rwa [Erdos99.toC.norm_map]
  have hbound : ‖site a-site b‖ ≤ L+2*ε := by
    calc
      _ = ‖Erdos99.toC (a-b) - (Erdos99.toC (a-b) - (site a-site b))‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hbase herr)
  refine ⟨Finset.mem_biUnion.mpr ⟨label a,Finset.mem_univ _,?_⟩,herr⟩
  apply W57.LocalDifferences.mem_shortDifferences.mpr
  refine ⟨⟨site a,ha,site b,?_,rfl⟩,hbound⟩
  rw [hl]
  exact hb

/-- Only actual diameter endpoints have to be close to their selected patch
sites. Equally colored diameter displacements at distance at most L are
within 4ε of an alphabet difference measured with cutoff L+2ε. -/
theorem exists_near_patchAlphabet_of_color_eq {k : ℕ} {C : Finset ℝ²} {label : ℝ² → Fin k}
    {site : ℝ² → ℂ} {X : Fin k → Finset ℂ} {z w : ℂ} {L ε : ℝ}
    (hcover : ∀ u ∈ oriented C,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε))
    (hz : z ∈ vectors C) (hw : w ∈ vectors C)
    (he : color C label z = color C label w) (hclose : dist z w ≤ L) :
    ∃ t ∈ patchAlphabet X (L+2*ε), ‖(w-z)-t‖ ≤ 4*ε := by
  classical
  let p := endpoints C z
  let q := endpoints C w
  obtain ⟨h₁,h₂,hs,ht,hstep⟩ := close_increment_data hz hw he hclose
  obtain ⟨hp₁,hp₂⟩ := hcover p (endpoints_spec hz).1
  obtain ⟨hq₁,hq₂⟩ := hcover q (endpoints_spec hw).1
  obtain ⟨ht₁,he₁⟩ := approximate_increment (X := X) (label := label) (site := site)
    (a := q.1) (b := p.1) hq₁.1 hq₁.2 hp₁.1 hp₁.2 h₁ hs
  obtain ⟨ht₂,he₂⟩ := approximate_increment (X := X) (label := label) (site := site)
    (a := q.2) (b := p.2) hq₂.1 hq₂.2 hp₂.1 hp₂.2 h₂ ht
  have he₄ := sub_error he₁ he₂
  rw [hstep] at he₄
  refine ⟨(site q.1-site p.1)-(site q.2-site p.2),?_,?_⟩
  · exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr ⟨ht₁,ht₂⟩,rfl⟩
  · calc
      _ ≤ 2*(2*ε) := he₄
      _ = 4*ε := by ring

#print axioms exists_near_patchAlphabet_of_color_eq

end W57.EndpointColors
