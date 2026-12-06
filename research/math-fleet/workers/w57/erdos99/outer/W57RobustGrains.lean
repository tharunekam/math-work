import W57ApproxCircle
import W57ApproxEndpointColors
import W57Multigrain

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.Multigrain

open W57.DisplacementCluster W57.EndpointColors W57.LocalDifferences

theorem vector_separation {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A)
    {z w : ℂ} (hz : z ∈ vectors A) (hw : w ∈ vectors A) (hne : z ≠ w) : 1 ≤ dist z w := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hpA,_,hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqA,_,hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpA
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hqA
  rw [Erdos99.toC.dist_map]
  exact W57.DiameterVectors.unit_separated_displacements hA ha hb hc hd hpd hqd
    (fun e => hne (congrArg Erdos99.toC e))

/-- A uniform bound on a dense circle's short-step alphabet when all
diameter endpoints have approximants from the indicated finite patches. -/
theorem approximate_endpoint_bound {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) (site : ℝ² → ℂ) (X : Fin k → Finset ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/16)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hcover : ∀ u ∈ oriented A,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε)) :
    let D := diam (A : Set ℝ²)
    let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
    D ≤ (H.card : ℝ)*(48*D*ε+2) := by
  let D := diam (A : Set ℝ²)
  let H := patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)
  have h := W57.ColoredArcs.card_le_of_approx_alphabet (Nat.mul_pos hk hk) (vectors A) H hD
    (show 0 ≤ 4*ε by linarith) (show 4*ε ≤ 1/4 by linarith)
    (fun _ hz => norm_vector hz)
    (fun _ hz _ hw hne => vector_separation hA.2.1 hz hw hne) (color A label)
    (fun _ hx _ hy he hnear => exists_near_patchAlphabet_of_color_eq hcover hx hy he hnear.le)
  have hc := original_vectors_count hA hn
  change 2*D ≤ ((vectors A).card : ℝ) at hc
  change ((vectors A).card : ℝ) ≤ D + (H.card : ℝ)*(12*D*(4*ε)+2) at h
  change D ≤ (H.card : ℝ)*(48*D*ε+2)
  nlinarith only [hc,h]

/-- Once the error and the alphabet size have product at most 1/96, the
diameter of a triangle-free optimizer cannot exceed four times that size.
Together with the uniform per-patch packing bound this tolerates a positive
perturbation independent of the cardinality of the configuration. -/
theorem diameter_le_four_alphabet {n k : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n) (hk : 0 < k)
    (label : ℝ² → Fin k) (site : ℝ² → ℂ) (X : Fin k → Finset ℂ) {ε K : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1/16)
    (hD : 4*(13*((k*k : ℕ) : ℝ)+1) ≤ diam (A : Set ℝ²))
    (hcover : ∀ u ∈ oriented A,
      (site u.1 ∈ X (label u.1) ∧ ‖Erdos99.toC u.1-site u.1‖ ≤ ε) ∧
      (site u.2 ∈ X (label u.2) ∧ ‖Erdos99.toC u.2-site u.2‖ ≤ ε))
    (hK : ((patchAlphabet X (13*((k*k : ℕ) : ℝ) + 2*ε)).card : ℝ) ≤ K)
    (hηK : 96 * K * ε ≤ 1) : diam (A : Set ℝ²) ≤ 4*K := by
  have hd := approximate_endpoint_bound hA hn hk label site X hε hsmall hD hcover
  dsimp only at hd
  have hpos : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have h₁ := mul_le_mul_of_nonneg_right hK (show 0 ≤ 48*diam (A : Set ℝ²)*ε+2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hηK hpos
  nlinarith only [hd,h₁,h₂]

end W57.Multigrain

#print axioms W57.Multigrain.approximate_endpoint_bound
#print axioms W57.Multigrain.diameter_le_four_alphabet
