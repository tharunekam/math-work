import W863HomogeneousDetectors
import W863VeroneseLoci
import W863VeroneseTransport
import W863VeroneseDiagonal

/-! Quadratic Veronese embedding preserves and reflects the registered Hodge
implication. Pulling back a small algebraic support requires converting its
quadratic detecting functions to actual linear hyperplanes in the source. -/

namespace W863VeroneseInvariance

open OMA.S_wp_hodge_conjecture W863FlagGeometry W863LinearPlanes W863SegreCalculus
open W863Veronese W863VeroneseDescent W863VeroneseTransport W863VeroneseDiagonal
open W863ChartTransport

variable {n d k : ℕ}

theorem smallSupport_preimage {Y : Set (HSpace (dim n n))} (small : SmallSupport (dim n n) k Y) :
    SmallSupport n k (preimage Y) := by
  obtain ⟨Q, hom, detects⟩ := quadratic_detectors small
  exact W863HomogeneousDetectors.smallSupport_of_homogeneous (projAlg_preimage small.1) Q
    (fun i => ⟨1,hom i⟩) detects

theorem full_of_alg {X : Set (HSpace n)} (alg : ProjAlg n X) : X ⊆ Full n := by
  obtain ⟨_,_,locus⟩ := alg
  intro x hx
  obtain ⟨z,hz,point,_⟩ := (locus x).mp hx
  exact ⟨z,by trivial,hz,point⟩

theorem smallSupport_image_iff {X : Set (HSpace n)} (full : X ⊆ Full n) :
    SmallSupport (dim n n) k (image X) ↔ SmallSupport n k X := by
  constructor
  · intro small
    have pulled := smallSupport_preimage small
    rwa [preimage_image full] at pulled
  · exact smallSupport_image

theorem degree_iff {X : Set (HSpace n)} (alg : ProjAlg n X) :
    Degree X d k ↔ Degree (image X) d k := by
  refine ⟨degree_image alg, ?_⟩
  intro big c inside smooth cycle tests
  let P : C(HSpace (dim n n), HSpace n) := ⟨leftTraceMap n, (leftTraceMap n).continuous⟩
  let Q := squareMap n
  have lifts : Set.MapsTo Q X (image X) := fun x hx => ⟨x,hx,rfl⟩
  have projects : Set.MapsTo P (image X) X := fun M hM => (trace_mem X (trace_of_projAlg alg) hM).1
  have inverse : ∀ x ∈ X, P (Q x) = x := fun x hx =>
    leftTrace_matrixTensor x x (trace_of_projAlg alg x hx)
  let c' := push (2*k) Q c
  have inside' : ChainIn (image X) c' := W863PushSupport.inside Q lifts c inside
  have smooth' : IsSmoothChain c' :=
    W863PushSupport.smooth Q (W863SmoothMapPeriods.smooth_simplex Q (smooth_squareMap n)) c smooth
  obtain ⟨Y,sub,small,a,ha,hza,b,hb,fill⟩ := big c' inside' smooth' (push_cycle Q c cycle)
    ((source_iff_image alg c inside smooth).mp tests)
  have sub' : preimage Y ⊆ X := preimage_subset_of_subset_image sub (full_of_alg alg)
  have maps : Set.MapsTo P Y (preimage Y) :=
    trace_mapsTo_preimage (sub.trans (image_mono (full_of_alg alg)))
  refine ⟨preimage Y,sub',smallSupport_preimage small,
    push (2*k) P a,W863PushSupport.inside P maps a ha,push_cycle P a hza,
    push (2*k+1) P b,W863PushSupport.inside P projects b hb,?_⟩
  rw [push_boundary, fill, map_sub]
  exact congrArg (fun z => z - push (2*k) P a) (W863PushSupport.retraction_on Q P inverse c inside)

/-- The original root is equivalent to testing only the quadratic images
of the smooth projective varieties, with every original degree preserved. -/
theorem registered_iff :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
        ∀ k : ℕ, k ≤ d → Degree (image X) d k := by
  constructor
  · intro all n d X hX k hk
    exact all (dim n n) d (image X) (smoothProj_image hX) k hk
  · intro images n d X hX k hk
    exact (degree_iff hX.1).mpr (images n d X hX k hk)

end W863VeroneseInvariance
