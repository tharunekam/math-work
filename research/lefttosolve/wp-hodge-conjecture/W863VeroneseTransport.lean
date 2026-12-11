import W863VeroneseSmooth
import W863VeroneseTests
import W863PushSupport

/-! Transport of the actual registered Hodge implication under the quadratic
projective embedding. The input cycle on the Veronese image is pushed down
by the partial trace. Its periods are tested there, then the witness and
its filling are pushed back up by the tensor square. -/

namespace W863VeroneseTransport

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863Veronese W863VeroneseDescent
open W863LinearPeriods W863ChartTransport

variable {n d k : ℕ}

def Degree (X : Set (HSpace n)) (d k : ℕ) : Prop :=
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c-a

theorem degree_image {X : Set (HSpace n)} (hX : ProjAlg n X) (old : Degree X d k) :
    Degree (image X) d k := by
  intro c hc hs hz vanish
  let L := leftTraceMap n
  let P : C(HSpace (dim n n), HSpace n) := ⟨L, L.continuous⟩
  let Q : C(HSpace n,HSpace (dim n n)) := ⟨fun x => matrixTensor x x, continuous_square⟩
  have traces := trace_of_projAlg hX
  have maps : Set.MapsTo P (image X) X := fun _ hx => (trace_mem X traces hx).1
  have inverse : ∀ M ∈ image X, Q (P M) = M := fun _ hx => (trace_mem X traces hx).2
  let u := push (2*k) P c
  have hu : ChainIn X u := W863PushSupport.inside P maps c hc
  have hsu : IsSmoothChain u := W863PushSupport.smooth P (smooth_simplex L) c hs
  have zero : ∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω u = 0 := by
    intro ω test
    exact (period_push L ω c hs).trans (vanish _ (W863VeroneseTests.pull_test hX test))
  obtain ⟨Y, sub, small, a, ha, hza, b, hb, fill⟩ := old u hu hsu (push_cycle P c hz) zero
  have mapImage (Z : Set (HSpace n)) : Set.MapsTo Q Z (image Z) := by
    intro x hx
    change matrixTensor x x ∈ image Z
    exact ⟨x,hx,rfl⟩
  refine ⟨image Y, image_mono sub, smallSupport_image small,
    push (2*k) Q a, W863PushSupport.inside Q (mapImage Y) a ha, push_cycle Q a hza,
    push (2*k+1) Q b, W863PushSupport.inside Q (mapImage X) b hb, ?_⟩
  rw [push_boundary, fill, map_sub]
  exact congrArg (fun z => z - push (2*k) Q a) (W863PushSupport.retraction_on P Q inverse c hc)

/-- Smoothness and the original implication in each allowed degree pass
through the embedding together, with the same parameter dimension. -/
theorem image_case {X : Set (HSpace n)} (hX : SmoothProj n d X)
    (old : ∀ k : ℕ, k ≤ d → Degree X d k) :
    SmoothProj (dim n n) d (image X) ∧ ∀ k : ℕ, k ≤ d → Degree (image X) d k :=
  ⟨smoothProj_image hX, fun k hk => degree_image hX.1 (old k hk)⟩

end W863VeroneseTransport
