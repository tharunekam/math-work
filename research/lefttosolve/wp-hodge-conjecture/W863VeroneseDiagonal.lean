import W863SmoothMapPeriods
import W863VeronesePullback
import W863VeroneseTests
import W863PushSupport

/-! The period-vanishing test agrees for a smooth chain in a projective
algebraic set and its quadratic Veronese image. Both statements concern the
actual registered chains. The two ambient maps are inverse only on support,
which suffices even if mapped simplices coincide and their coefficients cancel. -/
namespace W863VeroneseDiagonal

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863ChartTransport
open W863Veronese W863VeroneseDescent

variable {n d k j : ℕ}

noncomputable def squareMap (n : ℕ) : C(HSpace n,HSpace (dim n n)) :=
  ⟨W863VeronesePullback.square n, continuous_square⟩

theorem smooth_squareMap (n : ℕ) (r : ℕ) : ContDiff ℝ r (squareMap n) :=
  W863VeronesePullback.contDiff_square n r

def Passes (X : Set (HSpace n)) (d k : ℕ) (c : Chain (2*k) (HSpace n)) : Prop :=
  ∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0

theorem source_iff_image {X : Set (HSpace n)} (hX : ProjAlg n X)
    (c : Chain (2*k) (HSpace n)) (inside : ChainIn X c) (smooth : IsSmoothChain c) :
    Passes X d k c ↔ Passes (image X) d k (push (2*k) (squareMap n) c) := by
  let Q := squareMap n
  let L := leftTraceMap n
  let P : C(HSpace (dim n n), HSpace n) := ⟨L, L.continuous⟩
  have squared : IsSmoothChain (push (2*k) Q c) :=
    W863PushSupport.smooth Q (W863SmoothMapPeriods.smooth_simplex Q (smooth_squareMap n)) c smooth
  have inverse : ∀ x ∈ X, P (Q x) = x := fun x hx =>
    leftTrace_matrixTensor x x (trace_of_projAlg hX x hx)
  constructor
  · intro source ω test
    exact (W863SmoothMapPeriods.period_push Q (smooth_squareMap n) ω c smooth).trans
      (source _ (W863VeronesePullback.test test))
  · intro target ω test
    have back : period ω (push (2*k) P (push (2*k) Q c)) =
        period (W863LinearPeriods.pull L ω) (push (2*k) Q c) :=
      W863LinearPeriods.period_push L ω _ squared
    rw [W863PushSupport.retraction_on Q P inverse c inside] at back
    exact back.trans (target _ (W863VeroneseTests.pull_test hX test))

/-- The equivalent test from the other side, starting with an arbitrary
smooth chain in the image rather than a specified pushforward. -/
theorem image_iff_trace {X : Set (HSpace n)} (hX : ProjAlg n X)
    (c : Chain (2*k) (HSpace (dim n n))) (inside : ChainIn (image X) c) (smooth : IsSmoothChain c) :
    Passes (image X) d k c ↔ Passes X d k (push (2*k) (⟨leftTraceMap n, (leftTraceMap n).continuous⟩ : C(HSpace (dim n n), HSpace n)) c) := by
  let L := leftTraceMap n
  let P : C(HSpace (dim n n), HSpace n) := ⟨L, L.continuous⟩
  let Q := squareMap n
  have maps : Set.MapsTo P (image X) X := fun _ hx => (trace_mem X (trace_of_projAlg hX) hx).1
  have inverse : ∀ M ∈ image X, Q (P M) = M := fun _ hx =>
    (trace_mem X (trace_of_projAlg hX) hx).2
  have inside' := W863PushSupport.inside P maps c inside
  have smooth' := W863PushSupport.smooth P (W863LinearPeriods.smooth_simplex L) c smooth
  have eqn := (source_iff_image (d := d) hX (push (2*k) P c) inside' smooth').symm
  have back : push (2*k) (squareMap n) (push (2*k) P c) = c :=
    W863PushSupport.retraction_on P Q inverse c inside
  rw [back] at eqn
  exact eqn

end W863VeroneseDiagonal
