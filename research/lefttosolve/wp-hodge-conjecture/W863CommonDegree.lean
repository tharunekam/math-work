import W863BernsteinChains
import W863BernsteinConvergence
import W863PrismCoordinates
import W863SmoothComparison
import Mathlib.Tactic.Abel

/-! One degree simultaneously controls every nonzero simplex of a chain and of
its filling.  This separates the analytic uniform bound, the signed prism, and
the finite linear operation that corrects an approximated boundary. -/

namespace W863CommonDegree

open OMA.S_wp_hodge_conjecture W863Bernstein W863BernsteinChains W863PrismCoordinates
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The approximant has degree N+1.  The estimate is uniform in each simplex
parameter and applies only to simplices with nonzero combined coefficient. -/
def Close {j : ℕ} (N : ℕ) (δ : ℝ) (c : Chain j E) : Prop :=
  ∀ s, c s ≠ 0 → ∀ x, dist (approxSimplex (Nat.zero_lt_succ N) s x) (s x) < δ

theorem eventually_close {j : ℕ} (c : Chain j E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, Close N δ c := by
  classical
  have uniform (s : Simplex j E) := W863BernsteinConvergence.uniform
    (fun x => s x) s.continuous hδ
  let threshold (s : Simplex j E) := Classical.choose (uniform s)
  refine ⟨c.support.sup threshold, fun N hN s hs x => ?_⟩
  have hle : threshold s ≤ c.support.sup threshold :=
    Finset.le_sup (f := threshold) (Finsupp.mem_support_iff.mpr hs)
  rw [dist_eq_norm]
  exact Classical.choose_spec (uniform s) N (hle.trans hN) x

theorem common_degree {j k : ℕ} (c : Chain j E) (b : Chain k E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ N ≥ K, Close N δ c ∧ Close N δ b := by
  obtain ⟨p, hp⟩ := eventually_close c hδ
  obtain ⟨q, hq⟩ := eventually_close b hδ
  exact ⟨max p q, fun N hN =>
    ⟨hp N ((Nat.le_max_left _ _).trans hN), hq N ((Nat.le_max_right _ _).trans hN)⟩⟩

theorem image_in_tube {j N : ℕ} {X : Set E} {δ : ℝ} (R : C(E,E))
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ →
      ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (b : Chain j E) (hb : ChainIn X b) (close : Close N δ b) :
    ChainIn X (image j (Nat.zero_lt_succ N) R b) := by
  intro t ht x
  obtain ⟨s, hs, rfl⟩ := image_preimage (Nat.zero_lt_succ N) R b t ht
  simpa only [blend_one, ContinuousMap.comp_apply] using
    tube (s x) (hb s hs x) _ (close s hs x) 1 ⟨zero_le_one, le_rfl⟩

/-- P has the sign of the Mathlib prism transported from the original endpoint
to the approximated endpoint: its boundary is c − T(c). -/
theorem corrected_filling {n j N : ℕ} {X : Set (HSpace n)} (R : C(HSpace n,HSpace n))
    (hR : ContDiff ℝ ∞ R) (b : Chain (j+1) (HSpace n)) (c : Chain j (HSpace n))
    (hb : boundary j b = c)
    (hbX : ChainIn X (image (j+1) (Nat.zero_lt_succ N) R b))
    (P : Chain (j+1) (HSpace n)) (hPX : ChainIn X P) (hPs : IsSmoothChain P)
    (hP : boundary j P = c - image j (Nat.zero_lt_succ N) R c) :
    ∃ a : Chain (j+1) (HSpace n), ChainIn X a ∧ IsSmoothChain a ∧ boundary j a = c := by
  let T := image (j+1) (Nat.zero_lt_succ N) R b
  have ht : T ∈ W863SmoothSupport.chains (j+1) X :=
    (W863SmoothSupport.mem_chains _ X _).mpr ⟨hbX, image_smooth _ R hR b⟩
  have hp : P ∈ W863SmoothSupport.chains (j+1) X :=
    (W863SmoothSupport.mem_chains _ X _).mpr ⟨hPX, hPs⟩
  obtain ⟨inX, smooth⟩ := (W863SmoothSupport.mem_chains _ X _).mp
    ((W863SmoothSupport.chains (j+1) X).add_mem ht hp)
  refine ⟨T + P, inX, smooth, ?_⟩
  dsimp only [T]
  rw [map_add, image_boundary, hb, hP]
  abel

/-- Conditional only on the smooth supported prism at a common sufficiently
large degree. A continuous filling need not itself admit any initial
smoothness or coefficientwise face matching. -/
theorem injective_of_prism {n j : ℕ} {X : Set (HSpace n)}
    (R : C(HSpace n,HSpace n)) (hR : ContDiff ℝ ∞ R) {δ : ℝ} (hδ : 0 < δ)
    (tube : ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
      ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (prism : ∀ (N : ℕ) (c : Chain j (HSpace n)), ChainIn X c → IsSmoothChain c →
      IsCycle c → Close N δ c → ∃ P : Chain (j+1) (HSpace n),
        ChainIn X P ∧ IsSmoothChain P ∧ boundary j P = c - image j (Nat.zero_lt_succ N) R c) :
    Function.Injective (W863SmoothComparison.comparison j X) := by
  apply (W863SmoothComparison.comparison_injective_iff j X).mpr
  intro c hx hs hz fill
  obtain ⟨b, hbX, hb⟩ := fill
  obtain ⟨N, hn⟩ := common_degree c b hδ
  obtain ⟨cc, cb⟩ := hn N le_rfl
  obtain ⟨P, hPX, hPs, hP⟩ := prism N c hx hs hz cc
  exact corrected_filling R hR b c hb (image_in_tube R tube b hbX cb) P hPX hPs hP

end W863CommonDegree
