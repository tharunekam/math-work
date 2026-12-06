import PrimeProgressionGrowth
import TriangularPrimeSample
import IntrinsicPrimeSample

namespace Erdos132.PrimeProgressionGeometry

open Finset Filter Asymptotics
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances)
open Erdos132.PrimeProgressionGrowth (primes)

private theorem specification {q a t p : ℕ} (hp : p ∈ primes q a t) :
    p ≤ t ∧ p.Prime ∧ p % q = a := by
  simpa [primes, ProgressionBudget.primes, and_assoc] using hp

private theorem small {q a n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ primes q a (Nat.sqrt (n-1))) :
    p^2 < n := by
  have bound := Nat.pow_le_pow_left (specification hp).1 2
  exact lt_of_le_of_lt (bound.trans (Nat.sqrt_le' (n-1))) (by omega)

/-- Every sufficiently large triangular-lattice set has at least order
sqrt(n)/log(H) rare lengths with normalized rare squared lengths bounded by H. -/
theorem triangular_rate : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ A : Finset Plane,
    N ≤ A.card → ∀ (site : Plane → EisensteinTernary.Site) (label : ℝ → ℤ),
    (∀ x ∈ A, ∀ y ∈ A, label (dist x y) = EisensteinTernary.normSq (site x) (site y)) →
    ∀ H : ℕ, 0 < H → (∀ d ∈ rareDistances A, 0 < label d ∧ label d ≤ (H : ℤ)) →
    Real.sqrt A.card ≤ K * ((rareDistances A).card : ℝ) * Real.log H := by
  obtain ⟨K,hK,N,hN⟩ := PrimeProgressionGrowth.square_root_rate 3 2 (by decide) (by decide) (by decide)
  refine ⟨K,hK,max 2 N,?_⟩
  intro A hn site label metric H hH height
  have two : 2 ≤ A.card := (le_max_left _ _).trans hn
  apply hN A.card H (rareDistances A).card ((le_max_right _ _).trans hn) hH
  refine TriangularPrimeSample.product A site label metric H height _ ?_ two ?_
  · intro p hp
    exact (specification hp).2
  · exact fun p hp => small two hp

private theorem primitive (c : ℕ) (hc : 0 < c) : (4*c-1).Coprime (4*c) :=
  (Nat.coprime_self_sub_left (show 1 ≤ 4*c by omega)).mpr (by simp)

/-- For rational configurations of fixed area square class, the frequency
bound is independent of every coordinate denominator. -/
theorem intrinsic_rate (c : ℕ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ,
    ∀ (A : Finset Plane) (H : ℕ), N ≤ A.card → 0 < H →
    IntrinsicPolynomialHeight.ModelAtHeight A c H →
    Real.sqrt A.card ≤ K * ((rareDistances A).card : ℝ) * Real.log (4*c*H^2 : ℕ) := by
  obtain ⟨K,hK,N,hN⟩ := PrimeProgressionGrowth.square_root_rate (4*c) (4*c-1)
    (by omega) (primitive c hc) (by omega)
  refine ⟨K,hK,max 2 N,?_⟩
  intro A H hn hH model
  have two : 2 ≤ A.card := (le_max_left _ _).trans hn
  apply hN A.card (4*c*H^2) (rareDistances A).card ((le_max_right _ _).trans hn) (by positivity)
  apply IntrinsicPrimeSample.progression_product A c H hc two model
  · exact fun p hp => (specification hp).2
  · exact fun p hp => small two hp

/-- A square-class-c rational family has increasingly many rare distances
when the actual normalized logarithmic height is little-o of sqrt(n). -/
theorem intrinsic_divergence (c : ℕ) (hc : 0 < c) (A : ℕ → Finset Plane) (H : ℕ → ℕ)
    (size : ∀ᶠ n in atTop, (A n).card = n) (pos : ∀ᶠ n in atTop, 0 < H n)
    (model : ∀ᶠ n in atTop, IntrinsicPolynomialHeight.ModelAtHeight (A n) c (H n))
    (slow : (fun n : ℕ => Real.log (4*c*(H n)^2 : ℕ)) =o[atTop] (fun n : ℕ => Real.sqrt n)) :
    Tendsto (fun n => (rareDistances (A n)).card) atTop atTop := by
  apply PrimeProgressionGrowth.divergence (4*c) (4*c-1) (by omega) (primitive c hc) (by omega)
    (fun n => 4*c*(H n)^2) _ _ _ slow
  · filter_upwards [pos] with n hp
    dsimp
    positivity
  · filter_upwards [size,model,eventually_ge_atTop 2] with n hn hm ht
    have two : 2 ≤ (A n).card := hn ▸ ht
    have physical := IntrinsicPrimeSample.progression_product (A n) c (H n) hc two hm
      (primes (4*c) (4*c-1) (Nat.sqrt ((A n).card-1)))
      (fun _ hp => (specification hp).2) (fun _ hp => small two hp)
    simpa only [hn] using physical

end Erdos132.PrimeProgressionGeometry
#print axioms Erdos132.PrimeProgressionGeometry.triangular_rate
#print axioms Erdos132.PrimeProgressionGeometry.intrinsic_rate
#print axioms Erdos132.PrimeProgressionGeometry.intrinsic_divergence
