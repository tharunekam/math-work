import Mathlib

/-!
# The weighted-divisor pairing in the A086811 integrality argument

This file isolates a finite arithmetic lemma. It does not assert the full
cyclotomic coefficient identity or the nonnegativity conjecture. The hypotheses
below are exactly the vanishing and pairing conditions obtained for each
partition in the independently reviewed ordinary integrality proof.
-/

open scoped BigOperators

namespace A086811Review

private theorem prime_mul_dvd {M p u : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (huM : u ∣ M) (hpu : ¬ p ∣ u) : p * u ∣ M := by
  rcases huM with ⟨v, rfl⟩
  have hpv : p ∣ v := (hp.dvd_mul.mp hpM).resolve_left hpu
  rcases hpv with ⟨w, rfl⟩
  exact ⟨w, by ring⟩

/-- Pair the divisors with p-adic exponent zero and one. Terms with exponent
at least two vanish. The identity remains valid when `p ^ 2` divides `M`. -/
theorem weighted_divisor_pairing (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : p.Prime) (hpM : p ∣ M)
    (hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u) :
    (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d) =
      ((p : ℤ) + 1) *
        ∑ u ∈ M.divisors.filter (fun u => ¬ p ∣ u),
          ((M / (p * u) : ℕ) : ℤ) * A u := by
  classical
  let S := M.divisors.filter (fun u => ¬ p ∣ u)
  let T := S.image (fun u => p * u)
  let f : ℕ → ℤ := fun d => ((M / d : ℕ) : ℤ) * A d
  have hSmem {u : ℕ} (hu : u ∈ S) : u ∈ M.divisors ∧ ¬ p ∣ u :=
    Finset.mem_filter.mp hu
  have hmul {u : ℕ} (hu : u ∈ S) : p * u ∣ M :=
    prime_mul_dvd hp hpM (Nat.dvd_of_mem_divisors (hSmem hu).1) (hSmem hu).2
  have hTsub : T ⊆ M.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
    exact Nat.mem_divisors.mpr ⟨hmul hu, ne_of_gt hM⟩
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro d hdS hdT
    rcases Finset.mem_image.mp hdT with ⟨u, hu, rfl⟩
    exact (hSmem hdS).2 ⟨u, rfl⟩
  have hsub : S ∪ T ⊆ M.divisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdT
    · exact (hSmem hdS).1
    · exact hTsub hdT
  have hcover : (∑ d ∈ S ∪ T, f d) = ∑ d ∈ M.divisors, f d := by
    apply Finset.sum_subset hsub
    intro d hd hnot
    have hpd : p ∣ d := by
      by_contra hnd
      exact hnot (Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hd, hnd⟩))
    rcases hpd with ⟨u, rfl⟩
    have huM : u ∣ M :=
      dvd_trans (Nat.dvd_mul_left u p) (Nat.dvd_of_mem_divisors hd)
    have hpu : p ∣ u := by
      by_contra hnu
      have huS : u ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨huM, ne_of_gt hM⟩, hnu⟩
      exact hnot (Finset.mem_union_right S (Finset.mem_image.mpr ⟨u, huS, rfl⟩))
    have hp2 : p ^ 2 ∣ p * u := by
      rcases hpu with ⟨v, rfl⟩
      exact ⟨v, by ring⟩
    dsimp [f]
    rw [hzero (p * u) hd hp2, mul_zero]
  have hsumT : (∑ d ∈ T, f d) = ∑ u ∈ S, f (p * u) := by
    apply Finset.sum_image
    intro u hu v hv huv
    exact Nat.eq_of_mul_eq_mul_left hp.pos huv
  have hquot {u : ℕ} (hu : u ∈ S) : M / u = p * (M / (p * u)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (hSmem hu).1)
    calc
      u * (M / u) = M := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (hSmem hu).1)
      _ = (p * u) * (M / (p * u)) := (Nat.mul_div_cancel' (hmul hu)).symm
      _ = u * (p * (M / (p * u))) := by ring
  calc
    (∑ d ∈ M.divisors, f d) = ∑ d ∈ S ∪ T, f d := hcover.symm
    _ = (∑ d ∈ S, f d) + ∑ d ∈ T, f d := Finset.sum_union hdisj
    _ = ∑ u ∈ S, (f u + f (p * u)) := by
      rw [hsumT, Finset.sum_add_distrib]
    _ = ∑ u ∈ S, (((p : ℤ) + 1) * (((M / (p * u) : ℕ) : ℤ) * A u)) := by
      apply Finset.sum_congr rfl
      intro u hu
      change ((M / u : ℕ) : ℤ) * A u + ((M / (p * u) : ℕ) : ℤ) * A (p * u) =
        ((p : ℤ) + 1) * (((M / (p * u) : ℕ) : ℤ) * A u)
      rw [hpair u (hSmem hu).1 (hSmem hu).2, hquot hu]
      push_cast
      ring
    _ = ((p : ℤ) + 1) * ∑ u ∈ S, ((M / (p * u) : ℕ) : ℤ) * A u := by
      rw [Finset.mul_sum]

/-- An odd missing prime makes the complete weighted divisor sum even. -/
theorem weighted_divisor_sum_even (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : p.Prime) (hpodd : Odd p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ M.divisors, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ M.divisors, ¬ p ∣ u → A (p * u) = A u) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * A d) := by
  rw [weighted_divisor_pairing M p A hM hp hpM hzero hpair]
  exact ((hpodd.natCast : Odd (p : ℤ)).add_one).mul_right _

end A086811Review

example (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) =
      ((p : ℤ) + 1) *
        ∑ u ∈ (_root_.Nat.divisors M).filter (fun u => ¬ p ∣ u),
          ((M / (p * u) : ℕ) : ℤ) * A u :=
  _root_.A086811Review.weighted_divisor_pairing M p A hM hp hpM hzero hpair

example (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpodd : _root_.Odd p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) :=
  _root_.A086811Review.weighted_divisor_sum_even M p A hM hp hpodd hpM hzero hpair

theorem MathFleetW03Guard.weighted_divisor_pairing (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) =
      ((p : ℤ) + 1) *
        ∑ u ∈ (_root_.Nat.divisors M).filter (fun u => ¬ p ∣ u),
          ((M / (p * u) : ℕ) : ℤ) * A u :=
  _root_.A086811Review.weighted_divisor_pairing M p A hM hp hpM hzero hpair

theorem MathFleetW03Guard.weighted_divisor_sum_even (M p : ℕ) (A : ℕ → ℤ)
    (hM : 0 < M) (hp : _root_.Nat.Prime p) (hpodd : _root_.Odd p) (hpM : p ∣ M)
    (hzero : ∀ d ∈ _root_.Nat.divisors M, p ^ 2 ∣ d → A d = 0)
    (hpair : ∀ u ∈ _root_.Nat.divisors M, ¬ p ∣ u → A (p * u) = A u) :
    _root_.Even (∑ d ∈ _root_.Nat.divisors M, ((M / d : ℕ) : ℤ) * A d) :=
  _root_.A086811Review.weighted_divisor_sum_even M p A hM hp hpodd hpM hzero hpair

#print axioms A086811Review.weighted_divisor_pairing
#print axioms A086811Review.weighted_divisor_sum_even
#print axioms MathFleetW03Guard.weighted_divisor_pairing
#print axioms MathFleetW03Guard.weighted_divisor_sum_even
