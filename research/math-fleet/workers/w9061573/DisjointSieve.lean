import CanonicalDensityRecovery
import DensityRemainder
import RayNatural
import TranslationCost

open Filter Finset Topology
open scoped Classical

namespace Erdos25DisjointSystems

def lateUnion {ι : Type*} (lag period : ι → ℕ) : Set ℕ :=
  {n | ∃ i j, n = lag i + (j + 1) * period i}

/-- The same reciprocal-period series is the ordinary and logarithmic density. -/
theorem late_densities {ι : Type*} [Nonempty ι] (lag period : ι → ℕ)
    (positive : ∀ i, 0 < period i)
    (separate : ∀ i j k t, lag i + (j+1) * period i = lag k + (t+1) * period k → i = k) :
    (lateUnion lag period).HasDensity (∑' i, 1 / (period i : ℝ)) ∧
    (lateUnion lag period).HasLogDensity (∑' i, 1 / (period i : ℝ)) := by
  have h := Erdos25CountableRays.natural_density_disjoint_rays lag period positive separate
  have hPrefixEq (N : ℕ) : (Icc 1 N).filter (· ∈ lateUnion lag period) =
      Erdos25CountableRays.rayUnionPrefix lag period N := by
    ext n
    simp only [Erdos25CountableRays.rayUnionPrefix, Finset.mem_filter]
    rfl
  have hn := (Erdos25HarmonicRecovery.hasDensity_iff_prefix_counts (lateUnion lag period) _).2
    (by simpa only [hPrefixEq] using h)
  exact ⟨hn, Erdos25HarmonicRecovery.hasLogDensity_of_hasDensity hn⟩

/-- An early disjoint remainder captures exactly the question of existence of the logarithmic limit. -/
theorem early_remainder_iff {ι : Type*} [Nonempty ι] (lag period : ι → ℕ)
    (positive : ∀ i, 0 < period i)
    (separate : ∀ i j k t, lag i + (j+1) * period i = lag k + (t+1) * period k → i = k)
    {E : Set ℕ} (hE : Disjoint (lateUnion lag period) E) :
    (∃ d, (lateUnion lag period ∪ E).HasLogDensity d) ↔ ∃ e, E.HasLogDensity e :=
  Erdos25DensityRemainder.exists_hasLogDensity_union_iff hE
    (late_densities lag period positive separate).2

def deleted {ι : Type*} (q r : ι → ℕ) : Set ℕ :=
  {n | ∃ i, q i ≤ n ∧ n % q i = r i}

private theorem deleted_eq_late {ι : Type*} (q r : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hr : ∀ i, r i < q i) : deleted q r = lateUnion r q := by
  ext n
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, eqn⟩ := (Erdos25.TranslationCost.delayed_iff_ray (hq i) (hr i)).1 hi
    cases j with
    | zero => omega
    | succ k => exact ⟨i, k, by simpa only [Nat.succ_eq_add_one, Nat.add_comm] using eqn⟩
  · rintro ⟨i, k, he⟩
    refine ⟨i, (Erdos25.TranslationCost.delayed_iff_ray (hq i) (hr i)).2 ?_⟩
    exact ⟨k+1, Nat.succ_pos _, by simpa only [Nat.add_comm] using he⟩

/-- A singleton sieve with pairwise disjoint residue classes, activated at their original moduli. -/
theorem surviving_disjoint_congruences {ι : Type*} [Nonempty ι] (q r : ι → ℕ)
    (hq : ∀ i, 0 < q i) (hr : ∀ i, r i < q i)
    (disjoint_classes : ∀ i k n, n % q i = r i → n % q k = r k → i = k) :
    (deleted q r)ᶜ.HasDensity (1 - ∑' i, 1 / (q i : ℝ)) ∧
    (deleted q r)ᶜ.HasLogDensity (1 - ∑' i, 1 / (q i : ℝ)) := by
  have separated : ∀ i j k t, r i + (j+1) * q i = r k + (t+1) * q k → i = k := by
    intro i j k t he
    apply disjoint_classes i k (r i + (j+1) * q i)
    · rw [Nat.add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hr i)]
    · rw [he, Nat.add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hr k)]
  have hD : (deleted q r).HasDensity (∑' i, 1 / (q i : ℝ)) := by
    rw [deleted_eq_late q r hq hr]
    exact (late_densities r q hq separated).1
  have hu : (Set.univ : Set ℕ).HasDensity 1 := by
    apply (Erdos25HarmonicRecovery.hasDensity_iff_prefix_counts _ _).2
    apply (tendsto_const_nhds (x := (1:ℝ))).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [Nat.card_Icc, hn0]
  have hc := (Erdos25DensityRemainder.hasDensity_union_iff (δ := 1) disjoint_compl_right hD).1
    (by simpa only [Set.union_compl_self] using hu)
  exact ⟨hc, Erdos25HarmonicRecovery.hasLogDensity_of_hasDensity hc⟩

#print axioms late_densities
#print axioms early_remainder_iff
#print axioms surviving_disjoint_congruences

end Erdos25DisjointSystems
