import ExplicitOriginalPlanarHost
import UniformOriginalPlanarSeed

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

noncomputable def originalPlanarAuxiliaryPrime (η : ℝ) (B : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (originalPlanarInnerHost η B))

theorem original_planar_auxiliary_prime (η : ℝ) (B : ℕ) :
    originalPlanarInnerHost η B≤originalPlanarAuxiliaryPrime η B ∧
      (originalPlanarAuxiliaryPrime η B).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes _)

noncomputable def originalPlanarDictionaryLimit (η r : ℝ) : ℕ := ⌈1024/(η*r^2)⌉₊

theorem original_planar_uniform_dictionary_limit (p m v : ℕ) (η r radius : ℝ)
    (pp : 0<p) (ep : 0<η) (rp : 0<r) (rmin : r≤radius) (vmin : η*(p:ℝ)≤v)
    (spectral : (m:ℝ)*v*radius^2≤1024*(p:ℝ)) :
    m≤originalPlanarDictionaryLimit η r := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have low : (m:ℝ)*(η*(p:ℝ))*r^2≤(m:ℝ)*v*radius^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left vmin (Nat.cast_nonneg _))
      (pow_le_pow_left₀ rp.le rmin 2) (sq_nonneg _) (by positivity)
  have normalized : ((m:ℝ)*(η*r^2))*(p:ℝ)≤1024*(p:ℝ) := by
    calc
      _ = (m:ℝ)*(η*(p:ℝ))*r^2 := by ring
      _ ≤ _ := low.trans spectral
  have small := (mul_le_mul_iff_left₀ pr).mp normalized
  have fraction : (m:ℝ)≤1024/(η*r^2) := (le_div_iff₀ (by positivity)).mpr small
  exact_mod_cast fraction.trans (Nat.le_ceil _)

noncomputable def entireOriginalPlanarOuterHost (η : ℝ) (r : ℝ) (B : ℕ) : ℕ :=
  ∑ m ∈ range (originalPlanarDictionaryLimit η r+1),
    originalPlanarOuterHost η m (originalPlanarAuxiliaryPrime η B)

/-- One finite parent host bound pays for every genuine dictionary
admitted by the original spectral mass, at one fixed auxiliary prime. -/
theorem uniform_original_planar_host_budget (p m v B : ℕ) (η r radius : ℝ)
    (pp : 0<p) (ep : 0<η) (rp : 0<r) (rmin : r≤radius)
    (vmin : η*(p:ℝ)≤v) (spectral : (m:ℝ)*v*radius^2≤1024*(p:ℝ))
    (room : entireOriginalPlanarOuterHost η r B≤p) :
    Nonempty (OriginalPlanarNumericBudget p (originalPlanarAuxiliaryPrime η B) B m η η) := by
  have cap := original_planar_uniform_dictionary_limit p m v η r radius pp ep rp rmin vmin spectral
  have includes : m ∈ range (originalPlanarDictionaryLimit η r+1) := mem_range.mpr (by omega)
  have one : originalPlanarOuterHost η m (originalPlanarAuxiliaryPrime η B)≤
      entireOriginalPlanarOuterHost η r B := by
    change _≤∑ i ∈ range (originalPlanarDictionaryLimit η r+1),
      originalPlanarOuterHost η i (originalPlanarAuxiliaryPrime η B)
    exact single_le_sum (fun i _ => Nat.zero_le _) includes
  exact explicit_original_planar_host_budget p (originalPlanarAuxiliaryPrime η B) B m η η ep ep
    (original_planar_auxiliary_prime η B).1 (one.trans room)

end E138Regularity.PhysicalProbeSampling
