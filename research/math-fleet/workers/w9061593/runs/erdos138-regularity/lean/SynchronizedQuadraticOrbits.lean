import CommonAffineFrequencyLines

/-! The quantitative Bohr and quadratic-correlation estimates below are
adapted from @MattGaiser's cubic inverse. Applying the Bohr argument to a
vector-valued frequency graph preserves one physical progression direction
and common length for every member of the family. -/

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical
variable {p : ℕ} [Fact p.Prime]

/-- Correlated quadratic models for a family, with one common direction and
one common length. Neither the correlation floor nor the length exponent
depends on the cardinality of the index type. -/
theorem common_direction_quadratic_orbits {I : Type*} (f : I → ZMod p → ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (ξ : I → ZMod p → ZMod p)
    (D : Finset (ZMod p)) (hD : D.Nonempty) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hden : (δ/2)^10000 ≤ density D)
    (hFreiman : ∀ i, IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ (ξ i))
    (hcoeff : ∀ i, ∀ h ∈ D, δ^8/2 ≤ Complex.normSq (fourierCoeff
      (fun x => ((f i x*f i (x+h) : ℝ):ℂ)) (AddChar.zmodAddEquiv (ξ i h))))
    (hsize : (2:ℝ)^220*Real.log (3/δ)^12 ≤ Real.log (p:ℝ)) :
    ∃ (N : ℕ) (q : ZMod p), q≠0 ∧
      Real.exp (Real.log (p:ℝ)/((2:ℝ)^220*Real.log (3/δ)^12)) ≤ (N:ℝ) ∧ N≤p ∧
      ∀ i, ∃ θ φ : ZMod p → ℝ, (p:ℝ)*(N:ℝ)*Real.exp (-((2:ℝ)^220*Real.log (3/δ)^12)) ≤
        ∑ a : ZMod p, ‖∑ j ∈ range N, (f i (a+j • q):ℂ)*quadraticPhase (θ a) (φ a) j‖ := by
  let t : ℝ := Real.log (3 / δ)
  let B : ℝ := (2 : ℝ) ^ 220 * t ^ 12
  have ht : 1 / 2 ≤ t := log_three_div_ge_half δ hδ hδ1
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hd : 0 < density D := density_pos_of_nonempty D hD
  have hd1 : density D ≤ 1 := (density_bounds D).2
  obtain ⟨r, hr, hrr, hrs, hu, hdyadic⟩ := inverse_dyadic_parameters δ (density D) hδ hδ1 hd hd1 hden
  obtain ⟨Λ,hcard,hslice⟩ := freiman_dyadic_affine_slice D hD (fun h i => ξ i h)
    (freiman_coordinate_vector ξ hFreiman) r hr hdyadic
  let R : ℝ := max 1 (Λ.card : ℝ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hu0 : 0 ≤ Real.log (1 / density D) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd1))
  have hR : R ≤ (2 : ℝ) ^ 100 * t ^ 5 :=
    dyadic_rank_from_ceiling t (Real.log (1 / density D)) r Λ.card ht hu0 hrr hrs hu hcard
  obtain ⟨hρ, hρ1, hbudget, hlengthBudget, herrorBudget⟩ :=
    inverse_bohr_budgets t (density D) R ht hd hd1 hu hR1 hR
  obtain ⟨m, L, hm, hL, hgrid, htwolen, hscale, hlength⟩ :=
    exists_quantitative_bohr_parameters (p : ℝ) R (density D / (8 * R)) Λ.card
      hp1 hR1 (le_max_right _ _) hρ hρ1 (hbudget.trans hsize)
  have hLr : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hLp : L ≤ p := by
    have h : (L : ℝ) ≤ (p : ℝ) := (by linarith only [hLr] : (L : ℝ) ≤ 2 * L).trans htwolen
    exact_mod_cast h
  have hgridN : (m + 1) ^ (2 * Λ.card) < p := by exact_mod_cast hgrid
  obtain ⟨q, a₀, slope, intercept, hq, _hcard, hcount, hfreq⟩ := hslice m L hm hLp hgridN hscale
  have hlog16 : (16 : ℝ) ≤ Real.log (p : ℝ) := by
    have h16R : (16 : ℝ) ≤ 16 * R := by linarith only [hR1]
    exact h16R.trans (hlengthBudget.trans hsize)
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hlog16
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    norm_num at hlog16
    linarith only [hlog16, hlog2]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    exact hp2 (Nat.le_antisymm hple (Fact.out : p.Prime).two_le)
  let J : Finset ℕ := (range L).filter (fun j => a₀ + j • q ∈ D)
  have hJ : J ⊆ range L := filter_subset _ _
  let : NeZero (2 * L) := ⟨by omega⟩
  have hcountR : (L : ℝ) * (D.card : ℝ) ≤ (p : ℝ) * (J.card : ℝ) := by exact_mod_cast hcount
  have hid : (p : ℝ) * density D = (D.card : ℝ) := by
    rw [density_eq_card, ZMod.card, mul_comm]
    exact div_mul_cancel₀ _ (ne_of_gt hp)
  have hmassJ : density D * (L : ℝ) ≤ (J.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = (L : ℝ) * ((p : ℝ) * density D) := by ring
      _ = (L : ℝ) * (D.card : ℝ) := by rw [hid]
      _ ≤ _ := hcountR
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 16 * R) hlengthBudget
  have harg : Real.log (p : ℝ) / B ≤ Real.log (p : ℝ) / (16 * R) := by
    apply (div_le_div_iff₀ hB (by positivity : 0 < 16 * R)).mpr
    exact mul_le_mul_of_nonneg_left hlengthBudget hlogp.le
  have hexp : Real.exp (-B) ≤ (δ ^ 8 / 2) * density D / 2 :=
    inverse_exponential_correlation_budget δ (density D) B hδ hδ1 hd.le hden herrorBudget
  refine ⟨2*L,q,hq,?_,?_,?_⟩
  · calc
      _ ≤ Real.exp (Real.log (p : ℝ) / (16 * R)) := Real.exp_le_exp.mpr harg
      _ ≤ (L : ℝ) := hlength
      _ ≤ _ := by push_cast; linarith only [hLr]
  · exact_mod_cast htwolen
  · intro i
    obtain ⟨θ,φ,hcorr⟩ := affine_frequencies_quadratic_correlation (f i) (hf i) (ξ i) a₀ q
      (slope i) (intercept i) hq h2 L hL J hJ (δ^8/2)
      (fun j hj => congrFun (hfreq j (mem_range.mp (hJ hj)) (mem_filter.mp hj).2) i)
      (fun j hj => hcoeff i _ (mem_filter.mp hj).2)
    refine ⟨θ,φ,?_⟩
    calc
        _ ≤ (p : ℝ) * ((2 * L : ℕ) : ℝ) * ((δ ^ 8 / 2) * density D / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (δ ^ 8 / 2) * (p : ℝ) * (density D * (L : ℝ)) := by push_cast; ring
        _ ≤ (δ ^ 8 / 2) * (p : ℝ) * (J.card : ℝ) :=
          mul_le_mul_of_nonneg_left hmassJ (by positivity)
        _ = (δ ^ 8 / 2) * (J.card : ℝ) * (p : ℝ) := by ring
        _ ≤ _ := hcorr

end E138Regularity.Higher
