import FormalConjectures.Other.Rule30
import W21Rule30.FrontCertificateBound
import W21Rule30.SeedSupport
import W21Rule30.LagBandSweep
import W21Rule30.LagBandCounting
import W21Rule30.LagBandPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (t h w r q : ℤ), -(t + r) ≤ q → -w + r ≤ q + h → q + h + 2 * (t + r + (q + h)) ≤ -r → t + h + 4 * r ≤ 2 * w) := @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#check @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#print "W21_RULE30_AUDIT_cd8df9370e8abca513101c551ef54f6b"
#print axioms _root_.MathFleetW21Rule30.front_certificate_age_bound_int

example : (∀ (t : ℕ) (i : ℤ), i < -(t : ℤ) → _root_.Rule30.state t i = false) := @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#check @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#print "W21_RULE30_AUDIT_c6acf9dd0ead4a6c99fd3968703c0051"
#print axioms _root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time

example : (∀ {lag : Option ℕ} {t : ℕ} {i : ℤ}, _root_.MathFleetW21Rule30.lagProbe lag t i = true → -((t + _root_.MathFleetW21Rule30.lagRadius lag : ℕ) : ℤ) ≤ i) := @_root_.MathFleetW21Rule30.lagProbe_left_support
#check @_root_.MathFleetW21Rule30.lagProbe_left_support
#print "W21_RULE30_AUDIT_066dd709bcdcf5125e816826f89a995f"
#print axioms _root_.MathFleetW21Rule30.lagProbe_left_support

example : (∀ {lag : Option ℕ} (t h w : ℕ) (q : ℤ), _root_.MathFleetW21Rule30.lagProbe lag t q = true → -(w : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) ≤ q + (h : ℤ) → q + (h : ℤ) + 2 * ((t : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) + (q + (h : ℤ))) ≤ -(_root_.MathFleetW21Rule30.lagRadius lag : ℤ) → t + h + 4 * _root_.MathFleetW21Rule30.lagRadius lag ≤ 2 * w) := @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#check @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#print "W21_RULE30_AUDIT_3734e4a972a85b5cd8312fdd1b2057fe"
#print axioms _root_.MathFleetW21Rule30.actual_front_certificate_age_bound

example : (∀ (p : ℕ), 0 < p → ∀ (t : ℕ), _root_.MathFleetW21Rule30.lagBandDifferent p t 0) := @_root_.MathFleetW21Rule30.lag_band_edge
#check @_root_.MathFleetW21Rule30.lag_band_edge
#print "W21_RULE30_AUDIT_684932aba22cf937d9b7db465b776ee9"
#print axioms _root_.MathFleetW21Rule30.lag_band_edge

example : (∀ (p : ℕ), 0 < p → ∀ (m : ℕ), 0 < m → ∀ (s : ℕ), ∃ u : ℕ, s ≤ u ∧ u ≤ s + m ∧ (_root_.MathFleetW21Rule30.lagBandDifferent p u (2 * m - 1) ∨ _root_.MathFleetW21Rule30.lagBandDifferent p u (2 * m))) := @_root_.MathFleetW21Rule30.lag_band_pair_hit
#check @_root_.MathFleetW21Rule30.lag_band_pair_hit
#print "W21_RULE30_AUDIT_8b5eafe037b5f5ed0de3ee8e665de4f8"
#print axioms _root_.MathFleetW21Rule30.lag_band_pair_hit

example : (∀ (hit : ℕ → ℕ → Prop) [DecidableRel hit], (∀ m : ℕ, 1 ≤ m → ∀ a : ℕ, ∃ t : ℕ, a ≤ t ∧ t < a + m + 1 ∧ hit t m) → ∀ (J A : ℕ), 1 ≤ J → ∃ t : ℕ, A ≤ t ∧ t < A + 2 ^ J ∧ J ≤ 2 * ((Finset.Ico 1 (2 ^ J)).filter (hit t)).card) := @_root_.MathFleetW21Rule30.lag_band_dyadic_count
#check @_root_.MathFleetW21Rule30.lag_band_dyadic_count
#print "W21_RULE30_AUDIT_6166257c3bd7ce824ce874ebadfe0eaa"
#print axioms _root_.MathFleetW21Rule30.lag_band_dyadic_count

example : (∀ (p J A : ℕ), 0 < p → 1 ≤ J → 2 * 2 ^ J ≤ A → ∃ t : ℕ, A ≤ t ∧ t < A + 2 ^ J ∧ ∃ sites : Finset ℤ, J + 2 ≤ 2 * sites.card ∧ ∀ i ∈ sites, -((t + p : ℕ) : ℤ) ≤ i ∧ i ≤ -((t + p : ℕ) : ℤ) + ((2 * ((2 ^ J : ℕ) - 1) : ℕ) : ℤ) ∧ i < 0 ∧ _root_.Rule30.state t i ≠ _root_.Rule30.state (t + p) i) := @_root_.MathFleetW21Rule30.canonical_all_lags_western_hamming_peak
#check @_root_.MathFleetW21Rule30.canonical_all_lags_western_hamming_peak
#print "W21_RULE30_AUDIT_e38d471b2e0e2717d119748027e0f429"
#print axioms _root_.MathFleetW21Rule30.canonical_all_lags_western_hamming_peak

