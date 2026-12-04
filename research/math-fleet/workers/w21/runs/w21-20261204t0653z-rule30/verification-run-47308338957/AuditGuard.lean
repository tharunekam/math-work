import FormalConjectures.Other.Rule30
import W21Rule30.FrontCertificateBound
import W21Rule30.SeedSupport
import W21Rule30.LagTwoWesternHamming
import W21Rule30.DiagonalProfileObstruction
import W21Rule30.CanonicalPhaseWords
import W21Rule30.DiagonalResetClock
import W21Rule30.CanonicalBlackDiagonals

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (t h w r q : ℤ), -(t + r) ≤ q → -w + r ≤ q + h → q + h + 2 * (t + r + (q + h)) ≤ -r → t + h + 4 * r ≤ 2 * w) := @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#check @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#print "W21_RULE30_AUDIT_74b48e05a7e29bd06d1a34c499aea356"
#print axioms _root_.MathFleetW21Rule30.front_certificate_age_bound_int

example : (∀ (t : ℕ) (i : ℤ), i < -(t : ℤ) → _root_.Rule30.state t i = false) := @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#check @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#print "W21_RULE30_AUDIT_0f0c3fa6d9fa1df1fe53b7e12bb33c86"
#print axioms _root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time

example : (∀ {lag : Option ℕ} {t : ℕ} {i : ℤ}, _root_.MathFleetW21Rule30.lagProbe lag t i = true → -((t + _root_.MathFleetW21Rule30.lagRadius lag : ℕ) : ℤ) ≤ i) := @_root_.MathFleetW21Rule30.lagProbe_left_support
#check @_root_.MathFleetW21Rule30.lagProbe_left_support
#print "W21_RULE30_AUDIT_fc5d7b6bd7e4c2586099e1ffb362151f"
#print axioms _root_.MathFleetW21Rule30.lagProbe_left_support

example : (∀ {lag : Option ℕ} (t h w : ℕ) (q : ℤ), _root_.MathFleetW21Rule30.lagProbe lag t q = true → -(w : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) ≤ q + (h : ℤ) → q + (h : ℤ) + 2 * ((t : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) + (q + (h : ℤ))) ≤ -(_root_.MathFleetW21Rule30.lagRadius lag : ℤ) → t + h + 4 * _root_.MathFleetW21Rule30.lagRadius lag ≤ 2 * w) := @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#check @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#print "W21_RULE30_AUDIT_6c7ef97aade3eedf93f4447f71281ae3"
#print axioms _root_.MathFleetW21Rule30.actual_front_certificate_age_bound

example : ((∀ K : ℕ, ∃ j : ℕ, K ≤ j ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.state t ((j : ℤ) - (t : ℤ)) = true) → ∀ M : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∃ sites : Finset ℤ, sites.card = M ∧ ∀ p ∈ sites, p < 0 ∧ _root_.Rule30.state t p = false ∧ _root_.Rule30.state (t + 2) p = true) := @_root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals
#check @_root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals
#print "W21_RULE30_AUDIT_c411cd036a4e80704cf10b9a1bf502d0"
#print axioms _root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals

example : (∀ {α : Type*} [Finite α] (z : α) (w : ℤ → α) (G : α → α → α), (∀ j : ℤ, j < 0 → w j = z) → w 0 ≠ z → (∀ j : ℤ, w (j - 2) = G (w (j - 1)) (w j)) → False) := @_root_.MathFleetW21Rule30.no_finite_left_edge_profile
#check @_root_.MathFleetW21Rule30.no_finite_left_edge_profile
#print "W21_RULE30_AUDIT_355f65827cbe1fbf50c369b4d72d3528"
#print axioms _root_.MathFleetW21Rule30.no_finite_left_edge_profile

example : (∀ (d : ℤ → ℕ → Bool) (P : ℕ), 0 < P → (∀ j : ℤ, j < 0 → ∀ t, d j t = false) → (∀ t, d 0 t = true) → (∀ j t, d j (t + 1) = xor (d (j - 2) t) (d (j - 1) t || d j t)) → (∀ j : ℤ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → d j (t + P) = d j t) → False) := @_root_.MathFleetW21Rule30.no_common_period_for_left_edge
#check @_root_.MathFleetW21Rule30.no_common_period_for_left_edge
#print "W21_RULE30_AUDIT_b9fc5ff0d825e3a9075fdfaea0d20459"
#print axioms _root_.MathFleetW21Rule30.no_common_period_for_left_edge

example : (∀ (a b z : ℕ → Bool) (P : ℕ), (∀ t, z (t + 1) = xor (a t) (b t || z t)) → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod a P → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod b P → ¬ _root_.MathFleetW21Rule30.LeftDiagonal.HasTailValue b false → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod z P) := @_root_.MathFleetW21Rule30.LeftDiagonal.tail_period_of_black_reset
#check @_root_.MathFleetW21Rule30.LeftDiagonal.tail_period_of_black_reset
#print "W21_RULE30_AUDIT_3a320a6e202a4a0ad10520396583865e"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.tail_period_of_black_reset

example : (∀ (a b z : ℕ → Bool) (P : ℕ), (∀ t, z (t + 1) = xor (a t) (b t || z t)) → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod a P → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod b P → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod z (2 * P)) := @_root_.MathFleetW21Rule30.LeftDiagonal.tail_period_double
#check @_root_.MathFleetW21Rule30.LeftDiagonal.tail_period_double
#print "W21_RULE30_AUDIT_a208a0168eca901522a2a31ce4d4b80d"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.tail_period_double

example : (∀ (j t : ℕ), _root_.MathFleetW21Rule30.LeftDiagonal.D (j + 2) (t + 1) = xor (_root_.MathFleetW21Rule30.LeftDiagonal.D j t) (_root_.MathFleetW21Rule30.LeftDiagonal.D (j + 1) t || _root_.MathFleetW21Rule30.LeftDiagonal.D (j + 2) t)) := @_root_.MathFleetW21Rule30.LeftDiagonal.D_step
#check @_root_.MathFleetW21Rule30.LeftDiagonal.D_step
#print "W21_RULE30_AUDIT_785a69c7eb779dd5b0cec190ce6b5052"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.D_step

example : (∀ t : ℕ, _root_.MathFleetW21Rule30.LeftDiagonal.D 0 t = true) := @_root_.MathFleetW21Rule30.LeftDiagonal.D_zero_black
#check @_root_.MathFleetW21Rule30.LeftDiagonal.D_zero_black
#print "W21_RULE30_AUDIT_f1acc65160ef2445fc8f00b90d3068bb"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.D_zero_black

example : (∀ t : ℕ, _root_.MathFleetW21Rule30.LeftDiagonal.D 1 (t + 1) = true) := @_root_.MathFleetW21Rule30.LeftDiagonal.D_one_succ_black
#check @_root_.MathFleetW21Rule30.LeftDiagonal.D_one_succ_black
#print "W21_RULE30_AUDIT_b6bbff26da4f0b96a0ea2ab1726e703d"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.D_one_succ_black

example : (∀ P : ℕ, _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod (_root_.MathFleetW21Rule30.LeftDiagonal.D 0) P) := @_root_.MathFleetW21Rule30.LeftDiagonal.D_zero_period
#check @_root_.MathFleetW21Rule30.LeftDiagonal.D_zero_period
#print "W21_RULE30_AUDIT_8172365af2b053b0f12f670803bb188b"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.D_zero_period

example : (∀ P : ℕ, _root_.MathFleetW21Rule30.LeftDiagonal.HasTailPeriod (_root_.MathFleetW21Rule30.LeftDiagonal.D 1) P) := @_root_.MathFleetW21Rule30.LeftDiagonal.D_one_period
#check @_root_.MathFleetW21Rule30.LeftDiagonal.D_one_period
#print "W21_RULE30_AUDIT_474aeb33ac79ef575553942902a16ca4"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.D_one_period

example : (∀ j : ℕ, ¬ (_root_.MathFleetW21Rule30.LeftDiagonal.HasTailValue (_root_.MathFleetW21Rule30.LeftDiagonal.D j) false ∧ _root_.MathFleetW21Rule30.LeftDiagonal.HasTailValue (_root_.MathFleetW21Rule30.LeftDiagonal.D (j + 1)) false)) := @_root_.MathFleetW21Rule30.LeftDiagonal.no_two_white
#check @_root_.MathFleetW21Rule30.LeftDiagonal.no_two_white
#print "W21_RULE30_AUDIT_f96cd8baad07665d1e3c65b5874e7689"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.no_two_white

example : (∀ j : ℕ, _root_.MathFleetW21Rule30.LeftDiagonal.HasTailValue (_root_.MathFleetW21Rule30.LeftDiagonal.D j) false → _root_.MathFleetW21Rule30.LeftDiagonal.HasTailValue (_root_.MathFleetW21Rule30.LeftDiagonal.D (j + 2)) true) := @_root_.MathFleetW21Rule30.LeftDiagonal.black_two_after_white
#check @_root_.MathFleetW21Rule30.LeftDiagonal.black_two_after_white
#print "W21_RULE30_AUDIT_311928c001d5441b58de226b8b97707c"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.black_two_after_white

example : (∀ K : ℕ, ∃ j : ℕ, K ≤ j ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.state t ((j : ℤ) - (t : ℤ)) = true) := @_root_.MathFleetW21Rule30.LeftDiagonal.canonical_unbounded_black_diagonals
#check @_root_.MathFleetW21Rule30.LeftDiagonal.canonical_unbounded_black_diagonals
#print "W21_RULE30_AUDIT_8a272751f96d64ae6993beb18b1c0919"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.canonical_unbounded_black_diagonals

example : (∀ M : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∃ sites : Finset ℤ, sites.card = M ∧ ∀ p ∈ sites, p < 0 ∧ _root_.Rule30.state t p = false ∧ _root_.Rule30.state (t + 2) p = true) := @_root_.MathFleetW21Rule30.LeftDiagonal.canonical_lag_two_western_hamming
#check @_root_.MathFleetW21Rule30.LeftDiagonal.canonical_lag_two_western_hamming
#print "W21_RULE30_AUDIT_801b15cddd37be7a6a58376f4a8e6222"
#print axioms _root_.MathFleetW21Rule30.LeftDiagonal.canonical_lag_two_western_hamming

