import FormalConjectures.Other.Rule30
import W21Rule30.FrontCertificateBound
import W21Rule30.SeedSupport
import W21Rule30.InverseMarker
import W21Rule30.MarkerFrontBound
import W21Rule30.LeftClockSpacing
import W21Rule30.LagTwoWesternHamming

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (t h w r q : ℤ), -(t + r) ≤ q → -w + r ≤ q + h → q + h + 2 * (t + r + (q + h)) ≤ -r → t + h + 4 * r ≤ 2 * w) := @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#check @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#print "W21_RULE30_AUDIT_894334ad83109486e6e9949d48cd42ca"
#print axioms _root_.MathFleetW21Rule30.front_certificate_age_bound_int

example : (∀ (t : ℕ) (i : ℤ), i < -(t : ℤ) → _root_.Rule30.state t i = false) := @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#check @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#print "W21_RULE30_AUDIT_27ac68bc49a34d4c2e81c2839ff4faaa"
#print axioms _root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time

example : (∀ {lag : Option ℕ} {t : ℕ} {i : ℤ}, _root_.MathFleetW21Rule30.lagProbe lag t i = true → -((t + _root_.MathFleetW21Rule30.lagRadius lag : ℕ) : ℤ) ≤ i) := @_root_.MathFleetW21Rule30.lagProbe_left_support
#check @_root_.MathFleetW21Rule30.lagProbe_left_support
#print "W21_RULE30_AUDIT_2dfe494d0ace0003c3ac62190a1ab259"
#print axioms _root_.MathFleetW21Rule30.lagProbe_left_support

example : (∀ {lag : Option ℕ} (t h w : ℕ) (q : ℤ), _root_.MathFleetW21Rule30.lagProbe lag t q = true → -(w : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) ≤ q + (h : ℤ) → q + (h : ℤ) + 2 * ((t : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) + (q + (h : ℤ))) ≤ -(_root_.MathFleetW21Rule30.lagRadius lag : ℤ) → t + h + 4 * _root_.MathFleetW21Rule30.lagRadius lag ≤ 2 * w) := @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#check @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#print "W21_RULE30_AUDIT_a840926a8bb5ff49ff666ef559a224c5"
#print axioms _root_.MathFleetW21Rule30.actual_front_certificate_age_bound

example : (∀ {x y : ℤ → Bool} {p k : ℤ}, (∀ j, p < j → j ≤ k + 1 → _root_.Rule30.step x j = _root_.Rule30.step y j) → x k = y k → x (k + 1) = y (k + 1) → ∀ q, p ≤ q → q ≤ k + 1 → x q = y q) := @_root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on
#check @_root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on
#print "W21_RULE30_AUDIT_0b1e72ca6fd1b5c225002cfa1b896080"
#print axioms _root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on

example : (∀ {x : ℤ → Bool} {q : ℤ}, _root_.Rule30.step x q = false → _root_.Rule30.step x (q + 1) = true → _root_.Rule30.step x (q + 2) = false → x (q - 1) = true) := @_root_.MathFleetW21Rule30.inverse_black_of_marker
#check @_root_.MathFleetW21Rule30.inverse_black_of_marker
#print "W21_RULE30_AUDIT_d83cb5e5984343a0809f7c9335be94d9"
#print axioms _root_.MathFleetW21Rule30.inverse_black_of_marker

example : (∀ {x y : ℤ → Bool} {p q : ℤ}, p < q → (∀ j, p < j → j ≤ q + 2 → _root_.Rule30.step x j = _root_.Rule30.step y j) → _root_.Rule30.step x q = false → _root_.Rule30.step x (q + 1) = true → _root_.Rule30.step x (q + 2) = false → x p = y p) := @_root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on_of_marker
#check @_root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on_of_marker
#print "W21_RULE30_AUDIT_78524aa9d982c8b736b426d6f00e5f2e"
#print axioms _root_.MathFleetW21Rule30.inverse_eq_of_step_eq_on_of_marker

example : (∀ (x y : ℤ → Bool) (a b S : ℤ), (∀ p : ℤ, ∃ q : ℤ, p < q ∧ q ≤ p + S ∧ _root_.Rule30.step y q = false ∧ _root_.Rule30.step y (q + 1) = true ∧ _root_.Rule30.step y (q + 2) = false) → (∀ z : ℤ, a ≤ z → z ≤ b → _root_.Rule30.step x z = _root_.Rule30.step y z) → ∀ p : ℤ, a - 1 ≤ p → p ≤ b - S - 2 → x p = y p) := @_root_.MathFleetW21Rule30.inverse_marker_interval
#check @_root_.MathFleetW21Rule30.inverse_marker_interval
#print "W21_RULE30_AUDIT_b68149723c3decddb67fae182efe19a5"
#print axioms _root_.MathFleetW21Rule30.inverse_marker_interval

example : (∀ (B : ℕ → ℤ → Bool), (∀ k, B (k + 1) = _root_.Rule30.step (B k)) → ∀ (t n : ℕ) (A E S : ℤ), (∀ k : ℕ, k < n → _root_.MathFleetW21Rule30.DenseInverseMarkers (B (t + k + 1)) S) → (∀ i : ℤ, A + (n : ℤ) ≤ i → i ≤ E + (n : ℤ) * (S + 2) → _root_.Rule30.state (t + n) i = B (t + n) i) → ∀ i : ℤ, A ≤ i → i ≤ E → _root_.Rule30.state t i = B t i) := @_root_.MathFleetW21Rule30.seed_inverse_markers_n
#check @_root_.MathFleetW21Rule30.seed_inverse_markers_n
#print "W21_RULE30_AUDIT_5448d925c68afd3e9a032285b489178d"
#print axioms _root_.MathFleetW21Rule30.seed_inverse_markers_n

example : (∀ (B : ℕ → ℤ → Bool), (∀ k, B (k + 1) = _root_.Rule30.step (B k)) → ∀ (t n : ℕ) (C L S : ℤ), (∀ k : ℕ, k < n → _root_.MathFleetW21Rule30.DenseInverseMarkers (B (t + k + 1)) S) → (∀ a : ℤ, ∃ j : ℤ, a ≤ j ∧ j < a + S ∧ B t j = true) → C + S ≤ 2 * (n : ℤ) → S + (n : ℤ) * (S + 1) ≤ L → ¬ ∀ j : ℤ, -((t + n : ℕ) : ℤ) + C ≤ j → j < -((t + n : ℕ) : ℤ) + C + L → _root_.Rule30.state (t + n) j = B (t + n) j) := @_root_.MathFleetW21Rule30.no_long_marker_background_at_seed_front
#check @_root_.MathFleetW21Rule30.no_long_marker_background_at_seed_front
#print "W21_RULE30_AUDIT_43f079fd4c714b9f71df6f579f749372"
#print axioms _root_.MathFleetW21Rule30.no_long_marker_background_at_seed_front

example : (∀ (j : ℤ) (d t : ℕ), _root_.MathFleetW21Rule30.LeftClock.band j (d + 2) (t + 1) = xor (_root_.MathFleetW21Rule30.LeftClock.band j d t) (_root_.MathFleetW21Rule30.LeftClock.band j (d + 1) t || _root_.MathFleetW21Rule30.LeftClock.band j (d + 2) t)) := @_root_.MathFleetW21Rule30.LeftClock.band_step
#check @_root_.MathFleetW21Rule30.LeftClock.band_step
#print "W21_RULE30_AUDIT_8adaaaa2f209462e9a9b3f2219d7f3b0"
#print axioms _root_.MathFleetW21Rule30.LeftClock.band_step

example : (∀ (j : ℤ) (d N : ℕ), (∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j (d + 2) t = false) → ∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j d t = _root_.MathFleetW21Rule30.LeftClock.band j (d + 1) t) := @_root_.MathFleetW21Rule30.LeftClock.white_band_forces_equal
#check @_root_.MathFleetW21Rule30.LeftClock.white_band_forces_equal
#print "W21_RULE30_AUDIT_3d9a1c761e9111e70000a1899a58a5c9"
#print axioms _root_.MathFleetW21Rule30.LeftClock.white_band_forces_equal

example : (∀ (j : ℤ) (N : ℕ), (∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j 0 t = true) → (∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j 3 t = false) → ∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j 1 (t + 2) = _root_.MathFleetW21Rule30.LeftClock.band j 1 t) := @_root_.MathFleetW21Rule30.LeftClock.black_white_distance_three_forces_period_two
#check @_root_.MathFleetW21Rule30.LeftClock.black_white_distance_three_forces_period_two
#print "W21_RULE30_AUDIT_42371723ee424ee5be39666f9a68baf7"
#print axioms _root_.MathFleetW21Rule30.LeftClock.black_white_distance_three_forces_period_two

example : (∀ (j : ℤ) (N : ℕ), (∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j 0 t = true) → ¬ (∀ t : ℕ, N ≤ t → _root_.MathFleetW21Rule30.LeftClock.band j 4 t = false)) := @_root_.MathFleetW21Rule30.LeftClock.black_excludes_white_distance_four
#check @_root_.MathFleetW21Rule30.LeftClock.black_excludes_white_distance_four
#print "W21_RULE30_AUDIT_5fc0c0891d5e53142a13196eb1eb173b"
#print axioms _root_.MathFleetW21Rule30.LeftClock.black_excludes_white_distance_four

example : ((∀ K : ℕ, ∃ j : ℕ, K ≤ j ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.state t ((j : ℤ) - (t : ℤ)) = true) → ∀ M : ℕ, ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ∃ sites : Finset ℤ, sites.card = M ∧ ∀ p ∈ sites, p < 0 ∧ _root_.Rule30.state t p = false ∧ _root_.Rule30.state (t + 2) p = true) := @_root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals
#check @_root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals
#print "W21_RULE30_AUDIT_1a5328bb3320f3485569dc46ccaebe7f"
#print axioms _root_.MathFleetW21Rule30.lag_two_western_hamming_of_unbounded_black_diagonals

