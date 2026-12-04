import FormalConjectures.Other.Rule30
import W21Rule30.WitnessTransport
import W21Rule30.TwoSidedWitness
import W21Rule30.FrontCertificateBound
import W21Rule30.LocalEnergyObstruction
import W21Rule30.PrefixExtensionClassification
import W21Rule30.ReturnsCertificateBound
import W21Rule30.SeedSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (n s : ℕ), _root_.MathFleetW21Rule30.evolve n (_root_.Rule30.state s) = _root_.Rule30.state (s + n)) := @_root_.MathFleetW21Rule30.evolve_state
#check @_root_.MathFleetW21Rule30.evolve_state
#print "W21_RULE30_AUDIT_d5d2765adae55224ccb93bd4c1191439"
#print axioms _root_.MathFleetW21Rule30.evolve_state

example : (∀ {a b c : Bool}, a ≠ b → xor a c ≠ xor b c) := @_root_.MathFleetW21Rule30.xor_left_ne
#check @_root_.MathFleetW21Rule30.xor_left_ne
#print "W21_RULE30_AUDIT_ef25ead65675b681dbf319012257bab6"
#print axioms _root_.MathFleetW21Rule30.xor_left_ne

example : (∀ {a b : ℤ → Bool} {lo hi : ℤ}, _root_.MathFleetW21Rule30.Agrees a b lo hi → ∀ (n : ℕ), _root_.MathFleetW21Rule30.Agrees (_root_.MathFleetW21Rule30.evolve n a) (_root_.MathFleetW21Rule30.evolve n b) (lo + (n : ℤ)) (hi - (n : ℤ))) := @_root_.MathFleetW21Rule30.evolve_agrees
#check @_root_.MathFleetW21Rule30.evolve_agrees
#print "W21_RULE30_AUDIT_f89286ecb8844d70827dfba3f424a8dc"
#print axioms _root_.MathFleetW21Rule30.evolve_agrees

example : (∀ {a b : ℤ → Bool} {lo hi : ℤ}, _root_.MathFleetW21Rule30.Agrees a b (lo + 1) hi → a lo ≠ b lo → ∀ (d : ℕ), lo + 2 * (d : ℤ) ≤ hi → _root_.MathFleetW21Rule30.evolve d a (lo + (d : ℤ)) ≠ _root_.MathFleetW21Rule30.evolve d b (lo + (d : ℤ))) := @_root_.MathFleetW21Rule30.evolve_boundary_diff
#check @_root_.MathFleetW21Rule30.evolve_boundary_diff
#print "W21_RULE30_AUDIT_a83052441915147137ef96b0c75c35e1"
#print axioms _root_.MathFleetW21Rule30.evolve_boundary_diff

example : (∀ {d s t j : ℕ}, _root_.MathFleetW21Rule30.SpatialWitness d s t → j < d → _root_.Rule30.centerColumn (s + j) = _root_.Rule30.centerColumn (t + j)) := @_root_.MathFleetW21Rule30.witness_trace_agrees
#check @_root_.MathFleetW21Rule30.witness_trace_agrees
#print "W21_RULE30_AUDIT_d27bbfde8f356781907309bcb13d62de"
#print axioms _root_.MathFleetW21Rule30.witness_trace_agrees

example : (∀ {d s t : ℕ}, _root_.MathFleetW21Rule30.SpatialWitness d s t → _root_.Rule30.centerColumn (s + d) ≠ _root_.Rule30.centerColumn (t + d)) := @_root_.MathFleetW21Rule30.witness_trace_diff
#check @_root_.MathFleetW21Rule30.witness_trace_diff
#print "W21_RULE30_AUDIT_f2bb13f3969ed7a94e961effb610f189"
#print axioms _root_.MathFleetW21Rule30.witness_trace_diff

example : ((∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∃ s t : ℕ, _root_.MathFleetW21Rule30.SpatialWitness d s t) → ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ u : ℕ, N ≤ u → _root_.Rule30.centerColumn (u + p) = _root_.Rule30.centerColumn u) := @_root_.MathFleetW21Rule30.nonperiodic_of_unbounded_spatial_witnesses
#check @_root_.MathFleetW21Rule30.nonperiodic_of_unbounded_spatial_witnesses
#print "W21_RULE30_AUDIT_04dd240ad61ed8631067c12242e99549"
#print axioms _root_.MathFleetW21Rule30.nonperiodic_of_unbounded_spatial_witnesses

example : (∀ (n : ℕ) (a : ℤ → Bool), _root_.MathFleetW21Rule30.evolve n (_root_.Rule30.step a) = _root_.MathFleetW21Rule30.evolve (n + 1) a) := @_root_.MathFleetW21Rule30.evolve_step
#check @_root_.MathFleetW21Rule30.evolve_step
#print "W21_RULE30_AUDIT_be9640df4d85d42d4d6f43594b529513"
#print axioms _root_.MathFleetW21Rule30.evolve_step

example : (∀ (a b c : Bool), xor (xor a c) (xor b c) = xor a b) := @_root_.MathFleetW21Rule30.xor_common_right
#check @_root_.MathFleetW21Rule30.xor_common_right
#print "W21_RULE30_AUDIT_6d82c2538c9be1a73111ee901f3bf05e"
#print axioms _root_.MathFleetW21Rule30.xor_common_right

example : (∀ (a b c r s : Bool), xor (xor a (c || r)) (xor b (c || s)) = xor (xor a b) ((!c) && xor r s)) := @_root_.MathFleetW21Rule30.xor_rule_center
#check @_root_.MathFleetW21Rule30.xor_rule_center
#print "W21_RULE30_AUDIT_7bd60d506880acba6458ed5a44b0b24d"
#print axioms _root_.MathFleetW21Rule30.xor_rule_center

example : (∀ (a b c : Bool), (a && (b && c)) = ((b && a) && c)) := @_root_.MathFleetW21Rule30.and_rotate
#check @_root_.MathFleetW21Rule30.and_rotate
#print "W21_RULE30_AUDIT_ec5da3086b81ef53ccebe2dd816d2ee4"
#print axioms _root_.MathFleetW21Rule30.and_rotate

example : (∀ {a b : ℤ → Bool} {i : ℤ}, a i = b i → xor (_root_.Rule30.step a i) (_root_.Rule30.step b i) = xor (xor (a (i - 1)) (b (i - 1))) ((!a i) && xor (a (i + 1)) (b (i + 1)))) := @_root_.MathFleetW21Rule30.step_diff_of_center_eq
#check @_root_.MathFleetW21Rule30.step_diff_of_center_eq
#print "W21_RULE30_AUDIT_ec807ac111517ee099650ed0f43b86e5"
#print axioms _root_.MathFleetW21Rule30.step_diff_of_center_eq

example : (∀ {a b : ℤ → Bool} (d : ℕ), 0 < d → _root_.MathFleetW21Rule30.InteriorAgrees a b d → xor (_root_.MathFleetW21Rule30.evolve d a 0) (_root_.MathFleetW21Rule30.evolve d b 0) = xor (xor (a (-(d : ℤ))) (b (-(d : ℤ)))) (_root_.MathFleetW21Rule30.rightGate d a && xor (a (d : ℤ)) (b (d : ℤ)))) := @_root_.MathFleetW21Rule30.two_boundary_identity
#check @_root_.MathFleetW21Rule30.two_boundary_identity
#print "W21_RULE30_AUDIT_2219edbc4b911d77b54495147135f710"
#print axioms _root_.MathFleetW21Rule30.two_boundary_identity

example : (∀ {d : ℕ} {a : ℤ → Bool}, a (d : ℤ) = true → _root_.MathFleetW21Rule30.rightGate (d + 1) a = false) := @_root_.MathFleetW21Rule30.rightGate_eq_false_of_first_black
#check @_root_.MathFleetW21Rule30.rightGate_eq_false_of_first_black
#print "W21_RULE30_AUDIT_d0c27baa029e19e4fdcd8816660ffc8d"
#print axioms _root_.MathFleetW21Rule30.rightGate_eq_false_of_first_black

example : (∀ (a b : Bool), xor a b = true ↔ a ≠ b) := @_root_.MathFleetW21Rule30.xor_true_iff_ne
#check @_root_.MathFleetW21Rule30.xor_true_iff_ne
#print "W21_RULE30_AUDIT_b60f41171519bc8006f73fb5876337e5"
#print axioms _root_.MathFleetW21Rule30.xor_true_iff_ne

example : (∀ {a b : ℤ → Bool} {d : ℕ}, 0 < d → _root_.MathFleetW21Rule30.InteriorAgrees a b d → _root_.MathFleetW21Rule30.rightGate d a = false → a (-(d : ℤ)) ≠ b (-(d : ℤ)) → _root_.MathFleetW21Rule30.evolve d a 0 ≠ _root_.MathFleetW21Rule30.evolve d b 0) := @_root_.MathFleetW21Rule30.two_boundary_ne_of_gate_false
#check @_root_.MathFleetW21Rule30.two_boundary_ne_of_gate_false
#print "W21_RULE30_AUDIT_56095706bf30efc5be54c3273d30d5eb"
#print axioms _root_.MathFleetW21Rule30.two_boundary_ne_of_gate_false

example : (∀ {a b : ℤ → Bool} {d j : ℕ}, _root_.MathFleetW21Rule30.InteriorAgrees a b d → j < d → _root_.MathFleetW21Rule30.evolve j a 0 = _root_.MathFleetW21Rule30.evolve j b 0) := @_root_.MathFleetW21Rule30.interior_trace_agrees
#check @_root_.MathFleetW21Rule30.interior_trace_agrees
#print "W21_RULE30_AUDIT_26b2d77176f6f94ffa106329f504e98b"
#print axioms _root_.MathFleetW21Rule30.interior_trace_agrees

example : ((∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∃ s t : ℕ, _root_.MathFleetW21Rule30.ScreenedSpatialWitness d s t) → ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ u : ℕ, N ≤ u → _root_.Rule30.centerColumn (u + p) = _root_.Rule30.centerColumn u) := @_root_.MathFleetW21Rule30.nonperiodic_of_unbounded_screened_witnesses
#check @_root_.MathFleetW21Rule30.nonperiodic_of_unbounded_screened_witnesses
#print "W21_RULE30_AUDIT_1407abb4569ff305193de75a2fcdd582"
#print axioms _root_.MathFleetW21Rule30.nonperiodic_of_unbounded_screened_witnesses

example : (∀ (t h w r q : ℤ), -(t + r) ≤ q → -w + r ≤ q + h → q + h + 2 * (t + r + (q + h)) ≤ -r → t + h + 4 * r ≤ 2 * w) := @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#check @_root_.MathFleetW21Rule30.front_certificate_age_bound_int
#print "W21_RULE30_AUDIT_777b4eade92911a7068c360d0107cf00"
#print axioms _root_.MathFleetW21Rule30.front_certificate_age_bound_int

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ∀ (a b : Bool) (xs : List Bool), _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs ≤ _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (a :: b :: xs)) := @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#check @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#print "W21_RULE30_AUDIT_c1c4d7a9ac642b7ee7e712005faa2701"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true] = [false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#print "W21_RULE30_AUDIT_70bddfa6216b692ae77109df3ee5d2c9"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_three

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [false, true, true] = [true, false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#print "W21_RULE30_AUDIT_b085916bd644464468a3bb7f03ceee2d"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_six

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true]) = [true, false] ++ [true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#print "W21_RULE30_AUDIT_a35f7ab9120e55ffee764ee4b377d74f"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, xs.headD false = true → (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)).headD false = true → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#print "W21_RULE30_AUDIT_cc88e83d993e2178a4a4a5414e4bdcd9"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent

example : (∀ (x a b : ℕ), (x >>> a) >>> b = x >>> (a + b)) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#print "W21_RULE30_AUDIT_39c94896644403c59f61511ef5ca4107"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add

example : (∀ (x k : ℕ), (x <<< 1) >>> (k + 1) = x >>> k) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#print "W21_RULE30_AUDIT_f05557570daceb53855c359a1bf4421a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel

example : (∀ (x k : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep x >>> (k + 1) = (x >>> (k + 2)) ^^^ ((x >>> (k + 1)) ||| (x >>> k))) := @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#check @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#print "W21_RULE30_AUDIT_fb1880ee228feba7d967035dbed38567"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#print "W21_RULE30_AUDIT_f596559de7a9f7f030dface1143a3c85"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x >>> 1) = _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x >>> 1) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#print "W21_RULE30_AUDIT_50d554d12c55b742f48e04cc3d615280"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x / 2) = x / 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#print "W21_RULE30_AUDIT_8bc321d5129feeb0f4ee2fbb3fd20230"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half

example : (∀ (x : ℕ), x / 2 ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#print "W21_RULE30_AUDIT_24890f31ea03b7e16c7aea6e1c3d489b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#print "W21_RULE30_AUDIT_d40589080783f19e1bc99e5fd1052a96"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#print "W21_RULE30_AUDIT_1b42c881077e59505d7a0e8275c7fab2"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 1 → x = 3 ∨ x = 13 ∨ x = 27) := @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#check @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#print "W21_RULE30_AUDIT_79633638bb7cc500ad07f65de2606d2d"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x) % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x)) % 2 = 0) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#print "W21_RULE30_AUDIT_1643cdddc7fc12646396bd364c21ceda"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six

example : (∀ (w a b c : ℤ), a < b → 2 * b ≤ c → 2 * (c - a) ≤ w + 1 → w + c + 1 ≤ 2 * w) := @_root_.MathFleetW21Rule30.three_snapshots_latest_age_bound_int
#check @_root_.MathFleetW21Rule30.three_snapshots_latest_age_bound_int
#print "W21_RULE30_AUDIT_06969b1ec4807500638048f4fbf448ec"
#print axioms _root_.MathFleetW21Rule30.three_snapshots_latest_age_bound_int

example : (∀ (t : ℕ) (i : ℤ), i < -(t : ℤ) → _root_.Rule30.state t i = false) := @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#check @_root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time
#print "W21_RULE30_AUDIT_894ff5c60be765b42a90cb9242164087"
#print axioms _root_.MathFleetW21Rule30.state_eq_false_of_lt_neg_time

example : (∀ {lag : Option ℕ} {t : ℕ} {i : ℤ}, _root_.MathFleetW21Rule30.lagProbe lag t i = true → -((t + _root_.MathFleetW21Rule30.lagRadius lag : ℕ) : ℤ) ≤ i) := @_root_.MathFleetW21Rule30.lagProbe_left_support
#check @_root_.MathFleetW21Rule30.lagProbe_left_support
#print "W21_RULE30_AUDIT_a89ff845e26147a73136aecba2dcef73"
#print axioms _root_.MathFleetW21Rule30.lagProbe_left_support

example : (∀ {lag : Option ℕ} (t h w : ℕ) (q : ℤ), _root_.MathFleetW21Rule30.lagProbe lag t q = true → -(w : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) ≤ q + (h : ℤ) → q + (h : ℤ) + 2 * ((t : ℤ) + (_root_.MathFleetW21Rule30.lagRadius lag : ℤ) + (q + (h : ℤ))) ≤ -(_root_.MathFleetW21Rule30.lagRadius lag : ℤ) → t + h + 4 * _root_.MathFleetW21Rule30.lagRadius lag ≤ 2 * w) := @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#check @_root_.MathFleetW21Rule30.actual_front_certificate_age_bound
#print "W21_RULE30_AUDIT_27dc693c0fe2b2d2f8daabf5bb3cf001"
#print axioms _root_.MathFleetW21Rule30.actual_front_certificate_age_bound

