import FormalConjectures.Other.Rule30
import W21Rule30.LocalEnergyObstruction
import W21Rule30.PrefixExtensionClassification
import W21Rule30.PrefixIteration
import W21Rule30.SixReturnEnergyObstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ∀ (a b : Bool) (xs : List Bool), _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs ≤ _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (a :: b :: xs)) := @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#check @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#print "W21_RULE30_AUDIT_6905a2657492f55dd1bb6ef594cd58ca"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true] = [false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#print "W21_RULE30_AUDIT_ed22ded6233aaf5c8f32be76404c52e6"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_three

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [false, true, true] = [true, false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#print "W21_RULE30_AUDIT_d59b66b246eff83e2c890885e51f3590"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_six

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true]) = [true, false] ++ [true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#print "W21_RULE30_AUDIT_50de8b39bb93747018e2cbf6d99165ec"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, xs.headD false = true → (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)).headD false = true → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#print "W21_RULE30_AUDIT_2ee87eb24ee67bef391270a210a40e8c"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent

example : (∀ (x a b : ℕ), (x >>> a) >>> b = x >>> (a + b)) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#print "W21_RULE30_AUDIT_926cb39219c1347a101602b02656ae9e"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add

example : (∀ (x k : ℕ), (x <<< 1) >>> (k + 1) = x >>> k) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#print "W21_RULE30_AUDIT_06d81274e5fbb4ce6b3e5afe15035438"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel

example : (∀ (x k : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep x >>> (k + 1) = (x >>> (k + 2)) ^^^ ((x >>> (k + 1)) ||| (x >>> k))) := @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#check @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#print "W21_RULE30_AUDIT_34cac566f6ac81907a86a2ad0f347f0a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#print "W21_RULE30_AUDIT_21b693ad81cec58bc1691708b3f44caa"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x >>> 1) = _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x >>> 1) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#print "W21_RULE30_AUDIT_a1a5099a8aa65eb9afdf3749353121a1"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x / 2) = x / 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#print "W21_RULE30_AUDIT_11b4ac41378b1a55fb8b2b379ccd6e0e"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half

example : (∀ (x : ℕ), x / 2 ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#print "W21_RULE30_AUDIT_e14fb828428012debfdd8b6a200b080b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#print "W21_RULE30_AUDIT_334c81ef00b02c0d2ec3fbe196d843e4"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#print "W21_RULE30_AUDIT_3299a657f1e2dac2c3934ae84ba7411b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 1 → x = 3 ∨ x = 13 ∨ x = 27) := @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#check @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#print "W21_RULE30_AUDIT_17d20a95cea05828f0739ea6c4458b75"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x) % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x)) % 2 = 0) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#print "W21_RULE30_AUDIT_6f41dc6ecd2de6322e92f8cddcecfa1d"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six

example : (∀ (k x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x >>> k) = _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x >>> k) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right_all
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right_all
#print "W21_RULE30_AUDIT_7a94bfd2eeac2ca60c5e93448d9b7e3a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right_all

example : (∀ (n x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixIter n x = _root_.MathFleetW21Rule30.BoundaryResearch.returnIter n x >>> (2 * n)) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_eq_returnIter_shift
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_eq_returnIter_shift
#print "W21_RULE30_AUDIT_504d6142df2d76adbd9d2ac892b6267e"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_eq_returnIter_shift

example : (∀ (n x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixIter n x = x ↔ _root_.MathFleetW21Rule30.BoundaryResearch.returnIter n x >>> (2 * n) = x) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_fixed_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_fixed_iff
#print "W21_RULE30_AUDIT_a1630a2a9e413575542b2f4eb714561a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixIter_fixed_iff

example : (_root_.MathFleetW21Rule30.BoundaryResearch.readLowFirst _root_.MathFleetW21Rule30.BoundaryResearch.longWitness = _root_.MathFleetW21Rule30.BoundaryResearch.longWitnessNat) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding
#print "W21_RULE30_AUDIT_459c8cec3aaf14e4b81229dde5bd4d33"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding

example : (∀ (a b : ℕ) (xs : List Bool), _root_.MathFleetW21Rule30.BoundaryResearch.returnRows a (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows b xs) = _root_.MathFleetW21Rule30.BoundaryResearch.returnRows (a + b) xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add
#print "W21_RULE30_AUDIT_7e7186e637bb411190bc51f44780530f"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add

example : (∀ j : Fin 10, (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows j.val _root_.MathFleetW21Rule30.BoundaryResearch.longWitness).headD false = true) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black
#print "W21_RULE30_AUDIT_6d0efa5e4a15a9e2926f126e81fe08e9"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black

example : (∀ j : Fin 4, _root_.MathFleetW21Rule30.BoundaryResearch.sixAdmissible (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows j.val _root_.MathFleetW21Rule30.BoundaryResearch.longWitness)) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows
#print "W21_RULE30_AUDIT_4acc2c63ac70b2572e9c92ef2dae3ed9"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows

example : (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows 4 _root_.MathFleetW21Rule30.BoundaryResearch.longWitness = [true, true, false, false, false, false, true, true] ++ _root_.MathFleetW21Rule30.BoundaryResearch.longWitness) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension
#print "W21_RULE30_AUDIT_7a721934438b05e74b3ded364916a5bf"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo _root_.MathFleetW21Rule30.BoundaryResearch.longWitness ≤ _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows 4 _root_.MathFleetW21Rule30.BoundaryResearch.longWitness)) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease
#print "W21_RULE30_AUDIT_6facb42e66966ecc13c416fd431faf34"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, _root_.MathFleetW21Rule30.BoundaryResearch.sixAdmissible xs → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent
#print "W21_RULE30_AUDIT_664acdf3b25f101e12f7f0b3c1565095"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent

