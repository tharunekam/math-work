import FormalConjectures.Other.Rule30
import W21Rule30.LocalEnergyObstruction
import W21Rule30.PrefixExtensionClassification
import W21Rule30.SixReturnEnergyObstruction
import W21Rule30.OriginReachabilityWitness
import W21Rule30.ControlledHighPrefix

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Type identity only: this example does not prove the open conjecture.
example : (type_of% @_root_.Rule30.centerColumn_not_eventually_periodic) = (¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → _root_.Rule30.centerColumn (t + p) = _root_.Rule30.centerColumn t) := rfl

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ∀ (a b : Bool) (xs : List Bool), _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs ≤ _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (a :: b :: xs)) := @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#check @_root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two
#print "W21_RULE30_AUDIT_b034e5e8c364aec72289f39deb98af79"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.energy_prepend_two

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true] = [false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_three
#print "W21_RULE30_AUDIT_16108a09012e75b277f3f6eaea5b2ce7"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_three

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step [false, true, true] = [true, false, true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.step_six
#print "W21_RULE30_AUDIT_6ed54ee6554095959359b71d8a6ba757"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.step_six

example : (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step [true, true]) = [true, false] ++ [true, true]) := @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension
#print "W21_RULE30_AUDIT_2e874bae921a39db47a21351a22daa49"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.two_step_prefix_extension

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, xs.headD false = true → (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)).headD false = true → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent
#print "W21_RULE30_AUDIT_5dcb1d45e838c98d44e4195d3b88f69d"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_uniform_strict_descent

example : (∀ (x a b : ℕ), (x >>> a) >>> b = x >>> (a + b)) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add
#print "W21_RULE30_AUDIT_12fcbae687a0e833f36ca7f3e31c7140"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_right_add

example : (∀ (x k : ℕ), (x <<< 1) >>> (k + 1) = x >>> k) := @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#check @_root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel
#print "W21_RULE30_AUDIT_fab987b68d05a76ff52a16af990440ed"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.shift_left_one_cancel

example : (∀ (x k : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep x >>> (k + 1) = (x >>> (k + 2)) ^^^ ((x >>> (k + 1)) ||| (x >>> k))) := @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#check @_root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ
#print "W21_RULE30_AUDIT_981636aad25009f706006d32b9556d08"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.zeroStep_shift_succ

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq
#print "W21_RULE30_AUDIT_4b771ae2b4efb936f3842bb83b421a08"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_eq

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x >>> 1) = _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x >>> 1) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right
#print "W21_RULE30_AUDIT_6ccecf563ec132108885f4a3e2b9e460"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_shift_right

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap (x / 2) = x / 2) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half
#print "W21_RULE30_AUDIT_6febbc01f0fd5792ad1d5afca3cd7512"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_half

example : (∀ (x : ℕ), x / 2 ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet → _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x → x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension
#print "W21_RULE30_AUDIT_939d0ff1178ec93e0e7e89c5841ba62c"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet_extension

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap x = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff
#print "W21_RULE30_AUDIT_c7ba6fcba8848c5579c6052c589b81b0"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefixMap_fixed_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x ↔ x ∈ _root_.MathFleetW21Rule30.BoundaryResearch.prefixFixedSet) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff
#print "W21_RULE30_AUDIT_c2d62247cff94c7483a6da58a86f6e70"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_iff

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 1 → x = 3 ∨ x = 13 ∨ x = 27) := @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#check @_root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions
#print "W21_RULE30_AUDIT_04f3020b646ecdab9974ef01698f0180"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.odd_prefix_extensions

example : (∀ (x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x >>> 2 = x → x % 2 = 1 → _root_.MathFleetW21Rule30.BoundaryResearch.returnStep x % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x) % 2 = 0 ∨ _root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep (_root_.MathFleetW21Rule30.BoundaryResearch.returnStep x)) % 2 = 0) := @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#check @_root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six
#print "W21_RULE30_AUDIT_6d5bd43504585bbb291fd2535cdf7271"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.prefix_extension_fails_by_six

example : (_root_.MathFleetW21Rule30.BoundaryResearch.readLowFirst _root_.MathFleetW21Rule30.BoundaryResearch.longWitness = _root_.MathFleetW21Rule30.BoundaryResearch.longWitnessNat) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding
#print "W21_RULE30_AUDIT_f1303aecccf5e3b88bf0c5e177a21298"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_encoding

example : (∀ (a b : ℕ) (xs : List Bool), _root_.MathFleetW21Rule30.BoundaryResearch.returnRows a (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows b xs) = _root_.MathFleetW21Rule30.BoundaryResearch.returnRows (a + b) xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add
#print "W21_RULE30_AUDIT_1439a9767d5c9c1e432f61c6242c5ba6"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.returnRows_add

example : (∀ j : Fin 10, (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows j.val _root_.MathFleetW21Rule30.BoundaryResearch.longWitness).headD false = true) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black
#print "W21_RULE30_AUDIT_3bbd0eba7a0e15e5857a57165c46ced9"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_first_ten_black

example : (∀ j : Fin 4, _root_.MathFleetW21Rule30.BoundaryResearch.sixAdmissible (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows j.val _root_.MathFleetW21Rule30.BoundaryResearch.longWitness)) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows
#print "W21_RULE30_AUDIT_84405396fd521025d219c832e7941887"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_six_windows

example : (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows 4 _root_.MathFleetW21Rule30.BoundaryResearch.longWitness = [true, true, false, false, false, false, true, true] ++ _root_.MathFleetW21Rule30.BoundaryResearch.longWitness) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension
#print "W21_RULE30_AUDIT_e32baac6271ea0f940b81b658d572e7a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_prefix_extension

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo _root_.MathFleetW21Rule30.BoundaryResearch.longWitness ≤ _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows 4 _root_.MathFleetW21Rule30.BoundaryResearch.longWitness)) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease
#print "W21_RULE30_AUDIT_5e4a4dab0fdc07313b98c8e9b9be1d72"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_energy_nondecrease

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, _root_.MathFleetW21Rule30.BoundaryResearch.sixAdmissible xs → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent
#print "W21_RULE30_AUDIT_4e26cba238bbede09cbf0f1d2461ca4c"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_six_admissible_strict_descent

example : (∀ (cs xs : List Bool) (c : Bool) (ys : List Bool) (d : Bool), _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable xs c → _root_.MathFleetW21Rule30.BoundaryResearch.followControls cs xs c = some (ys, d) → _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable ys d) := @_root_.MathFleetW21Rule30.BoundaryResearch.followControls_sound
#check @_root_.MathFleetW21Rule30.BoundaryResearch.followControls_sound
#print "W21_RULE30_AUDIT_6473b378d908b50b34c622c076982b99"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.followControls_sound

example : (List.length _root_.MathFleetW21Rule30.BoundaryResearch.originControls = 120) := @_root_.MathFleetW21Rule30.BoundaryResearch.originControls_length
#check @_root_.MathFleetW21Rule30.BoundaryResearch.originControls_length
#print "W21_RULE30_AUDIT_829737b9986b97aca9dc7f3e91b14234"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.originControls_length

example : (_root_.MathFleetW21Rule30.BoundaryResearch.followControls _root_.MathFleetW21Rule30.BoundaryResearch.originControls [] true = some (_root_.MathFleetW21Rule30.BoundaryResearch.longWitness, true)) := @_root_.MathFleetW21Rule30.BoundaryResearch.originControls_certificate
#check @_root_.MathFleetW21Rule30.BoundaryResearch.originControls_certificate
#print "W21_RULE30_AUDIT_24e8a007cf83de58821d306dc7cde46a"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.originControls_certificate

example : (_root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable _root_.MathFleetW21Rule30.BoundaryResearch.longWitness true) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_origin_reachable
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_origin_reachable
#print "W21_RULE30_AUDIT_59aa6368aee033dbc5da56c0fc701df8"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_origin_reachable

example : (∀ (xs : List Bool), xs.headD false = true → _root_.MathFleetW21Rule30.BoundaryResearch.stepAux true xs = _root_.MathFleetW21Rule30.BoundaryResearch.step xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.stepAux_true_eq_step_of_head_true
#check @_root_.MathFleetW21Rule30.BoundaryResearch.stepAux_true_eq_step_of_head_true
#print "W21_RULE30_AUDIT_20bc35af92518a307a32d57b560c3326"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.stepAux_true_eq_step_of_head_true

example : (∀ {xs : List Bool}, _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable xs true → xs.headD false = true → _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) true) := @_root_.MathFleetW21Rule30.BoundaryResearch.origin_reachable_return
#check @_root_.MathFleetW21Rule30.BoundaryResearch.origin_reachable_return
#print "W21_RULE30_AUDIT_835ae2825f40de963ccc5fa55720c6ba"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.origin_reachable_return

example : (∀ n : ℕ, n ≤ 4 → _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable (_root_.MathFleetW21Rule30.BoundaryResearch.returnRows n _root_.MathFleetW21Rule30.BoundaryResearch.longWitness) true) := @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_returns_reachable
#check @_root_.MathFleetW21Rule30.BoundaryResearch.longWitness_returns_reachable
#print "W21_RULE30_AUDIT_c0dc67405de110694dc529873167f837"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.longWitness_returns_reachable

example : (∀ (r : ℕ) (we wo : List Bool → ℝ), (∀ v, 0 ≤ we v) → (∀ v, 0 ≤ wo v) → ¬ ∀ xs : List Bool, _root_.MathFleetW21Rule30.BoundaryResearch.OriginReachable xs true → _root_.MathFleetW21Rule30.BoundaryResearch.sixAdmissible xs → _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo (_root_.MathFleetW21Rule30.BoundaryResearch.step (_root_.MathFleetW21Rule30.BoundaryResearch.step xs)) < _root_.MathFleetW21Rule30.BoundaryResearch.energy r we wo xs) := @_root_.MathFleetW21Rule30.BoundaryResearch.no_origin_six_admissible_strict_descent
#check @_root_.MathFleetW21Rule30.BoundaryResearch.no_origin_six_admissible_strict_descent
#print "W21_RULE30_AUDIT_6c497f55cc19f70d1a563fdb60ffb1cb"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.no_origin_six_admissible_strict_descent

example : (∀ (x : ℕ) (b : Bool), _root_.MathFleetW21Rule30.BoundaryResearch.westWithWall x b >>> 1 = _root_.MathFleetW21Rule30.BoundaryResearch.highOne x) := @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_high
#check @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_high
#print "W21_RULE30_AUDIT_1d800ad31c28c7dddc7e2d23b1de81f2"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_high

example : (∀ (x n : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.highOne (x >>> n) = _root_.MathFleetW21Rule30.BoundaryResearch.highOne x >>> n) := @_root_.MathFleetW21Rule30.BoundaryResearch.highOne_shift
#check @_root_.MathFleetW21Rule30.BoundaryResearch.highOne_shift
#print "W21_RULE30_AUDIT_6171b7bb612e0e3e6e018aebd1901e03"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.highOne_shift

example : (∀ (X : ℕ → ℕ) (b : ℕ → Bool), (∀ u, X (u + 1) = _root_.MathFleetW21Rule30.BoundaryResearch.westWithWall (X u) (b u)) → ∀ (s n : ℕ), X (s + n) >>> n = _root_.MathFleetW21Rule30.BoundaryResearch.highIter n (X s)) := @_root_.MathFleetW21Rule30.BoundaryResearch.high_transport_of_evolution
#check @_root_.MathFleetW21Rule30.BoundaryResearch.high_transport_of_evolution
#print "W21_RULE30_AUDIT_32c8e8e0ed23ce15d222f70b6cc2d0bf"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.high_transport_of_evolution

example : (∀ (x : ℕ) (b : Bool), (_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall x b).testBit 0 = xor (x.testBit 1) (x.testBit 0 || b)) := @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_zero
#check @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_zero
#print "W21_RULE30_AUDIT_79a0e449935dafb5a94f232830141d7d"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_zero

example : (∀ (x : ℕ) (b : Bool) (j : ℕ), (_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall x b).testBit (j + 1) = xor (x.testBit (j + 2)) (x.testBit (j + 1) || x.testBit j)) := @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_succ
#check @_root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_succ
#print "W21_RULE30_AUDIT_d4eabbd491f030c5fee39eec17e414aa"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.westWithWall_bit_succ

example : (∀ (t j : ℕ), (_root_.MathFleetW21Rule30.BoundaryResearch.westAt t).testBit j = _root_.Rule30.state t (-((j : ℤ) + 1))) := @_root_.MathFleetW21Rule30.BoundaryResearch.westAt_testBit
#check @_root_.MathFleetW21Rule30.BoundaryResearch.westAt_testBit
#print "W21_RULE30_AUDIT_9fcb422e62e8e09f1f37f0dafe0284e2"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.westAt_testBit

example : (∀ (s n : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.westAt (s + n) >>> n = _root_.MathFleetW21Rule30.BoundaryResearch.highIter n (_root_.MathFleetW21Rule30.BoundaryResearch.westAt s)) := @_root_.MathFleetW21Rule30.BoundaryResearch.actual_high_transport
#check @_root_.MathFleetW21Rule30.BoundaryResearch.actual_high_transport
#print "W21_RULE30_AUDIT_536efc0ac99ae545b5f4f9d9b3ce9593"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.actual_high_transport

example : (_root_.MathFleetW21Rule30.BoundaryResearch.westAt 9 = 445) := @_root_.MathFleetW21Rule30.BoundaryResearch.actual_west_nine
#check @_root_.MathFleetW21Rule30.BoundaryResearch.actual_west_nine
#print "W21_RULE30_AUDIT_24188031bfee37ef4d284a13f088f20b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.actual_west_nine

example : (∀ (n q x : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.highIter (n + q) x = _root_.MathFleetW21Rule30.BoundaryResearch.highIter q (_root_.MathFleetW21Rule30.BoundaryResearch.highIter n x)) := @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_add
#check @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_add
#print "W21_RULE30_AUDIT_57a5af4bbba7658f8f28e278accef5e5"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.highIter_add

example : (∀ (n x k : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.highIter n (x >>> k) = _root_.MathFleetW21Rule30.BoundaryResearch.highIter n x >>> k) := @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_shift
#check @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_shift
#print "W21_RULE30_AUDIT_eabf1fc701bdd221a6661ce0b930626b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.highIter_shift

example : (∀ (n : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.highIter n 445 = _root_.MathFleetW21Rule30.BoundaryResearch.phaseNine (n % 4)) := @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_445
#check @_root_.MathFleetW21Rule30.BoundaryResearch.highIter_445
#print "W21_RULE30_AUDIT_0844f78d7fb4cca01a33303aa02cb03b"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.highIter_445

example : (∀ (n : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.westAt (9 + n) >>> n = _root_.MathFleetW21Rule30.BoundaryResearch.phaseNine (n % 4)) := @_root_.MathFleetW21Rule30.BoundaryResearch.actual_edge_nine_phase
#check @_root_.MathFleetW21Rule30.BoundaryResearch.actual_edge_nine_phase
#print "W21_RULE30_AUDIT_c8f420b5d02424d24be2d9e7c8d64c67"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.actual_edge_nine_phase

example : (∀ (n q : ℕ), _root_.MathFleetW21Rule30.BoundaryResearch.highIter q (_root_.MathFleetW21Rule30.BoundaryResearch.westAt (9 + n)) = _root_.MathFleetW21Rule30.BoundaryResearch.westAt (9 + n) → 4 ∣ q) := @_root_.MathFleetW21Rule30.BoundaryResearch.four_dvd_of_actual_prefix_recurrence
#check @_root_.MathFleetW21Rule30.BoundaryResearch.four_dvd_of_actual_prefix_recurrence
#print "W21_RULE30_AUDIT_fc0475f2585b01e63fed202e9ae7e21f"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.four_dvd_of_actual_prefix_recurrence

example : (_root_.MathFleetW21Rule30.BoundaryResearch.westAt 120 >>> 111 = 401) := @_root_.MathFleetW21Rule30.BoundaryResearch.actual_high_at_120
#check @_root_.MathFleetW21Rule30.BoundaryResearch.actual_high_at_120
#print "W21_RULE30_AUDIT_8e2177e4049757011edcc10aa1c11280"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.actual_high_at_120

example : (_root_.MathFleetW21Rule30.BoundaryResearch.westAt 120 ≠ 1040339709325262448634734442822280035) := @_root_.MathFleetW21Rule30.BoundaryResearch.actual_west_ne_energy_witness
#check @_root_.MathFleetW21Rule30.BoundaryResearch.actual_west_ne_energy_witness
#print "W21_RULE30_AUDIT_29a579278c0375e9a12cb9a58d19053e"
#print axioms _root_.MathFleetW21Rule30.BoundaryResearch.actual_west_ne_energy_witness

