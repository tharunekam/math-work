import lemmas.EndpointMassLower7759
import lemmas.EndpointMassUpper7759
import DyadicSquareBridge7759

/-!
# Joint exact-signature checks for the finite endpoint and dyadic bridges

This assembly imports the previously checked, unchanged modules together.
Its proofs are exact applications or definitional comparisons. It adds no
analytic assumptions or conclusion about the open registered Erdős problem.

Session: sess-20261211-2243-7759.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntegrationSignatures7759

open EndpointWeightCore7759

theorem consistent_definition (b : Nat → Nat) :
    EndpointGapInvolution.Consistent b =
      (∀ i j x y : Nat, 0 < i → 0 < j → 0 < b i → 0 < b j →
        (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
        x < y → b (y - x) = x) := rfl

theorem mark_definition (b : Nat → Nat) (x : Nat) :
    EndpointGapInvolution.Mark b x =
      (∃ i, 0 < i ∧ 0 < b i ∧ (x = b i ∨ x = b i + i)) := rfl

theorem lower_contract (b : Nat → Nat) (N : Nat)
    (code : EndpointGapInvolution.Consistent b) :
    (population b N - 1) * markWeight b N ≤ 2 * endpointMass b N :=
  EndpointMassLower7759.endpointMass_lower b N code

theorem upper_contract (b : Nat → Nat) (N : Nat) :
    endpointMass b N ≤ population b (2 * N) * markWeight b N :=
  EndpointMassUpper7759.endpointMass_upper b N

theorem upper_consistent_contract (b : Nat → Nat) (N : Nat)
    (code : EndpointGapInvolution.Consistent b) :
    endpointMass b N ≤ population b (2 * N) * markWeight b N :=
  EndpointMassUpper7759.endpointMass_upper_of_consistent code N

theorem before_definition (F : Nat → Nat) (K n : Nat) :
    DyadicSquareBridge7759.before F K n =
      (match n with
        | 0 => 0
        | k + 1 => 2 ^ (K - k) * DyadicShellIdentity7759.cumulative F k) := by
  cases n <;> rfl

theorem interval_contract (F : Nat → Nat) (K start len L U : Nat)
    (hrange : start + len ≤ K + 1)
    (h : ∀ i, i < len →
      L ≤ (2 ^ (K - (start + i))) ^ 2 *
        (F (start + i) * DyadicShellIdentity7759.cumulative F (start + i)) ∧
      (2 ^ (K - (start + i))) ^ 2 *
        (F (start + i) * DyadicShellIdentity7759.cumulative F (start + i)) ≤ U) :
    (DyadicSquareBridge7759.before F K start) ^ 2 + L * len ≤
      (DyadicSquareBridge7759.before F K (start + len)) ^ 2 ∧
    (DyadicSquareBridge7759.before F K (start + len)) ^ 2 ≤
      (DyadicSquareBridge7759.before F K start) ^ 2 + 2 * U * len :=
  DyadicSquareBridge7759.interval_bounds F K start len L U hrange h

theorem interval_difference_contract (F : Nat → Nat) (K start len L U : Nat)
    (hrange : start + len ≤ K + 1)
    (h : ∀ i, i < len →
      L ≤ (2 ^ (K - (start + i))) ^ 2 *
        (F (start + i) * DyadicShellIdentity7759.cumulative F (start + i)) ∧
      (2 ^ (K - (start + i))) ^ 2 *
        (F (start + i) * DyadicShellIdentity7759.cumulative F (start + i)) ≤ U) :
    L * len ≤ (DyadicSquareBridge7759.before F K (start + len)) ^ 2 -
      (DyadicSquareBridge7759.before F K start) ^ 2 ∧
    (DyadicSquareBridge7759.before F K (start + len)) ^ 2 -
      (DyadicSquareBridge7759.before F K start) ^ 2 ≤ 2 * U * len :=
  DyadicSquareBridge7759.interval_difference_bounds F K start len L U hrange h

theorem horizon_contract (F : Nat → Nat) (K start L U : Nat)
    (hstart : start ≤ K + 1)
    (h : ∀ j, start ≤ j → j ≤ K →
      L ≤ (2 ^ (K - j)) ^ 2 * (F j * DyadicShellIdentity7759.cumulative F j) ∧
      (2 ^ (K - j)) ^ 2 * (F j * DyadicShellIdentity7759.cumulative F j) ≤ U) :
    L * (K + 1 - start) ≤ (DyadicShellIdentity7759.cumulative F K) ^ 2 -
      (DyadicSquareBridge7759.before F K start) ^ 2 ∧
    (DyadicShellIdentity7759.cumulative F K) ^ 2 -
      (DyadicSquareBridge7759.before F K start) ^ 2 ≤ 2 * U * (K + 1 - start) :=
  DyadicSquareBridge7759.horizon_difference_bounds F K start L U hstart h

end IntegrationSignatures7759

#check IntegrationSignatures7759.consistent_definition
#check IntegrationSignatures7759.mark_definition
#check IntegrationSignatures7759.lower_contract
#check IntegrationSignatures7759.upper_contract
#check IntegrationSignatures7759.upper_consistent_contract
#check IntegrationSignatures7759.before_definition
#check IntegrationSignatures7759.interval_contract
#check IntegrationSignatures7759.interval_difference_contract
#check IntegrationSignatures7759.horizon_contract

#print axioms IntegrationSignatures7759.consistent_definition
#print axioms IntegrationSignatures7759.mark_definition
#print axioms IntegrationSignatures7759.lower_contract
#print axioms IntegrationSignatures7759.upper_contract
#print axioms IntegrationSignatures7759.upper_consistent_contract
#print axioms IntegrationSignatures7759.before_definition
#print axioms IntegrationSignatures7759.interval_contract
#print axioms IntegrationSignatures7759.interval_difference_contract
#print axioms IntegrationSignatures7759.horizon_contract
