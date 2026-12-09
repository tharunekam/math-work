import PrimeWindows

namespace WilsonExpandedWitnesses
open Finset

theorem count_below_30_witness {m : ℕ} (pos : 1≤m) (small : m≤117856939876894379285296094) :
    (m*(m+1)).primeFactors.card<33 :=
  WilsonCRT.no_count_before_prime_prefix (t:=137) (by decide +kernel) (by decide +kernel) pos small

#print axioms count_below_30_witness

theorem count_below_31_witness {m : ℕ} (pos : 1≤m) (small : m≤2573554987751479983938279670) :
    (m*(m+1)).primeFactors.card<34 :=
  WilsonCRT.no_count_before_prime_prefix (t:=139) (by decide +kernel) (by decide +kernel) pos small

#print axioms count_below_31_witness

theorem count_below_33_witness {m : ℕ} (pos : 1≤m) (small : m≤1607359864908099906562089367950) :
    (m*(m+1)).primeFactors.card<37 :=
  WilsonCRT.no_count_before_prime_prefix (t:=157) (by decide +kernel) (by decide +kernel) pos small

#print axioms count_below_33_witness

theorem count_below_34_witness {m : ℕ} (pos : 1≤m) (small : m≤20261534636809373880323169849030) :
    (m*(m+1)).primeFactors.card<38 :=
  WilsonCRT.no_count_before_prime_prefix (t:=163) (by decide +kernel) (by decide +kernel) pos small

#print axioms count_below_34_witness

end WilsonExpandedWitnesses
