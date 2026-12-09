import PrimeWindows

namespace WilsonCRT
open Finset

theorem lower_window_27 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 1601991297602767695658) :
    (m*(m+1)).primeFactors.card < 28 :=
  no_count_before_prime_prefix (t:=107) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_27

theorem lower_window_28 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 16725280171580233835800) :
    (m*(m+1)).primeFactors.card < 29 :=
  no_count_before_prime_prefix (t:=109) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_28

theorem lower_window_29 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 177792166982737481308293) :
    (m*(m+1)).primeFactors.card < 30 :=
  no_count_before_prime_prefix (t:=113) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_29

theorem lower_window_30 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 2003615966030675297856330) :
    (m*(m+1)).primeFactors.card < 31 :=
  no_count_before_prime_prefix (t:=127) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_30

theorem lower_window_31 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 22932432907404912775664091) :
    (m*(m+1)).primeFactors.card < 32 :=
  no_count_before_prime_prefix (t:=131) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_31

theorem lower_window_32 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 268417245403886075431841150) :
    (m*(m+1)).primeFactors.card < 33 :=
  no_count_before_prime_prefix (t:=137) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_32

theorem lower_window_33 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 3164592651606078362870770337) :
    (m*(m+1)).primeFactors.card < 34 :=
  no_count_before_prime_prefix (t:=139) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_33

theorem lower_window_34 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 38628776202971785578467849921) :
    (m*(m+1)).primeFactors.card < 35 :=
  no_count_before_prime_prefix (t:=149) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_34

theorem lower_window_35 {m : ℕ} (pos : 1 ≤ m) (small : m ≤ 474678348981529994249378640941) :
    (m*(m+1)).primeFactors.card < 36 :=
  no_count_before_prime_prefix (t:=151) (by decide +kernel) (by decide +kernel) pos small

#print axioms lower_window_35

end WilsonCRT
