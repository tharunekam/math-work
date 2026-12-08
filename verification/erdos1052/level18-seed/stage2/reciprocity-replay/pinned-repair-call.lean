import NonDonorCore

set_option warningAsError true

namespace PrescribedPrimeNativeCall

structure Representative where
  val : Nat

theorem explicit_call {p : Nat} (x : Representative) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) (square : x.val^2 % p = 53 % p)
    (fermat : x.val^(p-1) % p = 1) : False := by
  exact NonDonorCore.no_fermat_square (p := p) (a := x.val) seed res square fermat

theorem scoped_call {p : Nat} (x : Representative) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) (square : x.val^2 % p = 53 % p)
    (fermat : x.val^(p-1) % p = 1) : False := by
  set_option exponentiation.threshold 262144 in
    exact NonDonorCore.no_fermat_square (p := p) (a := x.val) seed res square fermat

end PrescribedPrimeNativeCall
