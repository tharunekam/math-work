import Repeated41Tail1913Certificates

/-! Kernel evaluation of the first five hundred possible primitive prime
progression steps at the mixed index. The exponent has 23 binary digits. -/

namespace Repeated41TailMixedScanD20
open Repeated41Tail1913Certificates

set_option maxRecDepth 8192
set_option exponentiation.threshold 7100000
set_option maxHeartbeats 0

private def m := 2657*2659
private theorem scan : ∀ i : Fin 500, let q := 4*m*(i.val+1)+1
    powLoop q 4 24 m ≠ q - 1 := by decide +kernel

/-- A primitive mixed-index divisor in this progression must occur beyond step 500. -/
theorem no_small_step {k : Nat} (pos : 1 ≤ k) (bound : k ≤ 500) :
    ¬(4*(2657*2659)*k+1) ∣ 4^(2657*2659)+1 := by
  intro hd
  let q := 4*m*k+1
  have qgt : 1 < q := by dsimp [q, m]; omega
  have rem := Nat.mod_lt (4^m) (by omega : 0 < q)
  have h0 : (4^m+1)%q = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt qgt] at h0
  have eq : 4^m%q = q-1 := by
    by_cases small : 4^m%q+1 < q
    · rw [Nat.mod_eq_of_lt small] at h0
      omega
    · omega
  let i : Fin 500 := ⟨k-1, by omega⟩
  have hi : i.val+1 = k := by dsimp [i]; omega
  have h := scan i
  dsimp only at h
  rw [hi] at h
  exact h ((powLoop_correct q 4 24 m (by decide)).trans eq)

end Repeated41TailMixedScanD20
#print axioms Repeated41TailMixedScanD20.no_small_step
