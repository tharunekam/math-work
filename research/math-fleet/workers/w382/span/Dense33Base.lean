import Extrema

namespace Erdos142Interval90.Dense33

open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def targets : List Nat := [7350354871,7365648823,7969628599,7970144695,7970144731,7977791707]

def caps (n : Nat) : Nat :=
  if n < 18 then ([0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11] : List Nat)[n]?.getD n else n

private theorem small_bounds : ∀ i : Fin 18, search i.val 0 [] (caps i.val + 1) = false := by
  decide +kernel

theorem caps_sound {s : Nat → Bool} {w : Nat} (free : Free s w)
    (j n : Nat) (inside : j+n ≤ w) : count s j n ≤ caps n := by
  by_cases small : n < 18
  · have translated := upper_of_search (small_bounds ⟨n,small⟩) (free_translate free inside)
    simpa only [count_translate, Nat.add_zero] using translated
  · simpa only [caps, if_neg small] using count_le s j n

theorem split {i n need code : Nat} {p : List Nat}
    (off : classify caps targets n (i+1) p code need = true)
    (on : (!allowed p i || classify caps targets n (i+1) (i::p) (code+2^i) (need-1)) = true) :
    classify caps targets (n+1) i p code need = true := by
  change (_ || (_ && _)) = true
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨off,on⟩))

end Erdos142Interval90.Dense33
