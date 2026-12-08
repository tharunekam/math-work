prelude
import Support26407MaskModel
import Support26407PackingMass

/-! The per-mask upper bounds in the original 26407 certificate use units of
10^-18. A zero marks a row already excluded by the physical direct tests.
The final classification states its residual-cost premise explicitly. -/
namespace Support26407PackingRows
open Support26407DirectMasks Support26407PackingMass Force8191Euler

def upperTable : Arm → List Nat
  | .x => [382358400535, 383032103318, 345196222437, 0, 322858648972, 0,
      0, 0, 0, 0, 347840916051, 0,
      0, 0, 0, 0, 396317003297, 76769308914,
      359154825199, 0, 336817251734, 0, 0, 0,
      0, 0, 268751186005, 0, 0, 0,
      0, 0]
  | .y => [47052709919, 47059628691, 41415549185, 41422467957, 47275744676, 47282663448,
      41638583942, 41645502714, 47499553210, 47506471982, 41862392476, 41869311248,
      47722587967, 47729506739, 42085427233, 0, 35784858233, 35791777005,
      30147697499, 30154616271, 36007892990, 36014811762, 30370732256, 5469263040,
      36231701524, 36238620296, 30594540790, 5693070364, 36454736281, 8989874977,
      30817575547, 0, 47893198504, 47900117276, 42256037770, 42262956542,
      48116233265, 48123152037, 42479072531, 42485991303, 48340041795, 48346960567,
      42702881061, 42709799833, 48563076556, 48569995328, 42925915822, 0,
      36625346818, 36632265590, 30988186084, 30995104856, 36848381579, 36855300351,
      31211220845, 0, 37072190109, 37079108881, 31435029375, 0,
      37295224870, 0, 0, 0]

def upper (a : Arm) (m : Nat) := (upperTable a)[m]?.getD 0

def core (a : Arm) (m : Nat) := anchors a ++ selected a m

def short (a : Arm) (m : Nat) : Bool :=
  let k := core a m
  decide (eulerNum k * ((exceptionalFloor+1)*(exceptionalFloor+1)) * L <
      (2*k.prod*(exceptionalFloor*exceptionalFloor)) * (L-upper a m))

def candidates : Arm → List Nat
  | .x => [1, 10, 17, 26]
  | .y => [29, 30, 39, 43, 45]

def survivors (a : Arm) : List Nat :=
  (List.range (2^(names a).length)).filter (fun m => decide (0 < upper a m) && !short a m)

theorem x_survivors : survivors .x = candidates .x := by decide +kernel
theorem y_survivors : survivors .y = candidates .y := by decide +kernel


#print axioms x_survivors
#print axioms y_survivors
end Support26407PackingRows
