import MathFleet.W406.FirstSix
import MathFleet.W406.Depth42
import MathFleet.W114.WitnessDerives

/-! A uniform lower bound on the fuel of TheBarLab's registered finite-43
state. The first prime-47 successor is forced at every available level. -/
namespace MathFleet.W406.RegisteredFuel
open MathFleet.W114

theorem necessaryFuel {l : ℕ} (w : HasWitness l 43 2 16777216 {13,19,31,43}) :
    44 ≤ l := by
  cases l with
  | zero => exact False.elim (hasWitness_derives w)
  | succ n =>
    have d : Derives (n+1) 43 2 16777216 {13,19,31,43} := hasWitness_derives w
    have first : Derives n 47 1 268435456 {13,19,31,43,47} :=
      (UnavoidableFirstRow.necessarySix (F := Derives n) d).1
    exact Nat.succ_le_succ (UnavoidableDepth.minimumFuel (derives_hasWitness first))

end MathFleet.W406.RegisteredFuel
