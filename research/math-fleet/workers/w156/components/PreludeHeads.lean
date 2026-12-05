prelude
import Init.Prelude

namespace OMA.A093811HeadCertificateMinimal

noncomputable def digitProduct (places : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 1)
    (fun _ previous n =>
      Bool.rec (Nat.mul (Nat.mod n 10) (previous (Nat.div n 10))) 1 (Nat.beq n 0))
    places

noncomputable def headMaximum (length : Nat) : Nat :=
  Nat.rec 0 (fun n previous =>
    let next := digitProduct 2 n
    Bool.rec previous next (Nat.ble previous next)) length

noncomputable def capSum (length : Nat) : Nat :=
  Nat.rec 0 (fun q previous =>
    Nat.add previous (headMaximum (Nat.succ (Nat.div 99 (Nat.succ q))))) length

set_option maxRecDepth 65536 in
theorem value : Eq (capSum 99) 385 := Eq.refl 385

end OMA.A093811HeadCertificateMinimal
