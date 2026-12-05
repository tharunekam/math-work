import ExtremaData

namespace FourTermInterval.Extrema

theorem step (table : Nat → Nat) (masks : List Nat) (r i : Nat) (prior : List Nat) (code need : Nat)
    (off : classify table masks r (i+1) prior code need = true)
    (on : classify table masks r (i+1) (i::prior) (code+2^i) (need-1) = true) :
    classify table masks (r+1) i prior code need = true := by
  simp [classify, off, on]

theorem exclude (table : Nat → Nat) (masks : List Nat) (r i : Nat) (prior : List Nat) (code need : Nat)
    (off : classify table masks r (i+1) prior code need = true) (bad : allowed prior i = false) :
    classify table masks (r+1) i prior code need = true := by
  simp [classify, off, bad]

end FourTermInterval.Extrema
