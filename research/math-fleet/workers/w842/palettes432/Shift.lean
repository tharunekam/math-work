import Transport
import XorClassification

namespace EricksonFamily

open EricksonXorArithmetic

/-- Use the background and an optional shared mark to translate both counts. -/
theorem avoid_shift {c m h : Nat} (hc : 4≤c) (hm : 3 ≤ m) (mc : m<c)
    (shift : h=1 ∨ h=2) (full : c-h ∉ bad) (gap : m-h ∈ bad) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨n,hn⟩ : ∃ n, Spec n (c-h) := (classification _).mpr full
  have shiftBounds : 1≤h ∧ h≤2 := by omega
  have kpos : 0<c-h := by omega
  have dpos : 0 < m-h := by omega
  have order := spec_budget hn kpos (Nat.sub_le c h) hc
  let b := h-1
  have be : b≤1 := by dsimp [b]; omega
  have csum : c-h+b+1=c := by dsimp [b]; omega
  have msum : m-h+b+1=m := by dsimp [b]; omega
  have none (t : Nat) : ¬Spec t (m-h) := fun hspec => not_bad ⟨t,hspec⟩ gap
  have fin := avoid_realized (realize_spec hn) (b:=b) (by simpa only [csum] using order.2)
    order.1 kpos be dpos none
  simpa only [csum,msum] using fin

end EricksonFamily
