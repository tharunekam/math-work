import UpperEnvelope
import WCF16B2Seam
import WCF16B2C00
import WCF16B2C01
import WCF16B2C02
import WCF16B2C03
import WCF16B2C04
import WCF16B2C05
import WCF16B2C06
import WCF16B2C07
import WCF16B2C08
import WCF16B2C09
import WCF16B2C10
import WCF16B2C11
import WCF16B2C12
import WCF16B2C13
import WCF16B2C14
import WCF16B2C15

/-! Assemble the concrete two-hole half-envelope for the 16-row upper cap. -/
namespace CapDP.Packed.WCF16B2
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedImage CapDP.WeightedPhysical CapDP.UpperChart

private def Test (j used extra : Nat) : Prop :=
  direct child (freeLayout 16) ⟨root j used,root (j+1) (used+extra),0⟩ extra=true

private theorem six {P : Nat→Nat→Prop}
    (z₀ : P 0 0) (z₁ : P 0 1) (z₂ : P 0 2) (a₀ : P 1 0) (a₁ : P 1 1) (b₀ : P 2 0)
    (u v : Nat) (bound : u+v≤2) : P u v := by
  have pairs : (u=0 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v=2) ∨
      (u=1 ∧ v=0) ∨ (u=1 ∧ v=1) ∨ (u=2 ∧ v=0) := by omega
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

private theorem column_checks (j : Nat) (hj : j<16) :
    ∀ used extra, used+extra≤2 → Test j used extra := by
  interval_cases j
  · exact six (P:=Test 0) C00.b0d0 C00.b0d1 C00.b0d2 C00.b1d0 C00.b1d1 C00.b2d0
  · exact six (P:=Test 1) C01.b0d0 C01.b0d1 C01.b0d2 C01.b1d0 C01.b1d1 C01.b2d0
  · exact six (P:=Test 2) C02.b0d0 C02.b0d1 C02.b0d2 C02.b1d0 C02.b1d1 C02.b2d0
  · exact six (P:=Test 3) C03.b0d0 C03.b0d1 C03.b0d2 C03.b1d0 C03.b1d1 C03.b2d0
  · exact six (P:=Test 4) C04.b0d0 C04.b0d1 C04.b0d2 C04.b1d0 C04.b1d1 C04.b2d0
  · exact six (P:=Test 5) C05.b0d0 C05.b0d1 C05.b0d2 C05.b1d0 C05.b1d1 C05.b2d0
  · exact six (P:=Test 6) C06.b0d0 C06.b0d1 C06.b0d2 C06.b1d0 C06.b1d1 C06.b2d0
  · exact six (P:=Test 7) C07.b0d0 C07.b0d1 C07.b0d2 C07.b1d0 C07.b1d1 C07.b2d0
  · exact six (P:=Test 8) C08.b0d0 C08.b0d1 C08.b0d2 C08.b1d0 C08.b1d1 C08.b2d0
  · exact six (P:=Test 9) C09.b0d0 C09.b0d1 C09.b0d2 C09.b1d0 C09.b1d1 C09.b2d0
  · exact six (P:=Test 10) C10.b0d0 C10.b0d1 C10.b0d2 C10.b1d0 C10.b1d1 C10.b2d0
  · exact six (P:=Test 11) C11.b0d0 C11.b0d1 C11.b0d2 C11.b1d0 C11.b1d1 C11.b2d0
  · exact six (P:=Test 12) C12.b0d0 C12.b0d1 C12.b0d2 C12.b1d0 C12.b1d1 C12.b2d0
  · exact six (P:=Test 13) C13.b0d0 C13.b0d1 C13.b0d2 C13.b1d0 C13.b1d1 C13.b2d0
  · exact six (P:=Test 14) C14.b0d0 C14.b0d1 C14.b0d2 C14.b1d0 C14.b1d1 C14.b2d0
  · exact six (P:=Test 15) C15.b0d0 C15.b0d1 C15.b0d2 C15.b1d0 C15.b1d1 C15.b2d0

def envelope : Envelope where
  child := child
  dead := dead
  root := root
  initial := by rfl
  layer := fun j used extra hj hb =>
    direct_inclusion child dead (root j used) (root (j+1) (used+extra)) extra
      (column_checks j hj used extra hb)
  low := by
    intro rev b hb
    cases rev <;> interval_cases b <;> rfl
  seam := Seam.check

/-- Every packing of V pentominoes on the registered board leaves at least
five cells vacant in its first sixteen rows. -/
theorem upper_cap_bound {F : Family} (valid : IsPacking 33 F) :
    5≤((holes 33 F).filter (fun p => p.1<16)).card :=
  top_at_least_five envelope valid

end CapDP.Packed.WCF16B2
