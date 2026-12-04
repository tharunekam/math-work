import UpperEnvelope
import WCFSeamIsolated
import WCF16B2SC00
import WCF16B2SC01
import WCF16B2SC02
import WCF16B2SC03
import WCF16B2SC04
import WCF16B2SC05
import WCF16B2SC06
import WCF16B2SC07
import WCF16B2SC08
import WCF16B2SC09
import WCF16B2SC10
import WCF16B2SC11
import WCF16B2SC12
import WCF16B2SC13
import WCF16B2SC14
import WCF16B2SC15

/-! Assemble the concrete two-hole half-envelope for the 16-row upper cap. -/
namespace CapDP.Packed.WCF16B2.Sparse
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.GeometryTransfer CapDP.SymbolicImage CapDP.PhysicalImage
open CapDP.WeightedImage CapDP.WeightedPhysical CapDP.UpperChart

private def Test (j used extra : Nat) : Prop :=
  CapDP.SparseMoves.check child (freeLayout 16) (root j used) (root (j+1) (used+extra)) 0 extra=true

private theorem six {P : Nat→Nat→Prop}
    (z₀ : P 0 0) (z₁ : P 0 1) (z₂ : P 0 2) (a₀ : P 1 0) (a₁ : P 1 1) (b₀ : P 2 0)
    (u v : Nat) (bound : u+v≤2) : P u v := by
  have pairs : (u=0 ∧ v=0) ∨ (u=0 ∧ v=1) ∨ (u=0 ∧ v=2) ∨
      (u=1 ∧ v=0) ∨ (u=1 ∧ v=1) ∨ (u=2 ∧ v=0) := by omega
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption

private theorem column_checks (j : Nat) (hj : j<16) :
    ∀ used extra, used+extra≤2 → Test j used extra := by
  interval_cases j
  · exact six (P:=Test 0) SC00.b0d0 SC00.b0d1 SC00.b0d2 SC00.b1d0 SC00.b1d1 SC00.b2d0
  · exact six (P:=Test 1) SC01.b0d0 SC01.b0d1 SC01.b0d2 SC01.b1d0 SC01.b1d1 SC01.b2d0
  · exact six (P:=Test 2) SC02.b0d0 SC02.b0d1 SC02.b0d2 SC02.b1d0 SC02.b1d1 SC02.b2d0
  · exact six (P:=Test 3) SC03.b0d0 SC03.b0d1 SC03.b0d2 SC03.b1d0 SC03.b1d1 SC03.b2d0
  · exact six (P:=Test 4) SC04.b0d0 SC04.b0d1 SC04.b0d2 SC04.b1d0 SC04.b1d1 SC04.b2d0
  · exact six (P:=Test 5) SC05.b0d0 SC05.b0d1 SC05.b0d2 SC05.b1d0 SC05.b1d1 SC05.b2d0
  · exact six (P:=Test 6) SC06.b0d0 SC06.b0d1 SC06.b0d2 SC06.b1d0 SC06.b1d1 SC06.b2d0
  · exact six (P:=Test 7) SC07.b0d0 SC07.b0d1 SC07.b0d2 SC07.b1d0 SC07.b1d1 SC07.b2d0
  · exact six (P:=Test 8) SC08.b0d0 SC08.b0d1 SC08.b0d2 SC08.b1d0 SC08.b1d1 SC08.b2d0
  · exact six (P:=Test 9) SC09.b0d0 SC09.b0d1 SC09.b0d2 SC09.b1d0 SC09.b1d1 SC09.b2d0
  · exact six (P:=Test 10) SC10.b0d0 SC10.b0d1 SC10.b0d2 SC10.b1d0 SC10.b1d1 SC10.b2d0
  · exact six (P:=Test 11) SC11.b0d0 SC11.b0d1 SC11.b0d2 SC11.b1d0 SC11.b1d1 SC11.b2d0
  · exact six (P:=Test 12) SC12.b0d0 SC12.b0d1 SC12.b0d2 SC12.b1d0 SC12.b1d1 SC12.b2d0
  · exact six (P:=Test 13) SC13.b0d0 SC13.b0d1 SC13.b0d2 SC13.b1d0 SC13.b1d1 SC13.b2d0
  · exact six (P:=Test 14) SC14.b0d0 SC14.b0d1 SC14.b0d2 SC14.b1d0 SC14.b1d1 SC14.b2d0
  · exact six (P:=Test 15) SC15.b0d0 SC15.b0d1 SC15.b0d2 SC15.b1d0 SC15.b1d1 SC15.b2d0

def envelope : Envelope where
  child := child
  dead := dead
  root := root
  initial := by rfl
  layer := by
    intro j used extra hj hb ins outs gs physical charge input
    exact CapDP.SparseMoves.path child dead physical (k:=0) rfl
      (column_checks j hj used extra hb) charge.symm input
  low := by
    intro rev b hb
    cases rev <;> interval_cases b <;> rfl
  seam := Seam.check

/-- Every packing of V pentominoes on the registered board leaves at least
five cells vacant in its first sixteen rows. -/
theorem upper_cap_bound {F : Family} (valid : IsPacking 33 F) :
    5≤((holes 33 F).filter (fun p => p.1<16)).card :=
  top_at_least_five envelope valid

end CapDP.Packed.WCF16B2.Sparse
