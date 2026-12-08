import PairedWalks
import ShallowAll
import ShortFlags
namespace PentominoPhysical
open OMA.S_oeis_a214294
open PentominoShallowDiagonal

set_option maxHeartbeats 0 in
private theorem data_small : ∀ (i : Fin 194) (x : Fin 15), bits i.val x.val<32 := by decide +kernel

private theorem mask_small {i : Nat} (hi : i<194) (x : Nat) : bits i x<32 := by
  by_cases h : x<15
  · exact data_small ⟨i,hi⟩ ⟨x,h⟩
  · simp [bits,h]

private theorem double_small : ∀ q : Fin 4, double q.val<194 := by decide +kernel

theorem shallow_mask {i : Nat} (hi : i<194) (H : Nat × Nat → Prop) (x : Nat)
    (agree : ∀ y<5, H (x,y) ↔ (bits i x).testBit y=true) : rowMask 5 x H=bits i x := by
  apply Nat.eq_of_testBit_eq
  intro y
  by_cases small : y<5
  · have eq : (rowMask 5 x H).testBit y=true ↔ (bits i x).testBit y=true := by
      rw [rowMask_bit,and_iff_right small]
      exact agree y small
    cases (rowMask 5 x H).testBit y <;> cases (bits i x).testBit y <;> simp_all
  · have lo : 2^5≤2^y := Nat.pow_le_pow_right (by decide) (by omega)
    have bit := Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask_small hi x) lo)
    classical
    simp [rowMask,PentominoSector18.Encode.gather_bit,small,bit]

theorem physical_shallow_edge {n i q : Nat} (large : 30≤n) (kind : i<194) (ordinary : q<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (near : ∀ x<n-15, ∀ y<5, defect (n:=n) F (x,y) ↔ (bits i x).testBit y=true)
    (far : ∀ x<13, ∀ y<5, defect (n:=n) F (flipPoint n (x,y)) ↔ (bits (double q) x).testBit y=true)
    (clear : ∀ x, x=n-15 ∨ x=n-15+1 → ∀ y<5, ¬defect (n:=n) F (x,y)) :
    (flag i (n%6)).testBit q=true := by
  have rightType := double_small ⟨q,ordinary⟩
  obtain ⟨L,R,z,w,path,back,join⟩ := paired_physical_walks (d:=5) (k:=n-15) (f:=13)
    (by omega) (by omega) pack (bits i) (bits (double q))
    (fun x hx => shallow_mask kind _ x (near x hx))
    (fun x hx => shallow_mask rightType _ x (far x hx)) clear
  have lin := phase_member (checked_flags kind).1 L z path
  have rin := phase_member (checked_flags rightType).1 R w back
  have ri : R 13∈fronts (double q) 13 := by simpa [rep] using rin
  by_cases big : 41≤n
  · exact edge_flag big ordinary (checked_flags kind).2 lin ri join
  · have idx : rep (n-15)=n-15 := by unfold rep; split <;> omega
    exact finite_edge kind ordinary large (by omega) (by simpa only [idx] using lin) ri join

end PentominoPhysical
#print axioms PentominoPhysical.physical_shallow_edge
