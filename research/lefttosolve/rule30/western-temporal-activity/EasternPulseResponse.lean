prelude
import Init.Data.Nat.Lemmas
import EasternPulseMachine

namespace Rule30PulseResponse
open Rule30PulseMachine (State advance along along_succ along_second)
open Rule30SharpFlipTransfer (Orbit Law)
private def mem (mask : Nat) (s : State) := mask.testBit s.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem ready : ∀ s : State, s.val%32=21 → mem 0x200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000 s = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step0 : ∀ (s : State) (e : Bool), mem 0x200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000 s = true → mem 0x100000001000000010000000100000000000000010000000100000001000000010000000100000000000000010000000000000001000000010000000100000 (advance s true e) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step1 : ∀ (s : State) (e : Bool), mem 0x100000001000000010000000100000000000000010000000100000001000000010000000100000000000000010000000000000001000000010000000100000 s = true → mem 0x400000004000000040000000000000000000000040000000400000004000000040000000400000000000000040000000000000004000000040000000400000 (advance s false e) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step2 : ∀ (s : State) (e : Bool), mem 0x400000004000000040000000000000000000000040000000400000004000000040000000400000000000000040000000000000004000000040000000400000 s = true → mem 0x80000000800000008000000000000000000000008000000080000000800000008000000080000000000000008000000000000000800000008000000080000 (advance s false e) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem step3 : ∀ (s : State) (e : Bool), mem 0x80000000800000008000000000000000000000008000000080000000800000008000000080000000000000008000000000000000800000008000000080000 s = true → mem 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000 (advance s false e) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bit0 : ∀ s : State, mem 0x200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000 s = true → s.val.testBit 1 = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bit1 : ∀ s : State, mem 0x100000001000000010000000100000000000000010000000100000001000000010000000100000000000000010000000000000001000000010000000100000 s = true → s.val.testBit 1 = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bit2 : ∀ s : State, mem 0x400000004000000040000000000000000000000040000000400000004000000040000000400000000000000040000000000000004000000040000000400000 s = true → s.val.testBit 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bit3 : ∀ s : State, mem 0x80000000800000008000000000000000000000008000000080000000800000008000000080000000000000008000000000000000800000008000000080000 s = true → s.val.testBit 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem recovered : ∀ s : State, mem 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000 s = true → s.val%8=5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem preserve : ∀ (s : State) (e : Bool), s.val%8=5 → (advance s false e).val%8=5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem quiet : ∀ s : State, s.val%8=5 → s.val.testBit 1 = false := by decide +kernel

/-- Within a white continuation after a single black pulse, the eastern site two is black only at lags two and three. -/
theorem response (x : Orbit) (law : Law x) (a n : Nat) (z : Int) (hn : 4≤n)
    (initial : (along x a z).val%32=21) (black : x a z=true)
    (white : ∀ i, 0<i → i<n → x (a+i) z=false) :
    x a (z+2)=false ∧ x (a+1) (z+2)=false ∧ x (a+2) (z+2)=true ∧
      x (a+3) (z+2)=true ∧ ∀ i, 4≤i → i≤n → x (a+i) (z+2)=false := by
  let s (i : Nat) := along x (a+i) z
  let e (i : Nat) := x (a+i) (z+10)
  have ticked (i : Nat) : s (i+1)=advance (s i) (x (a+i) z) (e i) := by
    unfold s e
    rw [show a+(i+1)=a+i+1 by omega, along_succ x law]
  have h0 := ready (s 0) initial
  have h1 : mem 0x100000001000000010000000100000000000000010000000100000001000000010000000100000000000000010000000000000001000000010000000100000 (s 1) = true := by
    rw [show (1:Nat)=0+1 by decide, ticked 0, show x (a+0) z=true from black]
    exact step0 _ _ h0
  have h2 : mem 0x400000004000000040000000000000000000000040000000400000004000000040000000400000000000000040000000000000004000000040000000400000 (s 2) = true := by
    rw [show (2:Nat)=1+1 by decide, ticked 1, white 1 (by decide) (by omega)]
    exact step1 _ _ h1
  have h3 : mem 0x80000000800000008000000000000000000000008000000080000000800000008000000080000000000000008000000000000000800000008000000080000 (s 3) = true := by
    rw [show (3:Nat)=2+1 by decide, ticked 2, white 2 (by decide) (by omega)]
    exact step2 _ _ h2
  have h4 : mem 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000 (s 4) = true := by
    rw [show (4:Nat)=3+1 by decide, ticked 3, white 3 (by decide) (by omega)]
    exact step3 _ _ h3
  have settled (m : Nat) (hm : 4+m≤n) : (s (4+m)).val%8=5 := by
    induction m with
    | zero => exact recovered _ h4
    | succ m ih =>
      rw [show 4+(m+1)=(4+m)+1 by omega, ticked, white _ (by omega) (by omega)]
      exact preserve _ _ (ih (by omega))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (along_second x (a+0) z).symm.trans (bit0 _ h0)
  · exact (along_second x (a+1) z).symm.trans (bit1 _ h1)
  · exact (along_second x (a+2) z).symm.trans (bit2 _ h2)
  · exact (along_second x (a+3) z).symm.trans (bit3 _ h3)
  · intro i hi bound
    have eq : 4+(i-4)=i := by omega
    have st := settled (i-4) (by omega)
    rw [eq] at st
    exact (along_second x (a+i) z).symm.trans (quiet _ st)

end Rule30PulseResponse
#print axioms Rule30PulseResponse.response
