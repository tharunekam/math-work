import SpentTransfer
namespace PentominoSpent

def depths (p q : Nat) := if (p=1 ∧ q=2) ∨ (p=2 ∧ q=1) then 15 else 5
def masks : Array (Array Nat) := #[
  #[0,0,0,0,0,0],
  #[0,0,0,0,0,0],
  #[0,0,1,0,0,0],
  #[32740,32740,32740,32736,32752,32738],
  #[0,0,0,0,0,0],
  #[0,4,0,0,4,0],
  #[0,0,0,1024,4,128],
  #[0,0,0,0,0,0],
  #[0,0,0,1,0,0],
  #[128,4,1024,0,0,0],
  #[0,0,0,0,0,0],
  #[0,0,0,0,0,0],
  #[32738,32752,32736,32740,32740,32740],
  #[0,0,0,0,0,0],
  #[0,0,0,0,0,0],
  #[0,0,0,0,0,0]]
def accepts (p q r y : Nat) := (((masks[4*p+q]?).getD #[])[r]?).getD 0 |>.testBit y

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cyclic5 : ∀ p : Fin 4,cyclic 5 p.val=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cyclic15 : ∀ p : Fin 4,cyclic 15 p.val=true := by decide +kernel

theorem cycles {p q : Nat} (pb : p<4) (qb : q<4) :
    cyclic (depths p q) p=true ∧ cyclic (depths p q) q=true := by
  unfold depths
  split
  · exact ⟨cyclic15 ⟨p,pb⟩,cyclic15 ⟨q,qb⟩⟩
  · exact ⟨cyclic5 ⟨p,pb⟩,cyclic5 ⟨q,qb⟩⟩

end PentominoSpent
#print axioms PentominoSpent.cycles
