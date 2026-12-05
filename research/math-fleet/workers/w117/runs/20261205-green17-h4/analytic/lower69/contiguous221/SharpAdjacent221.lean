import Adjacent69Cover
import BitSharp69
import Adjacent69Close13
import Adjacent69Close14
import Adjacent69Close15
import Adjacent69Close16

/-! Sharp interval width for five red cells in every contiguous window of length 69. -/
namespace Green17Adjacent69
open Green17Prefix204

theorem five_of_width_221 (n : Nat) (f : Nat → Bool) (m : Coloring n f)
    (wide : 221≤n) (s : Nat) (fits : s+68<n) : 5≤count (fun j => f (s+j)) 0 69 :=
  all_windows T13.no_model T14.no_model T15.no_model T16.no_model n f m wide s fits

def witnessRed : Nat := 12857079858262093284591823061602540973427748178356693610070016
def witnessBlue : Nat := 1684983809617056725073403851115665314561348098660607423375365570559

theorem failure_at_220 : ∃ f : Nat → Bool, Coloring 220 f ∧ count f 0 69=4 := by
  let f : Nat → Bool := fun i => witnessRed.testBit i
  have clean : Green17BitWitness.cleared witnessRed 2 (220/2)=true := by decide +kernel
  have blue : Green17BitWitness.cleared witnessBlue 16 (220/16)=true := by decide +kernel
  have covers : Green17BitWitness.cover witnessRed witnessBlue 220=true := by decide +kernel
  refine ⟨f,⟨Green17BitWitness.free witnessRed 220 clean,Green17BitWitness.hit witnessRed witnessBlue 220 covers blue⟩,?_⟩
  change count (fun i => witnessRed.testBit i) 0 69=4
  decide +kernel

theorem original_five (f : Nat → Bool) (m : Green17Tight139.Original278 f) (s : Nat)
    (fits : s+68<278) : 5≤count (fun j => f (s+j)) 0 69 :=
  five_of_width_221 278 f ⟨m.free,m.hit⟩ (by decide) s fits

#print axioms five_of_width_221
#print axioms failure_at_220
#print axioms original_five
end Green17Adjacent69
