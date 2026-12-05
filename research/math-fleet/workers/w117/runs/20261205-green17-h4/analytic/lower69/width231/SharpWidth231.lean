import Long69Cover
import Long69Close13
import Long69Close14
import Long69Close15
import Long69Close16
import BitSharp230T15

/-! The sharp interval threshold for five reds in every 69-term step-two progression. -/
namespace Green17Long69
open Green17Prefix204

theorem five_of_width_231 (n : Nat) (f : Nat → Bool) (m : Coloring n f)
    (wide : 231≤n) (s : Nat) (fits : s+136<n) :
    5≤count (fun j => f (s+2*j)) 0 69 :=
  all_windows T13.no_model T14.no_model T15.no_model T16.no_model n f m wide s fits

theorem failure_at_230 : ∃ f : Nat → Bool, Coloring 230 f ∧
    count (fun j => f (3+2*j)) 0 69=4 := by
  let f := Green17BitWitness.S230T15.f
  refine ⟨f,⟨?_,?_⟩,Green17BitWitness.S230T15.four⟩
  · exact Green17BitWitness.free Green17BitWitness.S230T15.red 230 Green17BitWitness.S230T15.clean
  · exact Green17BitWitness.hit Green17BitWitness.S230T15.red Green17BitWitness.S230T15.blue 230
      Green17BitWitness.S230T15.all_cells Green17BitWitness.S230T15.blocked

theorem original_five (f : Nat → Bool) (m : Green17Tight139.Original278 f)
    (s : Nat) (fits : s+136<278) : 5≤count (fun j => f (s+2*j)) 0 69 :=
  five_of_width_231 278 f ⟨m.free,m.hit⟩ (by decide) s fits

#print axioms five_of_width_231
#print axioms failure_at_230
#print axioms original_five
end Green17Long69
