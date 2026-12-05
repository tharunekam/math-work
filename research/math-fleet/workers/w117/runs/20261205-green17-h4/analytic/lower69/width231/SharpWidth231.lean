import Long69Cover
import Long69Close13
import Long69Close14
import Long69Close15
import Long69Close16
import Witness230

/-! The sharp interval threshold for five reds in every 69-term step-two progression. -/
namespace Green17Long69
open Green17Prefix204

theorem five_of_width_231 (n : Nat) (f : Nat → Bool) (m : Coloring n f)
    (wide : 231≤n) (s : Nat) (fits : s+136<n) :
    5≤count (fun j => f (s+2*j)) 0 69 :=
  all_windows T13.no_model T14.no_model T15.no_model T16.no_model n f m wide s fits

theorem failure_at_230 : ∃ f : Nat → Bool, Coloring 230 f ∧
    count (fun j => f (3+2*j)) 0 69=4 := by
  exact witness230_at_three

theorem original_five (f : Nat → Bool) (m : Green17Tight139.Original278 f)
    (s : Nat) (fits : s+136<278) : 5≤count (fun j => f (s+2*j)) 0 69 :=
  five_of_width_231 278 f ⟨m.free,m.hit⟩ (by decide) s fits

#print axioms five_of_width_231
#print axioms failure_at_230
#print axioms original_five
end Green17Long69
