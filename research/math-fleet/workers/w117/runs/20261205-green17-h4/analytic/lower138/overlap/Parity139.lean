import Orientation139
import HalfDisjunction

/-! Split an original 278-cell coloring into its two 139-cell parity colorings. -/

namespace Green17Orientation139
open Green17Tight139 Green17Prefix204

theorem original_parity (f : Nat → Bool) (m : Original278 f) (p : Nat) (par : p<2) :
    Original (fun j => f (2*j+p)) where
  free a d pos lim r0 r1 r2 := by
    apply m.free (2*a+p) (2*d) (by omega) (by omega) r0
    · simpa only [Nat.mul_add,Nat.add_right_comm] using r1
    · have eqn : 2*(a+2*d)+p=2*a+p+2*(2*d) := by omega
      simpa only [eqn] using r2
  hit a d pos lim := by
    obtain ⟨t,ht,bit⟩ := m.hit (2*a+p) (2*d) (by omega) (by omega)
    refine ⟨t,ht,?_⟩
    have prod : t*(2*d)=2*(t*d) := by rw [Nat.mul_left_comm]
    rw [prod] at bit
    simpa only [Nat.mul_add,Nat.add_right_comm] using bit

theorem parity_eleven (p : PositivePrefix) (f : Nat → Bool) (m : Original278 f)
    (cap : count f 0 278≤22) :
    count (fun j => f (2*j)) 0 139=11 ∧ count (fun j => f (2*j+1)) 0 139=11 := by
  have ev := eleven_if_positive p _ (original_parity f m 0 (by decide))
  have od := eleven_if_positive p _ (original_parity f m 1 (by decide))
  simp only [Nat.add_zero] at ev
  have parts := parity_count f 139
  change count f 0 278 = _ at parts
  omega

#print axioms original_parity
#print axioms parity_eleven
end Green17Orientation139
