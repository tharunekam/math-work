import Affine138
import Parity139
import Tight22

/-! The same 138-cell refutation gives the exact 11/11 parity split in an original 22-red coloring. -/

namespace Green17Affine138
open Green17Prefix204 Green17Prefix138 Green17Tight139

theorem parity_from_refutation (proof : ∀ f : Nat → Bool, LocalModel f → False)
    (f : Nat → Bool) (m : Original278 f) (cap : count f 0 278≤22) :
    count (fun j => f (2*j)) 0 139=11 ∧ count (fun j => f (2*j+1)) 0 139=11 := by
  have each (p : Nat) (small : p<2) : 11≤count (fun j => f (2*j+p)) 0 139 := by
    let g := fun j => f (2*j+p)
    have h := Green17Orientation139.original_parity f m p small
    have hr : Free g 138 := fun a d dp lim => h.free a d dp (by omega)
    have hb : Hit g 138 := fun a d dp lim => h.hit a d dp (by omega)
    have lo := eleven_if_refuted proof g hr hb
    have js : count g 0 139=count g 0 138+count g 138 1 := count_join g 0 138 1
    change 11≤count g 0 139
    omega
  have even := each 0 (by decide)
  have odd := each 1 (by decide)
  simp only [Nat.add_zero] at even
  have j := parity_count f 139
  change count f 0 278=_ at j
  omega

#print axioms parity_from_refutation
end Green17Affine138
