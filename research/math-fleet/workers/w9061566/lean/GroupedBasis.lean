import Coarsen
import PadDigits
import BasisWidth

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

theorem groupedBasisBound {b W M : Nat} (hb : 0 < b) (hw : 0 < W)
    (p : Program) (good : valid b p) (start n : Nat) (len : layers p + 1 = n)
    (A : Nat → Prop) (lo : Nat)
    (basis : ∀ s, lo ≤ s → ∃ x y, A x ∧ A y ∧ x + y = s)
    (complete : ∀ x, x < b^n → A x → runs b W p start x)
    (cap : Bounded (runs b W p start) M)
    (k q extra : Nat) (hk : 0 < k) (total : n+extra = k*(q+1))
    : b^n-lo ≤ (W^q)^2*((2*b^k-1)^M.log2*M) := by
  obtain ⟨p',lh,gh,rh⟩ := padMany hb hw p good extra
  have length' : layers p'+1 = k*(q+1) := calc
    layers p'+1 = (layers p+extra)+1 := congrArg (·+1) lh
    _ = (layers p+1)+extra := Nat.add_right_comm _ _ _
    _ = n+extra := congrArg (·+extra) len
    _ = _ := total
  obtain ⟨z,lz,gz,rz⟩ := coarsen (W := W) hb hk q p' gh length'
  have runs_eq (x : Nat) := (rz start x).trans (rh start x)
  have cap' : Bounded (runs (b^k) W z start) M := by
    intro count s f g h inj
    apply cap count s f g _ inj
    intro i hi
    obtain ⟨ha,hb',he⟩ := h i hi
    exact ⟨(runs_eq _).mp ha, (runs_eq _).mp hb', he⟩
  have upper := basisWidth (Nat.pow_pos hb) A lo (b^n) basis z gz start
    (fun x hx ha => (runs_eq x).mpr (complete x hx ha)) cap'
  simpa only [lz] using upper

#print axioms groupedBasisBound
end Erdos28.DigitProgram
