import E128Session82f0.Compact.Tree
import E128Session82f0.Compact.Domain

/- Session sess-20261211-2255-82f0. Shared support for an ordinary explicit
modular certificate. Original donor/certificate credit remains with
W9061604/W160/W17/@AmfixXx/@sanchan. This source introduces no new hypothesis
or proof oracle. Source generation and exact kernel checks are separate. -/

set_option autoImplicit false

namespace E128Session82f0.FullExplicit

open E128Session82f0.Compact

universe u

def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i

def maskNormal (mask : ℕ) : IVec := fun i => if mask.testBit i.val then 1 else 0

/-- A literal cache is used only after both of its finite fields have been
proved equal to the exact signed append chain. -/
theorem system_ext {r : ℕ} (s t : LinearSystem r)
    (hrow : ∀ i j, s.row i j = t.row i j)
    (hbeta : ∀ i, s.beta i = t.beta i) : s = t := by
  cases s with
  | mk sr sb =>
      cases t with
      | mk tr tb =>
          have hr : sr = tr := funext fun i => funext fun j => hrow i j
          have hb : sb = tb := funext fun i => hbeta i
          cases hr
          cases hb
          rfl

end E128Session82f0.FullExplicit
