import E128Session46fb.D2Node5Common
import E128Session46fb.D2Node5Leaf0000
import E128Session46fb.D2Node5Leaf0001

/- Generated exact D2 semantic candidate; not yet Lean checked.
Session sess-20261214-0605-46fb. Original method W9061604/W160/W17;
Compact semantics session82f0, dimension14 session1a4f.
Every signed seed premise remains explicit. -/
set_option autoImplicit false

namespace E128Session46fb.D2Node5Group0000

open E128Session1a4f.Compact
open E128Session46fb.D2Node5Common

theorem node00000 : ∀ w : W, (∀ i, 0 ≤ w i) →
    E128Session46fb.D2Node5Common.seedSystem.Holds w → Good E128Session46fb.D2Domain.graph w :=
  E128Session46fb.D2Assemble.split_sound
    E128Session46fb.D2Node5Common.seedSystem (tab [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1]) 20
    E128Session46fb.D2Domain.graph
    E128Session46fb.D2Node5Leaf0000.sound E128Session46fb.D2Node5Leaf0001.sound

end E128Session46fb.D2Node5Group0000
