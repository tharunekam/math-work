import SparsePilot10
import SparsePilot01
import SparsePilot11
import SparsePilot00

/-! The four seven-rung seeds cannot extend to a valid cubic incidence
structure with binary distant-incidence products.
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search

theorem replay_seven {R : Inc} (h : ValidInc 35 R)
    (binary : ∀ (s : Bool) (x z : Fin 35), (Balance.P (side R s) x z).card ≤ 1)
    (a b : Bool)
    (edges : ∀ i j, Step i j → Adj R (tag a b i) (tag a b j))
    (cross : ∀ (i j : Site), i.1.val + 2 = j.1.val →
      (i.2 = 0 ∧ j.2 = 4 ∨ i.2 = 4 ∧ j.2 = 0) → Far R (tag a b i) (tag a b j)) :
    False := by
  have q := seed_ok h binary a b edges cross
  cases a <;> cases b
  · exact reject00 q
  · exact reject01 q
  · exact reject10 q
  · exact reject11 q

end Cage70.Strip
#print axioms Cage70.Strip.replay_seven
