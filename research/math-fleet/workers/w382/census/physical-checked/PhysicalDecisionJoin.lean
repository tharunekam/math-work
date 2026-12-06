import PhysicalDecisionCore

namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema

theorem split_checked {w off j target : Nat} {no yes : Certificate} (inside : j < 90)
    (skipped : no.check intervalCaps target w (off ||| 2^j) = true)
    (included : yes.check intervalCaps target (w ||| 2^j) off = true) :
    (Certificate.split j no yes).check intervalCaps target w off = true := by
  simp only [Certificate.check,inside,decide_true,skipped,included,Bool.and_self]

def Safe (w b : Nat) := ∀ {s : Nat → Bool}, Free s 90 → mask s 0 45 = w → count s 45 45 ≤ b
def Accurate (rows : List (Nat × Nat)) := ∀ r ∈ rows, Safe r.1 r.2

theorem empty : Accurate [] := by intro _ h; exact False.elim (List.not_mem_nil h)

theorem cons {w b : Nat} {rows : List (Nat × Nat)} (head : Safe w b) (tail : Accurate rows) :
    Accurate ((w,b)::rows) := by
  intro r h
  rcases List.mem_cons.mp h with eq | mem
  · subst r; exact head
  · exact tail _ mem

theorem append {left right : List (Nat × Nat)} (a : Accurate left) (b : Accurate right) :
    Accurate (left++right) := by
  intro r h
  rcases List.mem_append.mp h with l | r'
  · exact a _ l
  · exact b _ r'
end Erdos142Interval90.PhysicalDecision.Checked
