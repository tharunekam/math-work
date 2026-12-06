import TwoEndedTileScore
import ProjectedBound

namespace Erdos142Interval90.Boundary.Front21
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue

def Closed (key : Nat) : Prop := ∀ {s : Nat → Bool}, Free s 90 →
  count s 0 45 = 21 → mask s 0 12 = key → count s 0 90 ≤ 40

theorem close {key need banned : Nat} {score : Nat → Nat → Nat → Nat} {accept : Nat → Bool}
    (bounded : ValidScore 45 score) (rows : Nat → List (ForwardCapped.Rule 45))
    (small : key < 4096) (balance : count key.testBit 0 12 + need = 21)
    (blocked : PrefixCatalogue.bans rows key 12 = banned)
    (checked : classify score accept rows 33 12 key banned key need = true)
    (geometric : ∀ {s : Nat → Bool}, Free s 90 → count s 0 45 = 21 →
      accept (mask s 0 45) = true → count s 0 90 ≤ 40) : Closed key := by
  intro s free size origin
  have half : Free s 45 := by
    intro a d positive inside h0 h1 h2 h3
    exact free a d positive (by omega) h0 h1 h2 h3
  apply geometric free size
  apply accept_prefix (needed := need) (remaining := 33) (accept := accept)
    bounded rows (by decide) small balance ?_ half origin size
  rw [blocked]
  exact checked

end Erdos142Interval90.Boundary.Front21
