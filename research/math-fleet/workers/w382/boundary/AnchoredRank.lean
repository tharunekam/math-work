import CommonSites

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.TruthColumns

/-- The available low sites and already selected high sites form a larger
progression-free test interval. Each fixed high point consumes capacity. -/
def anchoredWord (n banned known : Nat) :=
  append (available 45 banned) (known >>> n) n

theorem anchored_upper {s : Nat → Bool} (free : Free s 90) {cap : Nat → Nat}
    (oracle : Oracle 23 cap) (n cut banned known : Nat) (inside : n ≤ 45) (cutSmall : cut ≤ 23)
    (meets : n ≤ cut+23)
    (off : ∀ j, banned.testBit j = true → s j = false)
    (on : ∀ j, known.testBit j = true → s j = true) :
    count s 0 n + count known.testBit n (cut+23-n) ≤
      cap (block (anchoredWord n banned known) 0 cut) +
      cap (block (anchoredWord n banned known) cut 23) := by
  let t : Nat → Bool := fun j => if j < n then s j else known.testBit j
  have included (j : Nat) (h : t j = true) : s j = true := by
    by_cases early : j < n
    · simpa only [t,if_pos early] using h
    · exact on j (by simpa only [t,if_neg early] using h)
  have safe : Free t 90 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (included _ p0) (included _ p1) (included _ p2) (included _ p3)
  have supported (j : Nat) (h : t j = true) : (anchoredWord n banned known).testBit j = true := by
    rw [anchoredWord,append_get]
    by_cases early : j < n
    · rw [if_pos early]
      exact permitted (by omega) off (by simpa only [t,if_pos early] using h)
    · rw [if_neg early,PackedFree.shift_at]
      simpa only [show j-n+n=j by omega] using (show known.testBit j = true from (by simpa only [t,if_neg early] using h))
  have left := block_upper (word := anchoredWord n banned known) oracle safe
    (by omega : 0+cut ≤ 90) cutSmall (fun j _ _ hit => supported j hit)
  have right := block_upper (word := anchoredWord n banned known) oracle safe
    (by omega : cut+23 ≤ 90) (by decide : 23 ≤ 23) (fun j _ _ hit => supported j hit)
  have lo : count t 0 n = count s 0 n := by
    apply count_agree
    intro j _ hj
    simp only [t,if_pos (by omega : j < n)]
  have hi : count t n (cut+23-n) = count known.testBit n (cut+23-n) := by
    apply count_agree
    intro j hj _
    simp only [t,if_neg (by omega : ¬ j < n)]
  have atCut : count t 0 (cut+23) = count t 0 cut + count t cut 23 := count_append t 0 cut 23
  have atEnd := count_append t 0 n (cut+23-n)
  change count t 0 (n+(cut+23-n)) = count t 0 n + count t n (cut+23-n) at atEnd
  rw [show n+(cut+23-n)=cut+23 by omega,lo,hi] at atEnd
  omega

end Erdos142Interval90.CrossingMatrix
