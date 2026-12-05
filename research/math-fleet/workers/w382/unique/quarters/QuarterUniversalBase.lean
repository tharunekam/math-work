import PackingCheck

namespace Erdos142Interval90.UniversalQuarters

open FourTermInterval FourTermInterval.Packing

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def Bound (yes no : List Nat) : Prop :=
  ∀ (s : Nat → Bool), Free s 22 → (∀ i ∈ yes, s i = true) →
    (∀ i ∈ no, i < 22 ∧ s i = false) → count s 0 22 ≤ 13

theorem packed {yes no : List Nat} (t : Certificate)
    (ok : check 22 13 t yes no = true) : Bound yes no :=
  fun _ h hy hn => sound h t yes no hy hn ok

theorem splitBound {yes no : List Nat} (i : Nat) (small : i < 22)
    (on : Bound (i::yes) no) (off : Bound yes (i::no)) : Bound yes no := by
  intro s free hy hn
  cases selected : s i with
  | true => exact on s free (by simpa [selected] using hy) hn
  | false => exact off s free hy (by simpa [selected, small] using hn)

end Erdos142Interval90.UniversalQuarters
