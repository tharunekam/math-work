import PackedFree

namespace Erdos142Interval90.CentralCompatibility
open FourTermInterval FourTermInterval.Extrema

/-- A physical free board with exactly the specified right half. -/
def Realizes (word : Nat) : Prop :=
  ∃ s : Nat → Bool, Free s 90 ∧ count s 0 45 = 20 ∧ mask s 45 45 = word

def sample (word left : Nat) : Bool :=
  let board := left + 2^45 * word
  PackedFree.check 90 board && decide (count board.testBit 0 45 = 20 ∧ mask board.testBit 45 45 = word)

theorem sample_sound {word left : Nat} (checked : sample word left = true) : Realizes word := by
  let board := left + 2^45 * word
  change (PackedFree.check 90 board && decide (count board.testBit 0 45 = 20 ∧ mask board.testBit 45 45 = word)) = true at checked
  have both := Bool.and_eq_true_iff.mp checked
  have sizes := of_decide_eq_true both.2
  exact ⟨board.testBit, PackedFree.sound 90 board both.1, sizes.1, sizes.2⟩

def Page (width : Nat) (exceptions : List Nat) (start stop : Nat) : Prop :=
  ∀ w, start ≤ w → w < stop → PackedFree.check width w = true → w ∉ exceptions → Realizes w

def probe (width : Nat) (exceptions : List Nat) (w left : Nat) :=
  !(PackedFree.check width w) || decide (w ∈ exceptions) || sample w left

theorem of_page {width a n : Nat} {exceptions : List Nat} (pick : Nat → Nat)
    (checked : (List.range n).all (fun i => probe width exceptions (a+i) (pick i)) = true) :
    Page width exceptions a (a+n) := by
  intro w lo hi legal outside
  have check := List.all_eq_true.mp checked (w-a) (List.mem_range.mpr (by omega))
  have same : a+(w-a)=w := by omega
  rw [same] at check
  have possible : sample w (pick (w-a)) = true := by
    simpa [probe,legal,outside] using check
  exact sample_sound possible

theorem Page.join {width a b c : Nat} {exceptions : List Nat}
    (left : Page width exceptions a b) (right : Page width exceptions b c) :
    Page width exceptions a c := by
  intro w lo hi legal outside
  by_cases early : w < b
  · exact left w lo early legal outside
  · exact right w (by omega) hi legal outside

end Erdos142Interval90.CentralCompatibility
