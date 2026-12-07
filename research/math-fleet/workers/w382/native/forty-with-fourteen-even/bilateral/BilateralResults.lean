import BilateralPage00
import BilateralPage01
import BilateralPage02
import BilateralPage03
import BilateralPage04
import BilateralPage05
import BilateralPage06
import BilateralPage07
import BilateralPage08
import BilateralPage09
import BilateralPage10
import BilateralPage11

namespace Erdos142Interval90.Bilateral
open FourTermInterval Erdos142Interval90.FourteenPrefixes Erdos142Interval90.PhysicalDecision

theorem classified {s : Nat → Bool} (free : Free s 90)
    (left : count (evens s) 0 23 = 14) (right : count (evens (reflect s)) 0 23 = 14) : Result s winners := by
  have membership := covered free left
  have other := covered (reflected_free free) right
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with h | h | h | h | h | h | h | h | h | h | h | h
  · exact left0 free h other
  · exact left1 free h other
  · exact left2 free h other
  · exact left3 free h other
  · exact left4 free h other
  · exact left5 free h other
  · exact left6 free h other
  · exact left7 free h other
  · exact left8 free h other
  · exact left9 free h other
  · exact left10 free h other
  · exact left11 free h other

theorem sharp_bound {s : Nat → Bool} (free : Free s 90)
    (left : count (evens s) 0 23 = 14) (right : count (evens (reflect s)) 0 23 = 14) : count s 0 90 ≤ 38 := by
  rcases classified free left right with below | ⟨w,member,sub⟩
  · omega
  · have size := (realizes member).2.2.1
    have le := count_mono (s := s) (t := w.testBit) 0 90 (fun i _ hi hit => sub i (by omega) hit)
    omega

theorem attaining_boards {s : Nat → Bool} (free : Free s 90)
    (left : count (evens s) 0 23 = 14) (right : count (evens (reflect s)) 0 23 = 14)
    (size : count s 0 90 = 38) : ∃ w ∈ winners, ∀ i, i < 90 → s i = w.testBit i := by
  rcases classified free left right with below | ⟨w,member,sub⟩
  · omega
  · refine ⟨w,member,?_⟩
    have same := size.trans (realizes member).2.2.1.symm
    exact fun i hi => eq_on_of_count 0 90 (fun j _ bound hit => sub j (by omega) hit) same i (by omega) (by omega)

end Erdos142Interval90.Bilateral
