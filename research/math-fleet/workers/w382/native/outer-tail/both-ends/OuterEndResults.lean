import OuterEndPage00
import OuterEndPage01
import OuterEndPage02
import OuterEndPage03
import OuterEndPage04
import OuterEndPage05
import OuterEndPage06
import OuterEndPage07
import OuterEndPage08
import OuterEndPage09
import OuterEndPage10
import OuterEndPage11

namespace FourTermInterval.OuterTwenty.Contiguous
open FourTermInterval.Extrema Erdos142Interval90.PhysicalDecision

theorem classified {s : Nat → Bool} (free : Free s 90)
    (left : 14 ≤ count s 0 23) (right : 14 ≤ count s 67 23) : Result s winners := by
  obtain ⟨membership,other⟩ := ends_in_catalogue free left right
  simp only [fourteen, List.mem_cons, List.not_mem_nil, or_false] at membership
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
    (left : 14 ≤ count s 0 23) (right : 14 ≤ count s 67 23) : count s 0 90 ≤ 40 := by
  rcases classified free left right with below | ⟨w,member,sub⟩
  · omega
  · have size := (realizes member).2.2.1
    have le := count_mono (s := s) (t := w.testBit) 0 90 (fun i _ hi hit => sub i (by omega) hit)
    omega

theorem attaining_boards {s : Nat → Bool} (free : Free s 90)
    (left : 14 ≤ count s 0 23) (right : 14 ≤ count s 67 23)
    (size : count s 0 90 = 40) : ∃ w ∈ winners, ∀ i, i < 90 → s i = w.testBit i := by
  rcases classified free left right with below | ⟨w,member,sub⟩
  · omega
  · refine ⟨w,member,?_⟩
    have same := size.trans (realizes member).2.2.1.symm
    exact fun i hi => eq_on_of_count 0 90 (fun j _ bound hit => sub j (by omega) hit) same i (by omega) (by omega)

end FourTermInterval.OuterTwenty.Contiguous
