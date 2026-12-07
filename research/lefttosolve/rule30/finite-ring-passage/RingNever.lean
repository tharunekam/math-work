prelude
import RingWhiteHits

namespace Rule30RingCount

theorem forever_white_count (n:Nat) (np:0<n) :
    countWords n (fun w=>indicator (∀t:Nat,ringRow w t 0=false))=
      if n%2=0 then 2 else 1 := by
  have eq:=congr_words n (fun w=>indicator (∀t:Nat,ringRow w t 0=false))
    (fun w=>indicator (white (n+1) w)) (by
      intro w len
      apply congrArg indicator
      apply propext
      constructor
      · exact fun hs t _=>hs t
      · intro hs t
        by_cases even:n%2=0
        · have init:=((tail_even n (n+1) even np (by omega) w len).mp hs)
          have all_:=((tail_even n (t+n+1) even np (by omega) w len).mpr init)
          exact all_ t (by omega)
        · have vac:=(tail_odd n (n+1) (by omega) (by omega) w len).mp hs
          rw [vac];exact white_vac n (t+1) t (by omega))
  rw [eq,white_after_wrap n (n+1) np (by omega)]

theorem forever_black_count (n:Nat) (np:0<n) :
    countWords n (fun w=>indicator (∀t:Nat,ringRow w t 0=true))=indicator (n%2=0) := by
  have eq:=congr_words n (fun w=>indicator (∀t:Nat,ringRow w t 0=true))
    (fun w=>indicator (allBlack (n+1) w)) (by
      intro w len
      apply congrArg indicator
      apply propext
      constructor
      · exact fun hs t _=>hs t
      · intro hs t
        have info:=(black_tail w (n+1) (by omega) (by omega)).mp hs
        have all_:=(black_tail w (t+n+1) (by omega) (by omega)).mpr info
        exact all_ t (by omega))
  rw [eq,black_after_wrap n (n+1) np (by omega)]

end Rule30RingCount
#print axioms Rule30RingCount.forever_white_count
#print axioms Rule30RingCount.forever_black_count
