import SevenSmall00
import SevenSmall01
import SevenSmall02
import SevenSmall03
import SevenSmall04
import SevenSmall05
import SevenSmall06
import SevenSmall07
import SevenSmall08
import SevenSmall09
import SevenSmall10
import SevenSmall11
import SevenSmall12
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Small
open A154258.SeparatedProgressions A154258.ShiftDifference
private theorem block (b : Fin 13) (a : Fin 7) (j : Fin 46) : Entry (7*b.val+a.val) j.val := by
  fin_cases b
  · exact block_0 a j
  · exact block_1 a j
  · exact block_2 a j
  · exact block_3 a j
  · exact block_4 a j
  · exact block_5 a j
  · exact block_6 a j
  · exact block_7 a j
  · exact block_8 a j
  · exact block_9 a j
  · exact block_10 a j
  · exact block_11 a j
  · exact block_12 a j

private theorem entries {s t : ℕ} (row : InRect 45 s t) :
    Present (shift s t) ∧ shift s t∈band (shift s t/30000000) ∧ StartOK (shift s t) := by
  obtain ⟨⟨si,ti,par⟩,sb,tb⟩ := row
  have v := block ⟨s/7,by omega⟩ ⟨s%7,by omega⟩ ⟨t,by omega⟩
  change Entry (7*(s/7)+s%7) t at v
  rw [show 7*(s/7)+s%7=s by omega] at v
  have pp := par.imp Nat.odd_iff.mp Nat.odd_iff.mp
  simpa only [shift,Nat.fastFib_eq] using v si ti (by simpa only [Nat.fastFib_eq] using pp)

theorem no_seven_through_thirty_million {x d : ℕ} (pos : 0<d) (bound : d≤30000000)
    (allRows : ∀ h : Fin 7, Off (x+h.val*d)) : False := by
  have rect := seven_in_rectangle (K:=45) (B:=180000000) pos (by decide)
    (by rw [←Nat.fastFib_eq]; decide +kernel) (by omega) allRows
  have r (h : Fin 7) : Present (x+h.val*d) ∧ x+h.val*d∈band ((x+h.val*d)/30000000) ∧
      StartOK (x+h.val*d) := by
    obtain ⟨s,t,row,eq⟩ := rect h
    exact eq ▸ entries row
  have a : StartOK x := by simpa using (r 0).2.2
  have b : x+d∈band ((x+d)/30000000) := by simpa using (r 1).2.1
  have side : (x+d)/30000000=x/30000000 ∨ (x+d)/30000000=x/30000000+1 := by omega
  have stop : Reject x (x+d) := by
    rcases side with h|h
    · rw [h] at b
      exact a.1 _ b
    · rw [h] at b
      exact a.2 _ b
  have bad := stop (by omega) (by omega)
  rw [show x+d-x=d by omega] at bad
  exact bad ⟨(r 2).1,(r 3).1,(r 4).1,(r 5).1,(r 6).1⟩

#print axioms no_seven_through_thirty_million
end A154258.MaximumCommonPrime.Small
