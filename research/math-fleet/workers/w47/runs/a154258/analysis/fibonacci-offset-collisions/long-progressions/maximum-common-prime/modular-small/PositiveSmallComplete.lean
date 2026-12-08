import PositiveMaskSound
import PositiveRectangle
import PositiveSmall00
import PositiveSmall01
import PositiveSmall02
import PositiveSmall03
import PositiveSmall04
import PositiveSmall05
import PositiveSmall06
import PositiveSmall07
import PositiveSmall08
import PositiveSmall09
import PositiveSmall10
import PositiveSmall11
import PositiveSmall12
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime.Positive
open A154258.SeparatedProgressions A154258.ShiftDifference
private theorem block (b : Fin 13) (a : Fin 7) (j : Fin 46) : entryB (7*b.val+a.val) j.val=true := by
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

private theorem table_fib : ∀ k : Fin 91, tableFib k.val = Nat.fastFib k.val := by
  decide +kernel

private theorem entries {s t : ℕ} (row : 2≤s ∧ 2≤t ∧ s≤90 ∧ t≤45) :
    physical (shift s t) = true := by
  obtain ⟨si,ti,sb,tb⟩ := row
  have v := block ⟨s/7,by omega⟩ ⟨s%7,by omega⟩ ⟨t,by omega⟩
  change entryB (7*(s/7)+s%7) t=true at v
  rw [show 7*(s/7)+s%7=s by omega] at v
  have fs : tableFib s=Nat.fib s := (table_fib ⟨s,by omega⟩).trans (Nat.fastFib_eq s)
  have ft : tableFib t=Nat.fib t := (table_fib ⟨t,by omega⟩).trans (Nat.fastFib_eq t)
  simpa only [entryB,si,ti,decide_true,Bool.and_self,if_true,fs,ft,shift] using v

theorem no_seven_through_thirty_million {x d : ℕ} (pos : 0<d) (bound : d≤30000000)
    (allRows : ∀ h : Fin 7, PositiveOff (x+h.val*d)) : False := by
  have rect := unfiltered_rectangle (K:=45) (B:=180000000) pos (by decide)
    (by rw [←Nat.fastFib_eq]; decide +kernel) (by omega) allRows
  apply no_physical_seven pos bound
  intro h
  obtain ⟨s,t,row,eq⟩ := rect h
  exact eq ▸ entries row

#print axioms no_seven_through_thirty_million
end A154258.MaximumCommonPrime.Positive
