import Rule30Gap16Spacetime
import Rule30Gap16Singleton

/-! The exact first period-16 obstruction and its permanent 32-tick cycle
in the singleton spacetime. Proposition 1 of fractastical/morpholib already
reported diagonal 87,867 and lock tick 117,324 by finite computation.
Quint and Gemini also treated the conditional gate in R30-20261109-a7e128. -/

namespace W51.Gap16Result

open W51.Gap16Packed W51.Gap16Packed.Spacetime

/-- Among all finite western windows of the physical singleton, precisely
those ending before diagonal 87,867 ever return after sixteen updates. -/
theorem first_escape (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x = xor (s t (x-1)) (s t x || s t (x+1))) (r : Nat) :
    (∃ t, ∀ j≤r, s t ((j:Int)-(t:Int))=s (t+16) ((j:Int)-((t+16:Nat):Int))) ↔ r<87867 :=
  physical_cutoff s start update 16 87867 117324 (by decide) W51.Gap16Packed.Chain.sixteen r

private theorem permanent_words (t : Nat) (late : 117324≤t) :
    (∀ (j : Nat), j≤87867 → ((rows t).testBit j=(rows (t+16)).testBit j ↔ j<87867)) ∧
    (∀ (j : Nat), j≤87867 → (rows t).testBit j=(rows (t+32)).testBit j) := by
  have faithful := agrees_with_rows 87867 rows rfl (fun _ => rfl)
  obtain ⟨low,twice,_⟩ := windows 16 87867 117324 W51.Gap16Packed.Chain.sixteen
  have small (j : Nat) (hj : j<87867) : (rows t).testBit j=(rows (t+16)).testBit j := by
    have initial (k : Nat) (hk : k≤j) :
        (rows 117324).testBit k=(rows (117324+16)).testBit k :=
      (faithful _ k (by omega)).symm.trans ((low k (by omega)).trans (faithful _ k (by omega)))
    have moved := low_bits_later rows rfl (fun _ => rfl) j 117324 (117324+16)
      (t-117324) initial j (Nat.le_refl _)
    simpa only [show 117324+(t-117324)=t by omega,
      show 117324+16+(t-117324)=t+16 by omega] using moved
  constructor
  · intro j hj
    refine ⟨?_,small j⟩
    intro same
    by_cases earlier : j<87867
    · exact earlier
    · have allAt (k : Nat) (hk : k≤87867) : (rows t).testBit k=(rows (t+16)).testBit k := by
        by_cases before : k<87867
        · exact small k before
        · simpa only [show k=j by omega] using same
      have failed := (exact_word_cutoff 16 87867 117324 (by decide) W51.Gap16Packed.Chain.sixteen
        rows rfl (fun _ => rfl) 87867).mp ⟨t,allAt⟩
      omega
  · have initial (k : Nat) (hk : k≤87867) :
        (rows 117324).testBit k=(rows (117324+32)).testBit k :=
      (faithful _ k hk).symm.trans ((twice k hk).trans (faithful _ k hk))
    have moved := low_bits_later rows rfl (fun _ => rfl) 87867 117324 (117324+32)
      (t-117324) initial
    simpa only [show 117324+(t-117324)=t by omega,
      show 117324+32+(t-117324)=t+32 by omega] using moved

/-- From time 117,324 onward every lower diagonal repeats after sixteen
ticks, the final diagonal flips, and the complete window repeats after 32. -/
theorem permanent_cycle (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0))
    (update : ∀ t x, s (t+1) x = xor (s t (x-1)) (s t x || s t (x+1)))
    (t : Nat) (late : 117324≤t) :
    (∀ (j : Nat), j≤87867 → (s t ((j:Int)-(t:Int))=s (t+16) ((j:Int)-((t+16:Nat):Int)) ↔ j<87867)) ∧
    (∀ (j : Nat), j≤87867 → s t ((j:Int)-(t:Int))=s (t+32) ((j:Int)-((t+32:Nat):Int))) := by
  simpa only [physical s start update] using permanent_words t late

#print axioms first_escape
#print axioms permanent_cycle
end W51.Gap16Result
