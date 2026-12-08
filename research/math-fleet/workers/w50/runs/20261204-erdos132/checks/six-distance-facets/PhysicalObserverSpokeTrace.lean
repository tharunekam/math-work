import PhysicalObserverRowCore
import PhysicalObserverCramerSoundness

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (brackets stride)

def appendColors (color : Nat → Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, word, fresh => (word,fresh)
  | n+1, i, word, fresh =>
    let c:=color i
    appendColors color n (i+1) (pack word c i) (if c=5 then fresh+1 else fresh)

/-- A real observer passing a seed's individual spoke tests, with all
diameter spokes taking one actual squared length, reaches the original
word in the certified table. -/
theorem complete_trace (F : Frame) (S : Seed) (ds : List Box) (allowed : List Nat)
    (color : Nat → Nat) (R : ℝ) (n i w nf : Nat) (di : Box)
    (grade : traceRows F S ds allowed n i w nf di=true)
    (can : ∀ j, i≤j → j<i+n → color j ∈ options F S ds j)
    (measured : ∀ j, i≤j → j<i+n → color j=5 → Rep stride (ds.getD j zero) R)
    (inD : Rep stride di R)
    (mode : S.common=decide (3≤(appendColors color n i w nf).2)) :
    (appendColors color n i w nf).1 ∈ allowed := by
  induction n generalizing i w nf di with
  | zero =>
    change (if S.common == decide (3≤nf) then decide (w∈allowed) else true)=true at grade
    change S.common=decide (3≤nf) at mode
    simpa only [mode,beq_self_eq_true,if_true,decide_eq_true_eq] using grade
  | succ n ih =>
    have next:=List.all_eq_true.mp grade (color i) (can i le_rfl (by omega))
    have rest (j : Nat) (l : i+1≤j) (u : j<i+1+n) :
        color j∈options F S ds j := can j (by omega) (by omega)
    have radial (j : Nat) (l : i+1≤j) (u : j<i+1+n) (f : color j=5) :
        Rep stride (ds.getD j zero) R := measured j (by omega) (by omega) f
    by_cases f : color i=5
    · have actual:=measured i le_rfl (by omega) f
      have overlap:=disjoint_false inD actual
      have step : traceRows F S ds allowed n (i+1) (pack w 5 i) (nf+1)
           (brackets di (ds.getD i zero))=true := by simpa [f,overlap] using next
      have ms : S.common=decide (3≤(appendColors color n (i+1) (pack w 5 i) (nf+1)).2) := by
        simpa [appendColors,f] using mode
      simpa only [appendColors,f,if_true] using ih (i+1) (pack w 5 i) (nf+1)
        (brackets di (ds.getD i zero)) step rest radial (ObserverInterval.brackets_rep inD actual) ms
    · have step : traceRows F S ds allowed n (i+1) (pack w (color i) i) nf di=true := by
        simpa [f] using next
      have ms : S.common=decide (3≤(appendColors color n (i+1) (pack w (color i) i) nf).2) := by
        simpa only [appendColors,if_neg f] using mode
      simpa only [appendColors,if_neg f] using ih (i+1) (pack w (color i) i) nf di step rest radial inD ms

theorem options_of_metric {F : Frame} {S : Seed} {ds : List Box} {i c : Nat} {x : ℝ}
    (bound : c<6) (same : fixed S i c=true) (sampled : Rep stride (ds.getD i zero) x)
    (hue : Rep stride (radius F c) x) : c∈options F S ds i := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr bound,by simp only [same,disjoint_false sampled hue,Bool.not_false,Bool.true_and]⟩

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.complete_trace
#print axioms Erdos132.ObserverPatterns.options_of_metric
