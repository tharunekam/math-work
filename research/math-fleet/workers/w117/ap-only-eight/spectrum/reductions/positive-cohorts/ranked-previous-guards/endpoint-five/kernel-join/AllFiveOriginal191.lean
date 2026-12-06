import FiveRed191
import W117ExactFive191Leaf21603Original
import W117ExactFive191Leaf21604Original
import W117ExactFive191Leaf21605Original
import W117ExactFive191Leaf21606Original
import W117ExactFive191Leaf21607Original
import W117ExactFive191Leaf21608Original
import W117ExactFive191Leaf21609Original
import W117ExactFive191Leaf21610Original
import W117ExactFive191Leaf21611Original
import W117ExactFive191Leaf21612Original
import W117ExactFive191Leaf21613Original
import W117ExactFive191Leaf21614Original
import W117ExactFive191Leaf21615Original
import W117ExactFive191Leaf21616Original
import W117ExactFive191Leaf21617Original
import W117ExactFive191Leaf21618Original
import W117ExactFive191Leaf21619Original
import W117ExactFive191Leaf21620Original
import W117ExactFive191Leaf21621Original
import W117ExactFive191Leaf21622Original
import W117ExactFive191Leaf21623Original
import W117ExactFive191Leaf21624Original
import W117ExactFive191Leaf21625Original
import W117ExactFive191Leaf21626Original
import W117ExactFive191Leaf21627Original
import W117ExactFive191Leaf21628Original
import W117ExactFive191Leaf21629Original
import W117ExactFive191Leaf21630Original
import W117ExactFive191Leaf21631Original
import W117ExactFive191Leaf21632Original
import W117ExactFive191Leaf21633Original
import W117ExactFive191Leaf21634Original
import W117ExactFive191Leaf21635Original
import W117ExactFive191Leaf21636Original
import W117ExactFive191Leaf21637Original
import W117ExactFive191Leaf21638Original
import W117ExactFive191Leaf21639Original
import W117ExactFive191Leaf21640Original
import W117ExactFive191Leaf21641Original
import W117ExactFive191Leaf21642Original
import W117ExactFive191Leaf21643Original
import W117ExactFive191Leaf21644Original
import W117ExactFive191Leaf21645Original
import W117ExactFive191Leaf21646Original
import W117ExactFive191Leaf21647Original
import W117ExactFive191Leaf21648Original
import W117ExactFive191Leaf21649Original
import W117ExactFive191Leaf21650Original
import W117ExactFive191Leaf21651Original
import W117ExactFive191Leaf21652Original
import W117ExactFive191Leaf21653Original
import W117ExactFive191Leaf21654Original
import W117ExactFive191Leaf21655Original
import W117ExactFive191Leaf21656Original
import W117ExactFive191Leaf21657Original
import W117ExactFive191Leaf21658Original
import W117ExactFive191Leaf21659Original
import W117ExactFive191Leaf21660Original
import W117ExactFive191Leaf21661Original
import W117ExactFive191Leaf21662Original
import W117ExactFive191Leaf21663Original
import W117ExactFive191Leaf21664Original
import W117ExactFive191Leaf21665Original
import W117ExactFive191Leaf21666Original
import W117ExactFive191Leaf21667Original
import W117ExactFive191Leaf21668Original
import W117ExactFive191Leaf21669Original
import W117ExactFive191Leaf21670Original
import W117ExactFive191Leaf21671Original
import W117ExactFive191Leaf21672Original
import W117ExactFive191Leaf21673Original
import W117ExactFive191Leaf21674Original
import W117ExactFive191Leaf21675Original
import W117ExactFive191Leaf21676Original
import W117ExactFive191Leaf21677Original
import W117ExactFive191Leaf21678Original
import W117ExactFive191Leaf21679Original
import W117ExactFive191Leaf21680Original
import W117ExactFive191Leaf21681Original
import W117ExactFive191Leaf21682Original
import W117ExactFive191Leaf21683Original
import W117ExactFive191Leaf21684Original
import W117ExactFive191Leaf21685Original
import W117ExactFive191Leaf21686Original
import W117ExactFive191Leaf21687Original
import W117ExactFive191Leaf21688Original
import W117ExactFive191Leaf21689Original
import W117ExactFive191Leaf21690Original

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace W117Five191
open Green17Bridge

theorem guardModels (f : Nat → Bool) (c : CNF.Clause Nat) (reds blues : List Nat)
    (rcheck : reds.all (fun i => decide ((i, false) ∈ c)) = true)
    (bcheck : blues.all (fun i => decide ((i, true) ∈ c)) = true)
    (excludes : (∀ i ∈ reds, f i = true) → (∀ i ∈ blues, f i = false) → False) :
    c.eval f = true := by
  by_contra no
  apply excludes
  · intro i hi
    cases h : f i with
    | true => rfl
    | false =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, false), of_decide_eq_true (List.all_eq_true.mp rcheck i hi), by simp [h]⟩
  · intro i hi
    cases h : f i with
    | false => rfl
    | true =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, true), of_decide_eq_true (List.all_eq_true.mp bcheck i hi), by simp [h]⟩

theorem globalFive (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (reds : ∀ i ∈ ([261,248,229,165,190] : List Nat), f i = true) : False := by
  apply fiveRed f hf _ reds
  intro c hc
  simp only [certifiedRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guardModels f _ W117ExactGuardFive191Leaf21603.reds W117ExactGuardFive191Leaf21603.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21603.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21604.reds W117ExactGuardFive191Leaf21604.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21604.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21605.reds W117ExactGuardFive191Leaf21605.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21605.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21606.reds W117ExactGuardFive191Leaf21606.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21606.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21607.reds W117ExactGuardFive191Leaf21607.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21607.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21608.reds W117ExactGuardFive191Leaf21608.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21608.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21609.reds W117ExactGuardFive191Leaf21609.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21609.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21610.reds W117ExactGuardFive191Leaf21610.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21610.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21611.reds W117ExactGuardFive191Leaf21611.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21611.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21612.reds W117ExactGuardFive191Leaf21612.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21612.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21613.reds W117ExactGuardFive191Leaf21613.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21613.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21614.reds W117ExactGuardFive191Leaf21614.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21614.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21615.reds W117ExactGuardFive191Leaf21615.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21615.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21616.reds W117ExactGuardFive191Leaf21616.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21616.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21617.reds W117ExactGuardFive191Leaf21617.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21617.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21618.reds W117ExactGuardFive191Leaf21618.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21618.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21619.reds W117ExactGuardFive191Leaf21619.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21619.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21620.reds W117ExactGuardFive191Leaf21620.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21620.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21621.reds W117ExactGuardFive191Leaf21621.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21621.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21622.reds W117ExactGuardFive191Leaf21622.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21622.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21623.reds W117ExactGuardFive191Leaf21623.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21623.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21624.reds W117ExactGuardFive191Leaf21624.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21624.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21625.reds W117ExactGuardFive191Leaf21625.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21625.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21626.reds W117ExactGuardFive191Leaf21626.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21626.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21627.reds W117ExactGuardFive191Leaf21627.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21627.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21628.reds W117ExactGuardFive191Leaf21628.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21628.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21629.reds W117ExactGuardFive191Leaf21629.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21629.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21630.reds W117ExactGuardFive191Leaf21630.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21630.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21631.reds W117ExactGuardFive191Leaf21631.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21631.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21632.reds W117ExactGuardFive191Leaf21632.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21632.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21633.reds W117ExactGuardFive191Leaf21633.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21633.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21634.reds W117ExactGuardFive191Leaf21634.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21634.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21635.reds W117ExactGuardFive191Leaf21635.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21635.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21636.reds W117ExactGuardFive191Leaf21636.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21636.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21637.reds W117ExactGuardFive191Leaf21637.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21637.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21638.reds W117ExactGuardFive191Leaf21638.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21638.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21639.reds W117ExactGuardFive191Leaf21639.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21639.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21640.reds W117ExactGuardFive191Leaf21640.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21640.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21641.reds W117ExactGuardFive191Leaf21641.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21641.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21642.reds W117ExactGuardFive191Leaf21642.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21642.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21643.reds W117ExactGuardFive191Leaf21643.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21643.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21644.reds W117ExactGuardFive191Leaf21644.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21644.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21645.reds W117ExactGuardFive191Leaf21645.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21645.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21646.reds W117ExactGuardFive191Leaf21646.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21646.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21647.reds W117ExactGuardFive191Leaf21647.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21647.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21648.reds W117ExactGuardFive191Leaf21648.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21648.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21649.reds W117ExactGuardFive191Leaf21649.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21649.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21650.reds W117ExactGuardFive191Leaf21650.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21650.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21651.reds W117ExactGuardFive191Leaf21651.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21651.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21652.reds W117ExactGuardFive191Leaf21652.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21652.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21653.reds W117ExactGuardFive191Leaf21653.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21653.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21654.reds W117ExactGuardFive191Leaf21654.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21654.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21655.reds W117ExactGuardFive191Leaf21655.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21655.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21656.reds W117ExactGuardFive191Leaf21656.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21656.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21657.reds W117ExactGuardFive191Leaf21657.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21657.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21658.reds W117ExactGuardFive191Leaf21658.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21658.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21659.reds W117ExactGuardFive191Leaf21659.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21659.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21660.reds W117ExactGuardFive191Leaf21660.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21660.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21661.reds W117ExactGuardFive191Leaf21661.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21661.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21662.reds W117ExactGuardFive191Leaf21662.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21662.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21663.reds W117ExactGuardFive191Leaf21663.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21663.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21664.reds W117ExactGuardFive191Leaf21664.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21664.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21665.reds W117ExactGuardFive191Leaf21665.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21665.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21666.reds W117ExactGuardFive191Leaf21666.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21666.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21667.reds W117ExactGuardFive191Leaf21667.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21667.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21668.reds W117ExactGuardFive191Leaf21668.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21668.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21669.reds W117ExactGuardFive191Leaf21669.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21669.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21670.reds W117ExactGuardFive191Leaf21670.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21670.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21671.reds W117ExactGuardFive191Leaf21671.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21671.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21672.reds W117ExactGuardFive191Leaf21672.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21672.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21673.reds W117ExactGuardFive191Leaf21673.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21673.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21674.reds W117ExactGuardFive191Leaf21674.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21674.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21675.reds W117ExactGuardFive191Leaf21675.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21675.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21676.reds W117ExactGuardFive191Leaf21676.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21676.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21677.reds W117ExactGuardFive191Leaf21677.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21677.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21678.reds W117ExactGuardFive191Leaf21678.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21678.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21679.reds W117ExactGuardFive191Leaf21679.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21679.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21680.reds W117ExactGuardFive191Leaf21680.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21680.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21681.reds W117ExactGuardFive191Leaf21681.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21681.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21682.reds W117ExactGuardFive191Leaf21682.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21682.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21683.reds W117ExactGuardFive191Leaf21683.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21683.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21684.reds W117ExactGuardFive191Leaf21684.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21684.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21685.reds W117ExactGuardFive191Leaf21685.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21685.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21686.reds W117ExactGuardFive191Leaf21686.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21686.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21687.reds W117ExactGuardFive191Leaf21687.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21687.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21688.reds W117ExactGuardFive191Leaf21688.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21688.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21689.reds W117ExactGuardFive191Leaf21689.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21689.original f hf)
  · exact guardModels f _ W117ExactGuardFive191Leaf21690.reds W117ExactGuardFive191Leaf21690.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive191Leaf21690.original f hf)

end W117Five191
#print axioms W117Five191.globalFive
