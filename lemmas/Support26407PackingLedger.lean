prelude
import Support26407PackingRows
import Support26407PackingChains
import Support26407PackingPriceX0
import Support26407PackingPriceX1
import Support26407PackingPriceY0
import Support26407PackingPriceY1
import Support26407PackingPriceY2
import Support26407PackingPriceY3
import Support26407PackingPriceY4
import Support26407PackingPriceY5
import Support26407PackingPriceY6

namespace Support26407PackingLedger
open Support26407PackingPrices Support26407PackingRows Support26407DirectMasks

def data : Arm → List PriceRow
  | .x => Support26407PackingPriceX0.data ++ Support26407PackingPriceX1.data
  | .y => Support26407PackingPriceY0.data ++ Support26407PackingPriceY1.data ++ Support26407PackingPriceY2.data ++ Support26407PackingPriceY3.data ++ Support26407PackingPriceY4.data ++ Support26407PackingPriceY5.data ++ Support26407PackingPriceY6.data

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem valid (a : Arm) (r : PriceRow) (member : r ∈ data a) : r.valid = true := by
  cases a with
  | x =>
    simp only [data, List.mem_append] at member
    rcases member with h | h
    · exact Support26407PackingPriceX0.valid r h
    · exact Support26407PackingPriceX1.valid r h
  | y =>
    simp only [data, List.mem_append, or_assoc] at member
    rcases member with h | h | h | h | h | h | h
    · exact Support26407PackingPriceY0.valid r h
    · exact Support26407PackingPriceY1.valid r h
    · exact Support26407PackingPriceY2.valid r h
    · exact Support26407PackingPriceY3.valid r h
    · exact Support26407PackingPriceY4.valid r h
    · exact Support26407PackingPriceY5.valid r h
    · exact Support26407PackingPriceY6.valid r h

private def scored (a : Arm) := (List.range (2^(names a).length)).filter (fun m => decide (0 < upper a m))

private theorem keys (a : Arm) : (data a).map PriceRow.mask = scored a := by
  cases a <;> decide +kernel

theorem row_for (a : Arm) {m : Nat} (lim : m < 2^(names a).length) (nonzero : 0 < upper a m) :
    ∃ r ∈ data a, r.mask = m := by
  have h : m ∈ scored a := List.mem_filter.mpr ⟨List.mem_range.mpr lim, decide_eq_true nonzero⟩
  rw [← keys] at h
  exact List.mem_map.mp h

theorem upper_agrees (a : Arm) (r : PriceRow) (member : r ∈ data a) : r.upper = upper a r.mask := by
  have h : (data a).all (fun z => decide (z.upper = upper a z.mask)) = true := by
    cases a <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r member)

/-- Every aggregate row charge is kernel checked. Only estimates for the
actual free and labelled chains need to enter as hypotheses. -/
theorem charge_chains (a : Arm) (r : PriceRow) (member : r ∈ data a)
    {outside free : List Nat} {labelled : List (Nat × List Nat)}
    (cost : Nat → Nat) (D : Nat)
    (partition : outside.Perm (free ++ labelled.flatMap Prod.snd))
    (freeCap : Force8191Euler.mass cost free ≤ r.weight 0 * D)
    (caps : ∀ pair ∈ labelled, Force8191Euler.mass cost pair.2 ≤ r.weight pair.1 * D)
    (contained : ∀ s ∈ labelled.map Prod.fst, s ≠ 0 ∧ s &&& r.full = s)
    (disjoint : (labelled.map Prod.fst).Pairwise (fun s t => s &&& t = 0)) :
    Force8191Euler.mass cost outside ≤ upper a r.mask * D := by
  obtain ⟨checks, total⟩ := Bool.and_eq_true_iff.mp (valid a r member)
  rw [← upper_agrees a r member]
  exact Support26407PackingChains.residual_mass_le partition freeCap caps contained disjoint
    (Bool.and_eq_true_iff.mp checks).2 (Nat.le_of_eq (of_decide_eq_true total))

#print axioms valid
#print axioms row_for
#print axioms upper_agrees
#print axioms charge_chains
end Support26407PackingLedger
