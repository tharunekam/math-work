import W51SponsorTwoSidedPopulation
import Ruliology.CellularAutomata.Rule30EtherFamilies

/-! A finite gate table classifies even arbitrarily remote black sites
when its surviving local words exhaust the entire population budget. -/
namespace W51.SponsorGateRecognition

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u FR1 GR u_rowOfNat_eq)
open Rule30ZeroBoundary.IntegerForm (rowOfNat iter)
open Rule30PeriodTwoWidth13 (wtH wtH_mono wtH_mod wtH_le_total)
open Rule30EtherFamilies (drv_prefix_agree)

def gate (z s : Nat) := (FR1 (iter GR s z)).testBit 0

theorem truncate_gate (width z s : Nat) (within : 2*s+2≤width) :
    gate (z%2^width) s=u (rowOfNat z) s := by
  have same (p : Nat) (one : 1≤p) (le : p≤width) : rowOfNat (z%2^width) p=rowOfNat z p := by
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    change (z%2^width).testBit i=z.testBit i
    simp [Nat.testBit_mod_two_pow,show i<width by omega]
  rw [gate,←u_rowOfNat_eq]
  exact drv_prefix_agree altCol _ _ width same _ _ (by omega)

theorem saturation (z width M : Nat) (local_cost : M≤wtH width z) (budget : wtH z z≤M) : z=z%2^width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases small : i<width
  · simp [small]
  · have off : z.testBit i=false := by
      cases v : z.testBit i with
      | false => rfl
      | true =>
        have a := wtH_mono z (show width≤i by omega)
        have b := wtH_mono z (show i+1≤2*(i+1) by omega)
        have c := wtH_le_total z (i+1)
        have inc := W51.SponsorTwoSidedPopulation.counts.succ z i
        rw [v] at inc
        change wtH (i+1) z=wtH i z+1 at inc
        omega
    simp [small,off]

theorem recognize (width h M : Nat) (room : 2*h≤width) (word : Nat → Bool) (codes : List Nat)
    (table : ∀ v : Fin (2^width), wtH width v.val≤M →
      (∀ s : Fin h, gate v.val s.val=word s.val) → wtH width v.val=M ∧ v.val∈codes)
    (z : Nat) (budget : wtH z z≤M) (samples : ∀ s : Fin h, u (rowOfNat z) s.val=word s.val) : z∈codes := by
  let low := z%2^width
  have eq : wtH width low=wtH width z := wtH_mod z width
  have half := wtH_mono z (show width≤2*width by omega)
  have whole := wtH_le_total z width
  have recognized := table ⟨low,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ (by change wtH width low≤M; omega)
    (fun s => (truncate_gate width z s.val (by have := s.isLt; omega)).trans (samples s))
  have mass : wtH width low=M := recognized.1
  have exact_code := saturation z width M (by omega) budget
  have member : low∈codes := recognized.2
  rw [exact_code]
  exact member

#print axioms truncate_gate
#print axioms saturation
#print axioms recognize
end W51.SponsorGateRecognition
