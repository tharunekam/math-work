import FiniteWeakDuality
import StepCoverKernel

namespace Erdos142Interval90.IntegralCover

open Erdos142Interval90.FractionalCrossing
open Erdos142Interval90.ResidualSteps

set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- Previously selected progressions cover some boards. Every remaining board
must contain a progression from the remaining list. -/
def Remaining (chosen D : List Nat) : Prop :=
  ∀ b ∈ roster, (∀ c ∈ chosen, physical b c = false) → ∃ c ∈ D, physical b c = true

def Eligible (absent D : List Nat) : Prop := ∀ c ∈ D, c < 1440 ∧ c ∉ absent

def Bound (chosen absent : List Nat) (k : Nat) : Prop :=
  ∀ D : List Nat, Remaining chosen D → Eligible absent D → k ≤ D.length

theorem branch {chosen absent : List Nat} {k : Nat} (c : Nat)
    (skip : Bound chosen (c :: absent) (k+1))
    (take : Bound (c :: chosen) absent k) : Bound chosen absent (k+1) := by
  intro D covered eligible
  by_cases present : c ∈ D
  · have residual : Remaining (c :: chosen) (D.erase c) := by
      intro b mem misses
      obtain ⟨x, hx, hit⟩ := covered b mem (fun t ht => misses t (List.mem_cons_of_mem c ht))
      have ne : x ≠ c := by
        intro eq
        subst x
        have off := misses c (by simp)
        rw [hit] at off
        exact Bool.noConfusion off
      exact ⟨x, (List.mem_erase_of_ne ne).mpr hx, hit⟩
    have short := take (D.erase c) residual (fun x hx => eligible x (List.mem_of_mem_erase hx))
    have length := List.length_erase_of_mem present
    have nonzero : 0 < D.length := List.length_pos_of_mem present
    omega
  · apply skip D covered
    intro x hx
    obtain ⟨small, notOld⟩ := eligible x hx
    refine ⟨small, ?_⟩
    intro inList
    rcases List.mem_cons.mp inList with eq | old
    · exact present (eq ▸ hx)
    · exact notOld old

private theorem units (D : List Nat) : total D (fun _ => 1) = D.length := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
    change 1 + total xs (fun _ => 1) = xs.length+1
    omega

private theorem collected {b : Board} {c : Nat} (D : List Nat) (mem : c ∈ D)
    (selected : physical b c = true) :
    1 ≤ total D (fun x => amount (physical b x) 1) := by
  induction D with
  | nil => simp at mem
  | cons x xs ih =>
    change 1 ≤ amount (physical b x) 1 + total xs (fun t => amount (physical b t) 1)
    rcases List.mem_cons.mp mem with eq | rest
    · subst x
      simp [amount, selected]
    · exact Nat.le_trans (ih rest) (Nat.le_add_left _ _)

def validWeights (chosen absent : List Nat) (k cap : Nat) (rows : List (Board × Nat)) : Bool :=
  (rows.all (fun e => decide (e.1 ∈ roster) && chosen.all (fun c => !physical e.1 c))) &&
  ((List.range 1440).all (fun c => absent.contains c ||
    decide (total rows (fun e => amount (physical e.1 c) e.2) ≤ cap))) &&
  decide (cap*(k-1) < total rows Prod.snd)

theorem weighted_leaf {chosen absent : List Nat} {k cap : Nat} {rows : List (Board × Nat)}
    (ok : validWeights chosen absent k cap rows = true) : Bound chosen absent k := by
  obtain ⟨parts, weight⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rowCheck, prices⟩ := Bool.and_eq_true_iff.mp parts
  have lower : cap*(k-1) < total rows Prod.snd := of_decide_eq_true weight
  intro D covers eligible
  have pricing (c : Nat) (member : c ∈ D) :
      total rows (fun e => amount (physical e.1 c) e.2) ≤ cap := by
    obtain ⟨small, absentHere⟩ := eligible c member
    have check := List.all_eq_true.mp prices c (List.mem_range.mpr small)
    rcases Bool.or_eq_true.mp check with impossible | valid
    · exact False.elim (absentHere (List.contains_iff_mem.mp impossible))
    · exact of_decide_eq_true valid
  have one (e : Board × Nat) (member : e ∈ rows) :
      1 ≤ total D (fun c => amount (physical e.1 c) 1) := by
    obtain ⟨present, misses⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowCheck e member)
    obtain ⟨c, hc, hit⟩ := covers e.1 (of_decide_eq_true present)
      (fun t ht => by simpa using List.all_eq_true.mp misses t ht)
    exact collected D hc hit
  have weak := weak_duality rows D (fun e c => physical e.1 c) Prod.snd
    (fun _ => 1) cap 1 pricing one
  rw [Nat.one_mul, units] at weak
  by_contra! short
  have bounded := Nat.mul_le_mul_left cap (show D.length ≤ k-1 by omega)
  omega

/-- Only physical progressions can help a cover, including when codes outside
the 90-site range were supplied by the caller. -/
theorem unrestricted {k : Nat} (root : Bound [] [] k) (D : List Nat)
    (cover : ∀ b ∈ roster, ∃ c ∈ D, physical b c = true) : k ≤ D.length := by
  let kept := D.filter (fun c => decide (c < 1440))
  have covers : Remaining [] kept := by
    intro b member _
    obtain ⟨c, belongs, filled⟩ := cover b member
    have conditions : c < 1440 ∧ 0 < c%32 ∧ c/32+c%32 < 45 ∧
        45 ≤ c/32+2*(c%32) ∧ c/32+3*(c%32) < 90 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp filled).1
    exact ⟨c, List.mem_filter.mpr ⟨belongs, decide_eq_true conditions.1⟩, filled⟩
  have allowed : Eligible [] kept := by
    intro c member
    exact ⟨of_decide_eq_true (List.mem_filter.mp member).2, by simp⟩
  exact Nat.le_trans (root kept covers allowed) (List.length_filter_le _ D)

end Erdos142Interval90.IntegralCover
