import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace IndependentCoins489584.GateEvents

/-- Number of residuals paying one of the W window sites from reflected coordinate x. -/
def gridWeight (E : Finset ℤ) (W : ℕ) (x : ℤ) : ℕ :=
  (E.filter (fun e => x ≤ e ∧ e < x+W)).card

/-- Moving right up to the first currently covered residual (or the interval
endpoint) keeps every currently covered residual. Thus only these events need checks. -/
theorem weight_le_at_event (E : Finset ℤ) (W : ℕ) (lo hi x : ℤ) (b : ℕ)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (endpoint : gridWeight E W hi ≤ b)
    (events : ∀ e ∈ E, lo ≤ e → e ≤ hi → gridWeight E W e ≤ b) :
    gridWeight E W x ≤ b := by
  classical
  let S := E.filter (fun e => x ≤ e ∧ e < x+W)
  by_cases hS : S.Nonempty
  · let v := S.min' hS
    have hv : v ∈ S := S.min'_mem hS
    have vp := mem_filter.mp hv
    let y := min v hi
    have xy : x ≤ y := le_min vp.2.1 hhi
    have mono : gridWeight E W x ≤ gridWeight E W y := by
      apply card_le_card
      intro e he
      have he' := mem_filter.mp he
      have ve := S.min'_le e he
      apply mem_filter.mpr
      exact ⟨he'.1, le_trans (min_le_left _ _) ve, by omega⟩
    apply mono.trans
    by_cases cut : v ≤ hi
    · simpa [y,min_eq_left cut] using events v vp.1 (hlo.trans vp.2.1) cut
    · simpa [y,min_eq_right (by omega : hi ≤ v)] using endpoint
  · have empty := Finset.not_nonempty_iff_eq_empty.mp hS
    change S.card ≤ b
    simp [empty]

structure WeightRun where
  lo : ℤ
  hi : ℤ
  height : ℕ
  deriving Repr, DecidableEq

def runBound : List WeightRun → ℤ → ℕ
  | [],_ => 0
  | r::rs,a => if r.lo ≤ a ∧ a ≤ r.hi then max r.height (runBound rs a) else runBound rs a

theorem le_runBound {rs : List WeightRun} {r : WeightRun} {a : ℤ}
    (mem : r ∈ rs) (hl : r.lo ≤ a) (hr : a ≤ r.hi) : r.height ≤ runBound rs a := by
  induction rs with
  | nil => simp at mem
  | cons v rs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst v; simp [runBound,hl,hr]
    · by_cases hit : v.lo ≤ a ∧ a ≤ v.hi
      · exact (ih tail).trans (by simp [runBound,hit])
      · simpa [runBound,hit] using ih tail

/-- The sorted certificate intervals cover every integer from initial to final. -/
def runsCover (initial final : ℤ) : List WeightRun → Bool
  | [] => decide (final < initial)
  | r::rs => decide (r.lo=initial ∧ r.lo ≤ r.hi) && runsCover (r.hi+1) final rs

theorem runsCover_sound {rs : List WeightRun} {initial final a : ℤ}
    (yes : runsCover initial final rs=true) (ha : initial ≤ a) (hz : a ≤ final) :
    ∃ r ∈ rs, r.lo ≤ a ∧ a ≤ r.hi := by
  induction rs generalizing initial with
  | nil => simp [runsCover] at yes; omega
  | cons r rs ih =>
    simp only [runsCover,Bool.and_eq_true,decide_eq_true_eq] at yes
    by_cases cut : a ≤ r.hi
    · exact ⟨r,List.mem_cons_self,by omega,cut⟩
    · obtain ⟨v,mem,hl,hr⟩ := ih yes.2 (by omega)
      exact ⟨v,List.mem_cons_of_mem _ mem,hl,hr⟩

/-- A valuation bound over all length-d bins in a run can be certified at
the residuals in its extended interval and at its single right boundary. -/
theorem run_bounds_bin (E : Finset ℤ) (W d : ℕ) (r : WeightRun) (a x : ℤ)
    (ha : r.lo ≤ a) (hz : a ≤ r.hi) (hx : a ≤ x) (xb : x < a+d)
    (edge : gridWeight E W (r.hi+d-1) ≤ r.height)
    (events : ∀ e ∈ E, r.lo ≤ e → e ≤ r.hi+d-1 → gridWeight E W e ≤ r.height) :
    gridWeight E W x ≤ r.height :=
  weight_le_at_event E W r.lo (r.hi+d-1) x r.height (by omega) (by omega) edge events

def runPrice (cost : ℕ → ℕ) (r : WeightRun) : ℕ :=
  (r.hi+1-r.lo).toNat * cost r.height

/-- A whole-price envelope upper bound on any set of bin starts. Overlaps and
zero-height runs are harmless because charges are nonnegative. -/
theorem sum_envelope (A : Finset ℤ) (rs : List WeightRun) (cost : ℕ → ℕ)
    (zero : cost 0=0) :
    ∑ a ∈ A, cost (runBound rs a) ≤ (rs.map (runPrice cost)).sum := by
  induction rs with
  | nil => simp [runBound,zero]
  | cons r rs ih =>
    let inside := A.filter (fun a => r.lo ≤ a ∧ a ≤ r.hi)
    have small : inside ⊆ Icc r.lo r.hi := by
      intro a h; exact mem_Icc.mpr (mem_filter.mp h).2
    have nle := card_le_card small
    rw [Int.card_Icc] at nle
    have single : (∑ a ∈ A, if r.lo ≤ a ∧ a ≤ r.hi then cost r.height else 0) ≤
        runPrice cost r := by
      rw [← sum_filter]
      simpa [runPrice,nsmul_eq_mul,inside] using Nat.mul_le_mul_right (cost r.height) nle
    calc
      ∑ a ∈ A, cost (runBound (r::rs) a) ≤
          ∑ a ∈ A, ((if r.lo ≤ a ∧ a ≤ r.hi then cost r.height else 0) + cost (runBound rs a)) := by
        apply sum_le_sum
        intro a _
        by_cases hit : r.lo ≤ a ∧ a ≤ r.hi
        · by_cases bigger : r.height ≤ runBound rs a
          · simp [runBound,hit,max_eq_right bigger]
          · simp [runBound,hit,max_eq_left (by omega : runBound rs a ≤ r.height)]
        · simp [runBound,hit]
      _ ≤ runPrice cost r + (rs.map (runPrice cost)).sum := by rw [sum_add_distrib]; omega
      _ = _ := rfl

end IndependentCoins489584.GateEvents

#print axioms IndependentCoins489584.GateEvents.weight_le_at_event
#print axioms IndependentCoins489584.GateEvents.run_bounds_bin
#print axioms IndependentCoins489584.GateEvents.runsCover_sound
#print axioms IndependentCoins489584.GateEvents.sum_envelope
