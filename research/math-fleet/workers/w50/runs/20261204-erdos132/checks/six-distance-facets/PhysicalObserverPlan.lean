import PhysicalObserverSelection

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride metric Represents)
open Erdos132.ObserverCharts (Point dist2)

theorem plan_from_plane (all chosen prior : List Observer) (r : Nat → ℝ)
    (loc : Observer → Point) (colors : Observer → Observer → Nat)
    (legalMetric : ∀ a∈all,∀ b∈all,(metric stride a.pos b.pos).ok=true)
    (inAll : ∀ a∈chosen++prior,a∈all)
    (fit : ∀ a∈chosen++prior,Represents stride a.pos (loc a) ∧ Rep stride a.rad (r 5))
    (edges : ∀ a∈chosen++prior,∀ b∈chosen++prior,a≠b →
      colors a b<6 ∧ dist2 (loc a) (loc b)=r (colors a b))
    (distinct : (chosen++prior).Nodup) : MeasuredPlan colors r chosen prior := by
  induction chosen generalizing prior with
  | nil => trivial
  | cons a as ih =>
    have belongs : a∈(a::as)++prior := .head _
    have moved : (as++a::prior).Perm ((a::as)++prior) := List.perm_middle
    refine ⟨(fit a belongs).2,?_,?_⟩
    · intro b hb
      have b0 : b∈as++prior := List.mem_append.mpr (Or.inr hb)
      have bp : b∈(a::as)++prior := .tail _ b0
      have ne : a≠b := by
        intro eq
        exact (List.nodup_cons.mp distinct).1 (eq.symm ▸ b0)
      obtain ⟨cb,ed⟩:=edges a belongs b bp ne
      have m:=ObserverInterval.metric_rep (by decide : 0<stride) (fit a belongs).1 (fit b bp).1
        (legalMetric a (inAll _ belongs) b (inAll _ bp))
      rw [ed] at m
      exact ⟨cb,m⟩
    · apply ih (a::prior)
      · intro b hb
        exact inAll b (moved.mem_iff.mp hb)
      · intro b hb
        exact fit b (moved.mem_iff.mp hb)
      · intro b hb d hd ne
        exact edges b (moved.mem_iff.mp hb) d (moved.mem_iff.mp hd) ne
      · exact moved.nodup_iff.mpr distinct

theorem no_five_measured_rows (M : Model) (es : List Entry) (green : noCappedFive M es=true)
    (r : Nat → ℝ) (chosen : List Observer) (loc : Observer → Point) (colors : Observer → Observer → Nat)
    (inTable : chosen.Sublist (es.map (makeObserver (frame M)))) (five : chosen.length=5) (nodup : chosen.Nodup)
    (anchorsFit : ∀ k,k<6 → Rep stride (radius (frame M) k) (r k))
    (coordinateFit : ∀ a∈chosen,Represents stride a.pos (loc a) ∧ Rep stride a.rad (r 5))
    (physical : ∀ a∈chosen,∀ b∈chosen,a≠b → colors a b<6 ∧ dist2 (loc a) (loc b)=r (colors a b))
    (cap : fits 15 (finalTallies colors chosen [] (initial M))=true) : False := by
  let pool:=es.map (makeObserver (frame M))
  have pairOK:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp green).1).2
  apply finite_cap_excludes M es green r colors chosen five inTable _ anchorsFit cap
  apply plan_from_plane pool chosen [] r loc colors
    (fun a ha b hb=>List.all_eq_true.mp (List.all_eq_true.mp pairOK a ha) b hb)
  · intro a ha
    exact inTable.subset (by simpa only [List.append_nil] using ha)
  · simpa only [List.append_nil] using coordinateFit
  · simpa only [List.append_nil] using physical
  · simpa only [List.append_nil] using nodup

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.no_five_measured_rows
