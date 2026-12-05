import ComponentBoundary

/-! Incidence identities for cut boundaries indexed by the original components. -/
namespace Ramsey552.BoundaryTotals

open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.CoreEmbedding Ramsey552.NormalizedClasses Ramsey552.CanonicalCount
open Ramsey552.FactorCuts Ramsey552.RestoreComponent Ramsey552.ComponentBoundary

variable {V P Q : Type} (G : Gadget V P Q) (s : Tok P Q → Prop)

/-- Count directed original half-edges with specified classes at both endpoints. -/
noncomputable def classEdges (ps : Enumeration P) (fromTag toTag : Class) : Nat :=
  num ps.elems (fun p => kind G s (G.atPort p) = fromTag ∧
    kind G s (G.atPort (G.opposite p)) = toTag)

private theorem exchange {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    sumOn xs (fun x => sumOn ys (f x)) =
    sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOn, sumZero]
  | cons x xs ih => simp only [sumOn, GadgetCardinality.sumAdd, ih]

/-- Summing over all quotient components counts each edge ending at a U vertex once. -/
theorem sumIncoming (js : Enumeration (BC G s)) (ps : Enumeration P) (tag : Class) :
    sumOn js.elems (fun j => incoming G s ps j tag) = classEdges G s ps tag .u := by
  classical
  let src := fun p => kind G s (G.atPort p) = tag
  let dst := fun p => G.atPort (G.opposite p)
  let cell := fun (j : BC G s) p => @ite Nat (src p ∧ labelOf G s (dst p) = some j) (Classical.propDecidable _) 1 0
  have column (p : P) : sumOn js.elems (fun j => cell j p) =
      if src p ∧ kind G s (dst p) = .u then 1 else 0 := by
    by_cases h : src p ∧ kind G s (dst p) = .u
    · let i : U G s := ⟨dst p, h.2⟩
      let b : BC G s := Quotient.mk _ i
      have lb : labelOf G s (dst p) = some b := label_u G s i
      have eq (j : BC G s) : cell j p = if j = b then 1 else 0 := by
        simp [cell, h.1, lb, eq_comm]
      rw [sumCongr js.elems _ _ (fun j _ => eq j), marker _ _ _ js.nodup,
        if_pos (js.covers b), if_pos h]
    · have none (j : BC G s) : ¬(src p ∧ labelOf G s (dst p) = some j) :=
        fun a => h ⟨a.1, labeled_u G s a.2⟩
      rw [sumCongr js.elems _ (fun _ => 0) (fun j _ => by simp [cell, none j]),
        sumZero, if_neg h]
  change sumOn js.elems (fun j => sumOn ps.elems (cell j)) = _
  rw [exchange js.elems ps.elems cell]
  unfold classEdges num
  apply sumCongr
  intro p _
  rw [column]
  by_cases h : src p ∧ kind G s (dst p) = .u <;> simp_all only [src, dst, if_false]

/-- Port reversal interchanges the source and destination classes. -/
theorem reverseClassEdges (ps : Enumeration P) (a b : Class) :
    classEdges G s ps a b = classEdges G s ps b a := by
  classical
  let w := fun p => @ite Nat (kind G s (G.atPort p) = a ∧
    kind G s (G.atPort (G.opposite p)) = b) (Classical.propDecidable _) 1 0
  change sumOn ps.elems w = _
  rw [EvenPorts.reverse_sum G ps w]
  unfold classEdges num
  apply sumCongr
  intro p _
  simp only [w, G.involution, and_comm]
  by_cases h : kind G s (G.atPort p) = b ∧ kind G s (G.atPort (G.opposite p)) = a <;> simp [h]

private theorem disjointDestinations {A : Type} (xs : List A) (keep : A → Prop)
    (dest : A → Class) {a b : Class} (ne : a ≠ b) :
    num xs (fun x => keep x ∧ dest x = a) + num xs (fun x => keep x ∧ dest x = b)
      ≤ num xs keep := by
  classical
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [num, sumOn] at ih ⊢
    by_cases h : keep x
    · by_cases ha : dest x = a
      · have hb : dest x ≠ b := fun eq => ne (ha.symm.trans eq)
        simp_all only [true_and, if_true, if_false] <;> omega
      · by_cases hb : dest x = b <;> simp_all only [true_and, if_true, if_false] <;> omega
    · simp only [h, false_and, if_false, Nat.zero_add]; exact ih

/-- A constant vertex demand is its value times the size of the prescribed class. -/
theorem weightedConstant {A : Type} (xs : List A) (keep : A → Prop) (k : Nat) :
    weighted xs keep (fun _ => k) = k * num xs keep := by
  classical
  induction xs with
  | nil => simp [weighted, num, sumOn]
  | cons x xs ih =>
    change (if keep x then k else 0) + weighted xs keep (fun _ => k) =
      k * ((if keep x then 1 else 0) + num xs keep)
    by_cases h : keep x <;> simp [h, Nat.mul_add, ih]

/-- Original regularity gives the total number of ports leaving a class. -/
theorem regularPopulation [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (j : Nat) (deg : ∀ v, pop G.atPort v ps.elems = j) (tag : Class) :
    num ps.elems (fun p => kind G s (G.atPort p) = tag) =
      j * num vs.elems (fun v => kind G s v = tag) := by
  rw [← ownerSum vs ps.elems G.atPort (fun v => kind G s v = tag)]
  have h : (fun v => pop G.atPort v ps.elems) = fun _ => j := funext deg
  rw [h, weightedConstant]

/-- Both component boundaries, with the same T-to-S cross-edge term, fit within
their respective original regular degree totals. -/
theorem regularSideBounds [DecidableEq V] (vs : Enumeration V) (ps : Enumeration P)
    (js : Enumeration (BC G s)) (j : Nat) (deg : ∀ v, pop G.atPort v ps.elems = j) :
    (sumOn js.elems (fun c => incoming G s ps c .s) + classEdges G s ps .t .s ≤
      j * num vs.elems (fun v => kind G s v = .s)) ∧
    (sumOn js.elems (fun c => incoming G s ps c .t) + classEdges G s ps .t .s ≤
      j * num vs.elems (fun v => kind G s v = .t)) := by
  rw [sumIncoming, sumIncoming, ← regularPopulation G s vs ps j deg .s,
    ← regularPopulation G s vs ps j deg .t]
  constructor
  · rw [reverseClassEdges G s ps .t .s]
    exact disjointDestinations ps.elems _ _ (show Class.u ≠ Class.t by decide)
  · exact disjointDestinations ps.elems _ _ (show Class.u ≠ Class.s by decide)

#print axioms sumIncoming
#print axioms reverseClassEdges
#print axioms weightedConstant
#print axioms regularPopulation
#print axioms regularSideBounds
end Ramsey552.BoundaryTotals
