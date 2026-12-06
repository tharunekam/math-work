import Mathlib.Data.List.Count
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace Erdos132.OrderedChordMismatch

/-- Reading the sorted union of two spectra marks a shared value true and a
one-sided value false. Refinements of the two lists preserve their order. -/
inductive Scan : List ℝ → List ℝ → List Bool → Prop
  | nil : Scan [] [] []
  | left {xs ys marks} (x : ℝ) : Scan xs ys marks → Scan (x::xs) ys (false::marks)
  | right {xs ys marks} (y : ℝ) : Scan xs ys marks → Scan xs (y::ys) (false::marks)
  | both {xs ys marks} (z : ℝ) : Scan xs ys marks → Scan (z::xs) (z::ys) (true::marks)

/-- All consecutive triples obey the affine cosine recurrence of the list. -/
def Cadence (h center : ℝ) (xs : List ℝ) : Prop :=
  ∀ (pre : List ℝ) (x y z : ℝ) (post : List ℝ),
    xs = pre ++ x::y::z::post → x+z-2*h*y = 2*(1-h)*center

private theorem cadence_tail {h a v : ℝ} {xs : List ℝ} (H : Cadence h a (v::xs)) :
    Cadence h a xs := by
  intro pre x y z post eq
  exact H (v::pre) x y z post (congrArg (List.cons v) eq)

private theorem incompatible {h a b : ℝ} {xs ys : List ℝ} {t : List Bool}
    (ha : Cadence h a xs) (hb : Cadence h b ys) (pitch : h ≠ 1) (centers : a ≠ b)
    (scan : Scan xs ys (true::true::true::t)) : False := by
  cases scan with
  | both _ s =>
    cases s with
    | both _ s =>
      cases s with
      | both _ s =>
        have eq := (ha [] _ _ _ _ rfl).symm.trans (hb [] _ _ _ _ rfl)
        exact centers (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
          (sub_ne_zero.mpr pitch.symm)) eq)

private def Clean : List Bool → Prop
  | [] => True
  | b::s => (∀ t, b::s ≠ true::true::true::t) ∧ Clean s

private theorem clean_scan {h a b : ℝ} (pitch : h ≠ 1) (centers : a ≠ b)
    {xs ys : List ℝ} {t : List Bool} (s : Scan xs ys t) :
    Cadence h a xs → Cadence h b ys → Clean t := by
  induction s with
  | nil => intro _ _; trivial
  | left v s ih =>
    intro ha hb
    constructor
    · intro t eq
      cases eq
    · exact ih (cadence_tail ha) hb
  | right v s ih =>
    intro ha hb
    constructor
    · intro t eq
      cases eq
    · exact ih ha (cadence_tail hb)
  | both v s ih =>
    intro ha hb
    constructor
    · intro tail eq
      exact incompatible ha hb pitch centers (eq ▸ Scan.both v s)
    · exact ih (cadence_tail ha) (cadence_tail hb)

private theorem count_runs : ∀ t : List Bool, Clean t →
    t.count true ≤ 2*t.count false+2
  | [], _ => by decide
  | false::s, h => by
    have bound := count_runs s h.2
    simp only [List.count_cons] at *
    simp_all <;> omega
  | [true], _ => by decide
  | true::false::s, h => by
    have bound := count_runs s h.2.2
    simp only [List.count_cons] at *
    simp_all <;> omega
  | [true,true], _ => by decide
  | true::true::false::s, h => by
    have bound := count_runs s h.2.2.2
    simp only [List.count_cons] at *
    simp_all <;> omega
  | true::true::true::s, h => False.elim (h.1 s rfl)

private theorem totals {xs ys : List ℝ} {t : List Bool} (s : Scan xs ys t) :
    xs.length+ys.length = 2*t.count true+t.count false := by
  induction s with
  | nil => rfl
  | left _ _ ih => simp [List.count_cons] at *; omega
  | right _ _ ih => simp [List.count_cons] at *; omega
  | both _ _ ih => simp [List.count_cons] at *; omega

/-- If the angular pitch is shared but the squared chord centers differ, the
two spectra have linearly many one-sided entries. The trace is the ordinary
simultaneous increasing scan through their sorted union. -/
theorem linear_mismatch {h a b : ℝ} {xs ys : List ℝ} {t : List Bool}
    (s : Scan xs ys t) (ha : Cadence h a xs) (hb : Cadence h b ys)
    (pitch : h ≠ 1) (centers : a ≠ b) :
    xs.length+ys.length ≤ 5*t.count false+4 := by
  have C := count_runs t (clean_scan pitch centers s ha hb)
  have E := totals s
  omega

/-- Form the trace directly from a list and two membership decisions. -/
def marks (p q : ℝ → Bool) : List ℝ → List Bool
  | [] => []
  | x::xs =>
    if p x then q x::marks p q xs
    else if q x then false::marks p q xs else marks p q xs

theorem scan_filters (p q : ℝ → Bool) (xs : List ℝ) :
    Scan (xs.filter p) (xs.filter q) (marks p q xs) := by
  induction xs with
  | nil => exact Scan.nil
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x
    · simpa [marks,hp,hq] using ih
    · simpa [marks,hp,hq] using Scan.right x ih
    · simpa [marks,hp,hq] using Scan.left x ih
    · simpa [marks,hp,hq] using Scan.both x ih

theorem false_count (p q : ℝ → Bool) (xs : List ℝ) :
    (marks p q xs).count false = (xs.filter (fun x => p x != q x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [marks,hp,hq,List.count_cons,ih]

theorem filtered_mismatch (p q : ℝ → Bool) (xs : List ℝ) {h a b : ℝ}
    (ha : Cadence h a (xs.filter p)) (hb : Cadence h b (xs.filter q))
    (pitch : h ≠ 1) (centers : a ≠ b) :
    (xs.filter p).length+(xs.filter q).length ≤ 5*(xs.filter (fun x => p x != q x)).length+4 := by
  simpa only [false_count] using linear_mismatch (scan_filters p q xs) ha hb pitch centers

end Erdos132.OrderedChordMismatch
#print axioms Erdos132.OrderedChordMismatch.linear_mismatch
#print axioms Erdos132.OrderedChordMismatch.scan_filters
#print axioms Erdos132.OrderedChordMismatch.false_count
#print axioms Erdos132.OrderedChordMismatch.filtered_mismatch
