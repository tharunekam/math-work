/- SPDX-License-Identifier: Apache-2.0
The LeafMask constructors and the append/index lemmas are adapted from
@aliuyar1234's accepted Erdős 591 source, commit 618a8ba165fb9d0097808c5bf546444d1790f289.
Here they act on the actual arbitrary-height physical script events.
-/
import W19ControlShape
namespace W19PhysicalLeafMask
open W19MarkedCuts
inductive LeafMask (keep : ℕ → Bool) : List Event → List Event → Prop
  | nil : LeafMask keep [] []
  | dropBuilder {s t} (x : ℕ) : LeafMask keep s t → LeafMask keep s (.builder x :: t)
  | dropArchitect {s t} (n : ℕ) : LeafMask keep s t → LeafMask keep s (.architect n :: t)
  | builder {s t} (x : ℕ) : LeafMask keep s t →
      LeafMask keep (.builder x :: s) (.builder x :: t)
  | architect {s t a b} : a ≤ b → LeafMask keep s t →
      LeafMask keep (.architect a :: s) (.architect b :: t)
  | leaf {s t} (x : ℕ) : LeafMask keep s t →
      LeafMask keep (.builder x :: (if keep x then [.cut] else []) ++ s)
        (.builder x :: .cut :: t)

theorem LeafMask.append {k : ℕ → Bool} {s t u v : List Event}
    (h : LeafMask k s t) (hr : LeafMask k u v) : LeafMask k (s ++ u) (t ++ v) := by
  induction h with
  | nil => exact hr
  | dropBuilder x _ ih => exact .dropBuilder x ih
  | dropArchitect n _ ih => exact .dropArchitect n ih
  | builder x _ ih => exact .builder x ih
  | architect hab _ ih => exact .architect hab ih
  | leaf x _ ih => simpa only [List.cons_append,List.append_assoc] using LeafMask.leaf x ih

theorem maskIndices (k : ℕ → Bool) {m n : List ℕ} (h : m.Sublist n) :
    LeafMask k (m.map Event.builder) (n.map Event.builder) := by
  induction h with
  | slnil => exact .nil
  | cons x _ ih => exact .dropBuilder x ih
  | cons_cons x _ ih => exact .builder x ih
/-- List the physical Builder value immediately preceding every cut. -/
def cutValuesFrom : Option ℕ → List Event → List ℕ
  | _, [] => []
  | _, .builder n :: es => cutValuesFrom (some n) es
  | _, .architect _ :: es => cutValuesFrom none es
  | p, .cut :: es => p.toList ++ cutValuesFrom none es

theorem LeafMask.cutValues {k : ℕ → Bool} {u v} (h : LeafMask k u v) (p q : Option ℕ) :
    cutValuesFrom p u = (cutValuesFrom q v).filter k := by
  induction h generalizing p q with
  | nil => rfl
  | dropBuilder x _ ih => exact ih p (some x)
  | dropArchitect n _ ih => exact ih p none
  | builder x _ ih => exact ih (some x) (some x)
  | architect le _ ih => exact ih none none
  | leaf x _ ih =>
    cases e : k x <;> simp [cutValuesFrom,e] <;> exact ih _ _

theorem LeafMask.numbers {k : ℕ → Bool} {u v} (h : LeafMask k u v) :
    (u.filterMap Event.number).Sublist (v.filterMap Event.number) := by
  induction h with
  | nil => exact .slnil
  | dropBuilder x _ ih => exact .cons x ih
  | dropArchitect n _ ih => exact ih
  | builder x _ ih => exact .cons_cons x ih
  | architect le _ ih => exact ih
  | leaf x _ ih =>
    cases k x <;> simp only [Bool.false_eq_true, if_false, if_true, List.nil_append, List.cons_append]
    all_goals exact ih.cons_cons x

end W19PhysicalLeafMask
