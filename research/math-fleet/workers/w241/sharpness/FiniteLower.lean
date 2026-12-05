import ParityWitness
import HexagonLower
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Basic

/-! Translate both extremal colorings to the same six-point finite-set predicate
as the localized H2 upper bound. -/

namespace W241Bounds.OrderedRun

open W40Coloring W241EndpointWitness

private theorem choices_sound {xs ys : List Nat} {n : Nat}
    (membership : ys ∈ choices xs n) : ys.Sublist xs ∧ ys.length = n := by
  induction xs generalizing ys n with
  | nil =>
    cases n with
    | zero =>
      simp [choices] at membership
      subst ys
      exact ⟨.slnil, rfl⟩
    | succ n => simp [choices] at membership
  | cons a xs ih =>
    cases n with
    | zero =>
      simp [choices] at membership
      subst ys
      exact ⟨List.nil_sublist _, rfl⟩
    | succ n =>
      simp only [choices, List.mem_append, List.mem_map] at membership
      rcases membership with ⟨zs, hz, rfl⟩ | hr
      · obtain ⟨sub, len⟩ := ih hz
        exact ⟨sub.cons_cons a, congrArg Nat.succ len⟩
      · obtain ⟨sub, len⟩ := ih hr
        exact ⟨sub.cons a, len⟩

def finPaint (bits : Nat) : Coloring := fun p q r => colorFor bits p.val q.val r.val

/-- List every member in increasing order with its original numeric label. -/
theorem list_of_even_set_card {bits bound count : Nat} (positive : 0 < count)
    (w : BoundedEvenSet (finPaint bits) count bound) :
    ∃ xs : List Nat, xs.Sublist points ∧ xs.length = count ∧
      everyQuadrupleEven (colorFor bits) xs = true ∧ diameter xs ≤ bound := by
  classical
  obtain ⟨lo, hi, s, card, bounds, span, even⟩ := w
  let inside : Nat → Prop := fun n => ∃ p ∈ s, p.val = n
  let xs := (List.range 16).filter (fun n => decide (inside n))
  have sub : xs.Sublist points := List.filter_sublist
  have lookup (n : Nat) : n ∈ xs ↔ ∃ p ∈ s, p.val = n := by
    simp only [xs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro found
      refine ⟨?_, found⟩
      obtain ⟨p, _, rfl⟩ := found
      exact p.isLt
  have image : xs.toFinset = s.image Fin.val := by
    ext n
    simpa only [List.mem_toFinset, Finset.mem_image] using lookup n
  have nodup : xs.Nodup := List.Nodup.sublist sub (by
    first
    | exact List.nodup_range
    | exact List.nodup_range 16
    | exact List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  have size : xs.length = count := by
    rw [← List.toFinset_card_of_nodup nodup, image,
      Finset.card_image_of_injective s (fun _ _ eq => Fin.ext eq), card]
  refine ⟨xs, sub, size, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro quad selected
    obtain ⟨sq, n⟩ := choices_sound selected
    obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp n
    have increasing : [a,b,c,d].Pairwise (· < ·) :=
      List.Pairwise.sublist (sq.trans sub) (by first | exact List.pairwise_lt_range | exact List.pairwise_lt_range 16)
    have four : a < b ∧ b < c ∧ c < d := by
      simp at increasing
      omega
    obtain ⟨p, hp, rfl⟩ := (lookup a).mp (sq.subset (by simp))
    obtain ⟨q, qmem, rfl⟩ := (lookup b).mp (sq.subset (by simp))
    obtain ⟨r, hr, rfl⟩ := (lookup c).mp (sq.subset (by simp))
    obtain ⟨t, ht, rfl⟩ := (lookup d).mp (sq.subset (by simp))
    have eq := even p hp q qmem r hr t ht four.1 four.2.1 four.2.2
    exact congrArg Bool.not eq
  · have ne : xs ≠ [] := by
      intro eq
      have nilLength : 0 = count := by simpa only [eq, List.length_nil] using size
      omega
    have hs : xs.headD 0 ∈ xs := by
      rw [List.headD_eq_head?_getD, List.head?_eq_some_head ne]
      exact List.head_mem ne
    have he : xs.getLastD 0 ∈ xs := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]
      exact List.getLast_mem ne
    obtain ⟨p, hp, start⟩ := (lookup _).mp hs
    obtain ⟨q, hq, finish⟩ := (lookup _).mp he
    have px : lo.val ≤ p.val := (bounds p hp).1
    have qx : q.val ≤ hi.val := (bounds q hq).2
    dsimp only [diameter]
    omega

/-- List the six members in increasing order with their original numeric labels. -/
theorem list_of_even_set {bits bound : Nat}
    (w : BoundedEvenSet (finPaint bits) 6 bound) :
    ∃ xs : List Nat, xs.Sublist points ∧ xs.length = 6 ∧
      everyQuadrupleEven (colorFor bits) xs = true ∧ diameter xs ≤ bound :=
  list_of_even_set_card (by decide) w

/-- Any finite six-set satisfying every four-point parity in the first coloring
has span at least twelve. This uses the exact upper-bound set predicate. -/
theorem fiveThree_finset_lower {bound : Nat} (w : BoundedEvenSet (finPaint colorBits) 6 bound) :
    12 ≤ bound := by
  obtain ⟨xs, sub, six, even, span⟩ := list_of_even_set w
  simpa [fiveThreeLower sub six even] using span

theorem fourFour_finset_lower {bound : Nat} (w : BoundedEvenSet (finPaint fourBits) 6 bound) :
    11 ≤ bound := by
  obtain ⟨xs, sub, six, even, span⟩ := list_of_even_set w
  have alternatives := fourFourLower sub six even
  omega

#print axioms choices_sound
#print axioms list_of_even_set
#print axioms fiveThree_finset_lower
#print axioms fourFour_finset_lower

end W241Bounds.OrderedRun
