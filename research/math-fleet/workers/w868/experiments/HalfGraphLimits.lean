import Mathlib

namespace W868.HalfGraphLimits

open Filter

variable {X Y : Type*}

/-- Both Boolean iterated limits exist along ultrafilters. This predicate
specifies their two opposite values. -/
def Opposed (r : X → Y → Prop) (U : Ultrafilter X) (D : Ultrafilter Y) : Prop :=
  (∀ᶠ x in U, ∀ᶠ y in D, r x y) ∧ (∀ᶠ y in D, ∀ᶠ x in U, ¬ r x y)

def Ladder (r : X → Y → Prop) : Prop :=
  ∃ a : ℕ → X, ∃ b : ℕ → Y, ∀ i j, r (a i) (b j) ↔ i < j

private theorem sync {A Z : Type*} (L : Filter Z) (s : Finset A) (p : A → Z → Prop)
    (each : ∀ a ∈ s, ∀ᶠ z in L, p a z) : ∀ᶠ z in L, ∀ a ∈ s, p a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    exact ((each a (Finset.mem_insert_self _ _)).and
      (ih fun b hb => each b (Finset.mem_insert_of_mem hb))).mono fun z h b hb => by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h.1
        · exact h.2 b hb

/-- Opposite iterated limits give a literal infinite half-graph in the two
original sets, using only finite intersections of ultrafilter members. -/
theorem ladder_of_opposed {r : X → Y → Prop} {U : Ultrafilter X} {D : Ultrafilter Y}
    (h : Opposed r U D) : Ladder r := by
  classical
  let A := {x : X // ∀ᶠ y in D, r x y}
  let B := {y : Y // ∀ᶠ x in U, ¬ r x y}
  have next (s : Finset (A × B)) : ∃ p : A × B,
      (∀ q ∈ s, r q.1.val p.2.val) ∧
      (∀ q ∈ s, ¬ r p.1.val q.2.val) ∧ ¬ r p.1.val p.2.val := by
    obtain ⟨y,hy,rows⟩ := (h.2.and
      (sync D s (fun q y => r q.1.val y) (fun q _ => q.1.property))).exists
    obtain ⟨x,hx,old,no⟩ := (h.1.and
      ((sync U s (fun q x => ¬ r x q.2.val) (fun q _ => q.2.property)).and hy)).exists
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rows,old,no⟩
  choose p before after diag using next
  let prefixes : ℕ → Finset (A × B) :=
    Nat.rec ∅ (fun _ s => insert (p s) s)
  have growing : Monotone prefixes := monotone_nat_of_le_succ fun n =>
    Finset.subset_insert _ _
  have earlier {i j : ℕ} (lt : i < j) : p (prefixes i) ∈ prefixes j := by
    exact growing (Nat.succ_le_of_lt lt) (Finset.mem_insert_self _ _)
  refine ⟨fun n => (p (prefixes n)).1.val,fun n => (p (prefixes n)).2.val,?_⟩
  intro i j
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact iff_of_true (before _ _ (earlier lt)) lt
  · exact iff_of_false (diag _) (lt_irrefl _)
  · exact iff_of_false (after _ _ (earlier gt)) gt.not_gt

/-- A half-graph supplies opposite iterated limits by pushing the same
ultrafilter extending the cofinite tail along its two vertex sequences. -/
theorem opposed_of_ladder {r : X → Y → Prop} (h : Ladder r) :
    ∃ (U : Ultrafilter X) (D : Ultrafilter Y), Opposed r U D := by
  obtain ⟨a,b,cross⟩ := h
  let L := Ultrafilter.of (atTop : Filter ℕ)
  refine ⟨L.map a,L.map b,?_⟩
  constructor
  · change ∀ᶠ i in L, ∀ᶠ j in L, r (a i) (b j)
    apply Filter.Eventually.of_forall
    intro i
    have tail : ∀ᶠ j in L, i < j := Ultrafilter.of_le _ (eventually_gt_atTop i)
    exact tail.mono fun j hj => (cross i j).2 hj
  · change ∀ᶠ j in L, ∀ᶠ i in L, ¬ r (a i) (b j)
    apply Filter.Eventually.of_forall
    intro j
    have tail : ∀ᶠ i in L, j ≤ i := Ultrafilter.of_le _ (eventually_ge_atTop j)
    exact tail.mono fun i hi h => (not_lt_of_ge hi) ((cross i j).1 h)

theorem ladder_iff_opposed (r : X → Y → Prop) :
    Ladder r ↔ ∃ (U : Ultrafilter X) (D : Ultrafilter Y), Opposed r U D :=
  ⟨opposed_of_ladder, fun ⟨_,_,h⟩ => ladder_of_opposed h⟩

end W868.HalfGraphLimits

#print axioms W868.HalfGraphLimits.ladder_of_opposed
#print axioms W868.HalfGraphLimits.opposed_of_ladder
#print axioms W868.HalfGraphLimits.ladder_iff_opposed
