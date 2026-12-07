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


namespace W868.HalfGraphInduced

open Filter

private theorem select_tail (P : ℕ → ℕ → Prop)
    (L : Ultrafilter ℕ) (tail : (L : Filter ℕ) ≤ atTop)
    (good : ∀ᶠ i in L, ∀ᶠ j in L, P i j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i < j → P (f i) (f j) := by
  classical
  let A := {i : ℕ // ∀ᶠ j in L, P i j}
  have next (s : Finset A) : ∃ t : A, ∀ q ∈ s, q.val < t.val ∧ P q.val t.val := by
    have h : ∀ᶠ j in L, ∀ q ∈ s, q.val < j ∧ P q.val j :=
      (Filter.eventually_all_finset s).2 fun q _ =>
        (show ∀ᶠ j in L, q.val < j from tail (eventually_gt_atTop q.val)).and q.property
    obtain ⟨j,hj,hs⟩ := (good.and h).exists
    exact ⟨⟨j,hj⟩,hs⟩
  choose pick spec using next
  let pre : ℕ → Finset A := Nat.rec ∅ (fun _ s => insert (pick s) s)
  have mono : Monotone pre := monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _
  have old {i j : ℕ} (ij : i < j) : pick (pre i) ∈ pre j :=
    mono (Nat.succ_le_of_lt ij) (Finset.mem_insert_self _ _)
  exact ⟨fun n => (pick (pre n)).val,
    fun _ _ ij => (spec _ _ (old ij)).1,
    fun _ _ ij => (spec _ _ (old ij)).2⟩

/-- Infinite two-colour Ramsey for ordered pairs, keeping the increasing enumeration. -/
theorem thin_pairs (P : ℕ → ℕ → Prop) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ i j, i < j → P (f i) (f j)) ∨ (∀ i j, i < j → ¬ P (f i) (f j))) := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  rcases L.em (fun i => ∀ᶠ j in L, P i j) with yes | no
  · obtain ⟨f,hf,h⟩ := select_tail P L (Ultrafilter.of_le _) yes
    exact ⟨f,hf,Or.inl h⟩
  · have good : ∀ᶠ i in L, ∀ᶠ j in L, ¬ P i j :=
      no.mono fun _ hi => Ultrafilter.eventually_not.mpr hi
    obtain ⟨f,hf,h⟩ := select_tail (fun i j => ¬ P i j) L (Ultrafilter.of_le _) good
    exact ⟨f,hf,Or.inr h⟩

variable {V : Type*} (G : SimpleGraph V)

private theorem no_infinite_clique (free : G.CliqueFree 4) (v : ℕ → V)
    (h : ∀ i j, i < j → G.Adj (v i) (v j)) : False := by
  have pair (i j : Fin 4) (ne : i ≠ j) : G.Adj (v i.val) (v j.val) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact h _ _ lt
    · exact (h _ _ gt).symm
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr _ free
  exact ⟨⟨⟨fun i => v i.val,fun {i j} hij => pair i j hij⟩,
    fun i j eq => by
      by_contra ne
      exact (pair i j ne).ne eq⟩⟩

/-- An arbitrary sequence in a K₄-free graph admits an increasing independent subsequence. -/
theorem thin_independent (free : G.CliqueFree 4) (v : ℕ → V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, ¬ G.Adj (v (f i)) (v (f j)) := by
  obtain ⟨f,hf,yes | no⟩ := thin_pairs (fun i j => G.Adj (v i) (v j))
  · exact (no_infinite_clique G free (fun i => v (f i)) yes).elim
  · refine ⟨f,hf,?_⟩
    intro i j edge
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact no _ _ lt edge
    · exact edge.ne rfl
    · exact no _ _ gt edge.symm

/-- Two disjoint independent panels, with every cross adjacency specified. -/
def Induced (G : SimpleGraph V) : Prop :=
  ∃ a b : ℕ → V, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ (∀ i j, ¬ G.Adj (a i) (a j)) ∧
    (∀ i j, ¬ G.Adj (b i) (b j)) ∧ ∀ i j, G.Adj (a i) (b j) ↔ i < j

/-- Synchronously thin the panels. The surviving patterns force both injectivities and disjointness. -/
theorem induced_of_ladder (free : G.CliqueFree 4) (h : W868.HalfGraphLimits.Ladder G.Adj) :
    Induced G := by
  obtain ⟨a,b,ab⟩ := h
  obtain ⟨f,hf,af⟩ := thin_independent G free a
  obtain ⟨g,hg,bg⟩ := thin_independent G free (fun i => b (f i))
  let A := fun n => a (f (g n))
  let B := fun n => b (f (g n))
  have cross (i j : ℕ) : G.Adj (A i) (B j) ↔ i < j :=
    (ab _ _).trans (hf.comp hg).lt_iff_lt
  have left (i j : ℕ) : ¬ G.Adj (A i) (A j) := af _ _
  have right (i j : ℕ) : ¬ G.Adj (B i) (B j) := bg _ _
  have row {i j : ℕ} (ij : i < j) : A i ≠ A j := by
    intro eq
    have hit := (cross i j).2 ij
    rw [eq] at hit
    exact (lt_irrefl j) ((cross j j).1 hit)
  have col {i j : ℕ} (ij : i < j) : B i ≠ B j := by
    intro eq
    have hit := (cross i j).2 ij
    rw [← eq] at hit
    exact (lt_irrefl i) ((cross i i).1 hit)
  refine ⟨A,B,?_,?_,?_,left,right,cross⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (row lt eq).elim
    · exact same
    · exact (row gt eq.symm).elim
  · intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (col lt eq).elim
    · exact same
    · exact (col gt eq.symm).elim
  · intro i j eq
    have hit := (cross i (i+1)).2 (Nat.lt_succ_self i)
    rw [eq] at hit
    exact right _ _ hit

end W868.HalfGraphInduced

#print axioms W868.HalfGraphInduced.thin_pairs
#print axioms W868.HalfGraphInduced.thin_independent
#print axioms W868.HalfGraphInduced.induced_of_ladder
