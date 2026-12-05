import Mathlib.Tactic

/-! Five-column obstruction for symmetric graph neighborhoods. -/

namespace W390FiveTrace

variable {V : Type*}

/-- Vertices in the order of the two disjoint edges. -/
def MatchingAt (A : V → V → Bool) (a b c d : V) : Prop :=
  A a b = true ∧ A c d = true ∧ A a c = false ∧ A a d = false ∧
    A b c = false ∧ A b d = false

/-- Clique a,b,c,d with two nonadjacent vertices adjacent to ab and cd respectively. -/
def SplitAt (A : V → V → Bool) (a b c d x y : V) : Prop :=
  A a b = true ∧ A a c = true ∧ A a d = true ∧ A b c = true ∧ A b d = true ∧
    A c d = true ∧ A x y = false ∧ A x a = true ∧ A x b = true ∧ A x c = false ∧
    A x d = false ∧ A y a = false ∧ A y b = false ∧ A y c = true ∧ A y d = true

def AvoidsMatching (A : V → V → Bool) : Prop := ∀ a b c d, ¬ MatchingAt A a b c d

def AvoidsSplit (A : V → V → Bool) : Prop := ∀ a b c d x y, ¬ SplitAt A a b c d x y

private theorem adjacent_of_incomparable {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) {x y a b : V}
    (hxa : A x a = true) (hyb : A y b = true) (hxb : A x b = false)
    (hya : A y a = false) (hab : A a b = false) : A x y = true := by
  cases hxy : A x y with
  | true => rfl
  | false => exact (hm x a y b ⟨hxa, hyb, hxy, hxb, (symm a y).trans hya, hab⟩).elim

/-- Four independent columns with all two-element traces force the forbidden split graph. -/
theorem independent_four_forbids_pair_traces {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    (s : Fin 5 → V) (hhom : ∀ i j, i < j → A (s i) (s j) = false)
    (htrace : ∀ i j : Fin 5, i < j → ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i ∨ k = j)) :
    False := by
  obtain ⟨a, ha⟩ := htrace 0 2 (by decide)
  obtain ⟨b, hb⟩ := htrace 0 3 (by decide)
  obtain ⟨c, hc⟩ := htrace 1 2 (by decide)
  obtain ⟨d, hd⟩ := htrace 1 3 (by decide)
  have h01 := hhom 0 1 (by decide)
  have h23 := hhom 2 3 (by decide)
  exact hs a b c d (s 0) (s 1)
    ⟨adjacent_of_incomparable symm hm (ha 2) (hb 3) (ha 3) (hb 2) h23,
     adjacent_of_incomparable symm hm (ha 0) (hc 1) (ha 1) (hc 0) h01,
     adjacent_of_incomparable symm hm (ha 0) (hd 1) (ha 1) (hd 0) h01,
     adjacent_of_incomparable symm hm (hb 0) (hc 1) (hb 1) (hc 0) h01,
     adjacent_of_incomparable symm hm (hb 0) (hd 1) (hb 1) (hd 0) h01,
     adjacent_of_incomparable symm hm (hc 2) (hd 3) (hc 3) (hd 2) h23,
     h01, (symm (s 0) a).trans (ha 0), (symm (s 0) b).trans (hb 0),
     (symm (s 0) c).trans (hc 0), (symm (s 0) d).trans (hd 0),
     (symm (s 1) a).trans (ha 1), (symm (s 1) b).trans (hb 1),
     (symm (s 1) c).trans (hc 1), (symm (s 1) d).trans (hd 1)⟩

/-- The four pair witnesses for 01, 23, 02, and 13 already contradict
avoidance of matching and split patterns on a five-vertex clique. -/
theorem clique_five_forbids_traces {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    (s : Fin 5 → V) (clique : ∀ i j : Fin 5, i < j → A (s i) (s j) = true)
    (hits : ∀ i j : Fin 5, i < j → ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i ∨ k = j)) :
    False := by
  obtain ⟨x, hx⟩ := hits 0 1 (by decide)
  obtain ⟨y, hy⟩ := hits 2 3 (by decide)
  obtain ⟨z, hz⟩ := hits 0 2 (by decide)
  obtain ⟨w, hw⟩ := hits 1 3 (by decide)
  have xy : A x y = true := by
    cases h : A x y with
    | true => rfl
    | false =>
      exact (hs (s 0) (s 1) (s 2) (s 3) x y
        ⟨clique 0 1 (by decide), clique 0 2 (by decide), clique 0 3 (by decide),
         clique 1 2 (by decide), clique 1 3 (by decide), clique 2 3 (by decide), h,
         hx 0, hx 1, hx 2, hx 3, hy 0, hy 1, hy 2, hy 3⟩).elim
  have zw : A z w = true := by
    cases h : A z w with
    | true => rfl
    | false =>
      exact (hs (s 0) (s 2) (s 1) (s 3) z w
        ⟨clique 0 2 (by decide), clique 0 1 (by decide), clique 0 3 (by decide),
         (symm (s 2) (s 1)).trans (clique 1 2 (by decide)), clique 2 3 (by decide),
         clique 1 3 (by decide), h, hz 0, hz 2, hz 1, hz 3, hw 0, hw 2, hw 1, hw 3⟩).elim
  have separated (a b : V) (i j : Fin 5) (hij : i < j)
      (hai : A a (s i) = false) (haj : A a (s j) = false)
      (hbi : A b (s i) = false) (hbj : A b (s j) = false) : A a b = false := by
    cases h : A a b with
    | false => rfl
    | true => exact (hm a b (s i) (s j) ⟨h, clique i j hij, hai, haj, hbi, hbj⟩).elim
  exact hm x y z w
    ⟨xy, zw, separated x z 3 4 (by decide) (hx 3) (hx 4) (hz 3) (hz 4),
     separated x w 2 4 (by decide) (hx 2) (hx 4) (hw 2) (hw 4),
     separated y z 1 4 (by decide) (hy 1) (hy 4) (hz 1) (hz 4),
     separated y w 0 4 (by decide) (hy 0) (hy 4) (hw 0) (hw 4)⟩

/-- Singleton traces at the ends of a nonedge prohibit a disjoint edge. -/
private theorem mixed_disjoint_impossible {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A)
    (s : Fin 5 → V) (singles : ∀ i : Fin 5, ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i))
    (i j k l : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (off : A (s i) (s j) = false)
    (on : A (s k) (s l) = true) : False := by
  obtain ⟨x, hx⟩ := singles i
  obtain ⟨y, hy⟩ := singles j
  have xy := adjacent_of_incomparable symm hm
    (show A x (s i) = true by simpa using hx i)
    (show A y (s j) = true by simpa using hy j)
    (show A x (s j) = false by simpa [Ne.symm hij] using hx j)
    (show A y (s i) = false by simpa [hij] using hy i) off
  exact hm x y (s k) (s l) ⟨xy, on,
    by simpa [Ne.symm hik] using hx k, by simpa [Ne.symm hil] using hx l,
    by simpa [Ne.symm hjk] using hy k, by simpa [Ne.symm hjl] using hy l⟩

/-- On five shattered columns the adjacency bit is the same on every unordered pair. -/
private theorem homogeneous_from_singletons {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A)
    (s : Fin 5 → V) (singles : ∀ i : Fin 5, ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i)) :
    ∀ i j : Fin 5, i < j → A (s i) (s j) = A (s 0) (s 1) := by
  have eqv (i j k l : Fin 5)
      (h : i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l) :
      A (s i) (s j) = A (s k) (s l) := by
    obtain ⟨hij, hik, hil, hjk, hjl, hkl⟩ := h
    cases a : A (s i) (s j) <;> cases b : A (s k) (s l)
    · rfl
    · exact (mixed_disjoint_impossible symm hm s singles i j k l hij hik hil hjk hjl a b).elim
    · exact (mixed_disjoint_impossible symm hm s singles k l i j hkl
        (Ne.symm hik) (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) b a).elim
    · rfl
  have h23 := eqv 2 3 0 1 (by decide)
  have h24 := eqv 2 4 0 1 (by decide)
  have h34 := eqv 3 4 0 1 (by decide)
  have h02 := (eqv 0 2 3 4 (by decide)).trans h34
  have h03 := (eqv 0 3 2 4 (by decide)).trans h24
  have h04 := (eqv 0 4 2 3 (by decide)).trans h23
  have h12 := (eqv 1 2 3 4 (by decide)).trans h34
  have h13 := (eqv 1 3 2 4 (by decide)).trans h24
  have h14 := (eqv 1 4 2 3 (by decide)).trans h23
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | assumption
    | exfalso; revert hij; decide

/-- Every symmetric Boolean graph avoiding these two patterns has neighborhood
VC dimension at most four. The witnesses may be any vertices of the ambient graph. -/
theorem five_columns_forbidden [DecidableEq V] {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    {S : Finset V} (hcard : 5 ≤ S.card) :
    ¬ (∀ T : Finset V, T ⊆ S → ∃ x : V, ∀ v ∈ S, A x v = decide (v ∈ T)) := by
  classical
  intro shattered
  obtain ⟨T, sub, count⟩ := Finset.exists_subset_card_eq hcard
  let e : T ≃ Fin 5 := Fintype.equivFinOfCardEq (by simpa using count)
  let s (i : Fin 5) : V := (e.symm i).val
  have inj : Function.Injective s := Subtype.val_injective.comp e.symm.injective
  have mem (i : Fin 5) : s i ∈ S := sub (e.symm i).property
  have singles (i : Fin 5) : ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i) := by
    obtain ⟨x, hx⟩ := shattered {s i} (Finset.singleton_subset_iff.mpr (mem i))
    exact ⟨x, fun k => by simpa only [Finset.mem_singleton, inj.eq_iff] using hx (s k) (mem k)⟩
  have pairs (i j : Fin 5) (_ : i < j) :
      ∃ x, ∀ k : Fin 5, A x (s k) = decide (k = i ∨ k = j) := by
    obtain ⟨x, hx⟩ := shattered {s i,s j}
      (Finset.insert_subset (mem i) (Finset.singleton_subset_iff.mpr (mem j)))
    exact ⟨x, fun k => by
      simpa only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff] using hx (s k) (mem k)⟩
  have uniform := homogeneous_from_singletons symm hm s singles
  cases bit : A (s 0) (s 1) with
  | false =>
    exact independent_four_forbids_pair_traces symm hm hs s
      (fun i j hij => (uniform i j hij).trans bit) pairs
  | true =>
    exact clique_five_forbids_traces symm hm hs s
      (fun i j hij => (uniform i j hij).trans bit) pairs

end W390FiveTrace
