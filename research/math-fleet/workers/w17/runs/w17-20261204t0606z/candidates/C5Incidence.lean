import Mathlib

/-! Five-cycle incidences used in the near-cycle weighted-half argument.
The only exhaustive checks range over subsets of five indices or ten oriented
full-pair / pivot assignments. Graph arguments are generic for finite
triangle-free symmetric relations with a labelled induced five-cycle. -/

namespace MathFleetC5Incidence

abbrev C := Fin 5
abbrev K := Fin 5 × Bool

def cycAdj (i j : C) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel cycAdj := fun i j => by
  unfold cycAdj
  infer_instance

def pat (i : C) : Finset C := Finset.univ.filter (cycAdj i)

def full (k : K) : Finset C := {k.1, k.1 + 2}

def pivot (k : K) : C := if k.2 then k.1 + 4 else k.1 + 3

def selected (T : Finset C) (k : K) : Prop := Disjoint T (full k)

instance (T : Finset C) (k : K) : Decidable (selected T k) := by
  unfold selected
  infer_instance

theorem pat_injective : ∀ i j : C, pat i = pat j → i = j := by decide

theorem pat_card : ∀ i : C, (pat i).card = 2 := by decide

theorem pat_common_self : ∀ i : C, i + 1 ∈ pat i := by decide

theorem pat_common_plus_two : ∀ i : C, i + 1 ∈ pat (i + 2) := by decide

theorem full_independent :
    ∀ k : K, ∀ i ∈ full k, ∀ j ∈ full k, ¬ cycAdj i j := by decide

theorem pivot_outside_full : ∀ k : K, pivot k ∉ full k := by decide

theorem pivot_one_full_neighbor :
    ∀ k : K, ((full k).filter (cycAdj (pivot k))).card = 1 := by decide

theorem independent_pattern_cases :
    ∀ T : Finset C, (∀ i ∈ T, ∀ j ∈ T, ¬ cycAdj i j) →
      (∃ i : C, T = pat i) ∨ T.card ≤ 1 := by decide

theorem empty_pattern_selected_ten :
    (Finset.univ.filter (selected (∅ : Finset C))).card = 10 := by decide

theorem singleton_pattern_selected_six :
    ∀ i : C, (Finset.univ.filter (selected ({i} : Finset C))).card = 6 := by decide

theorem all_assignment_count : Fintype.card K = 10 := by decide

theorem literal_full_count :
    ∀ i : C, (Finset.univ.filter (fun k : K => i ∈ full k)).card = 4 := by decide

theorem literal_pivot_count :
    ∀ i : C, (Finset.univ.filter (fun k : K => pivot k = i)).card = 2 := by decide

theorem small_pattern_selected_six :
    ∀ T : Finset C, T.card ≤ 1 →
      6 ≤ (Finset.univ.filter (selected T)).card := by decide

theorem small_pattern_selected_pivot_two :
    ∀ T : Finset C, T.card ≤ 1 →
      (Finset.univ.filter (fun k : K => selected T k ∧ pivot k ∈ T)).card ≤ 2 := by decide

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def pattern (v : W) : Finset C := Finset.univ.filter (fun i => R v (c i))

def twin (i : C) : Finset W := Finset.univ.filter (fun v => pattern R c v = pat i)

def bad : Finset W := Finset.univ.filter (fun v => ∀ i : C, pattern R c v ≠ pat i)

theorem pattern_mem {v : W} {i : C} :
    i ∈ pattern R c v ↔ R v (c i) := by
  simp [pattern]

theorem twin_mem {v : W} {i : C} :
    v ∈ twin R c i ↔ pattern R c v = pat i := by
  simp [twin]

theorem bad_mem {v : W} :
    v ∈ bad R c ↔ ∀ i : C, pattern R c v ≠ pat i := by
  simp [bad]

theorem pattern_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (v : W) : ∀ i ∈ pattern R c v, ∀ j ∈ pattern R c v, ¬ cycAdj i j := by
  intro i hi j hj hij
  exact hTF (c i) v (c j)
    (hSymm v (c i) ((pattern_mem R c).mp hi))
    ((pattern_mem R c).mp hj) ((hcycle i j).mpr hij)

theorem literal_mem_twin
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (i : C) : c i ∈ twin R c i := by
  apply (twin_mem R c).mpr
  ext j
  simpa only [pattern_mem, pat, Finset.mem_filter, Finset.mem_univ, true_and]
    using hcycle i j

theorem literal_not_bad
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (i : C) : c i ∉ bad R c := by
  intro hb
  exact (bad_mem R c).mp hb i
    ((twin_mem R c).mp (literal_mem_twin R c hcycle i))

theorem twin_classes_disjoint {i j : C} (hij : i ≠ j) :
    Disjoint (twin R c i) (twin R c j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij (pat_injective i j (((twin_mem R c).mp hi).symm.trans ((twin_mem R c).mp hj)))

theorem bad_disjoint_twin (i : C) : Disjoint (bad R c) (twin R c i) := by
  apply Finset.disjoint_left.mpr
  intro v hb ht
  exact (bad_mem R c).mp hb i ((twin_mem R c).mp ht)

theorem twin_adj_of_pat {i j : C} {v : W} (hv : v ∈ twin R c i) (hj : j ∈ pat i) :
    R v (c j) := by
  apply (pattern_mem R c).mp
  rw [(twin_mem R c).mp hv]
  exact hj

theorem twin_union_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (i : C) : ∀ x ∈ twin R c i ∪ twin R c (i + 2),
      ∀ y ∈ twin R c i ∪ twin R c (i + 2), ¬ R x y := by
  have hneighbor : ∀ v ∈ twin R c i ∪ twin R c (i + 2), R v (c (i + 1)) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact twin_adj_of_pat R c h (pat_common_self i)
    · exact twin_adj_of_pat R c h (pat_common_plus_two i)
  intro x hx y hy
  exact hTF x (c (i + 1)) y (hneighbor x hx)
    (hSymm y (c (i + 1)) (hneighbor y hy))

theorem twin_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (i : C) : ∀ x ∈ twin R c i, ∀ y ∈ twin R c i, ¬ R x y := by
  intro x hx y hy
  exact twin_union_independent R c hSymm hTF i x (Finset.mem_union_left _ hx)
    y (Finset.mem_union_left _ hy)

theorem bad_pattern_card
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) : (pattern R c v).card ≤ 1 := by
  rcases independent_pattern_cases (pattern R c v)
      (pattern_independent R c hSymm hTF hcycle v) with h | h
  · obtain ⟨i, hi⟩ := h
    exact False.elim ((bad_mem R c).mp hv i hi)
  · exact h

theorem bad_selected_six
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) :
    6 ≤ (Finset.univ.filter (selected (pattern R c v))).card :=
  small_pattern_selected_six _ (bad_pattern_card R c hSymm hTF hcycle hv)

theorem bad_selected_pivot_two
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) :
    (Finset.univ.filter (fun k : K =>
      selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)).card ≤ 2 :=
  small_pattern_selected_pivot_two _ (bad_pattern_card R c hSymm hTF hcycle hv)

theorem selected_no_full_neighbor {v : W} {k : K}
    (h : selected (pattern R c v) k) {i : C} (hi : i ∈ full k) : ¬ R v (c i) := by
  intro hr
  exact Finset.disjoint_left.mp h ((pattern_mem R c).mpr hr) hi

end MathFleetC5Incidence
