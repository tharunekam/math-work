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

/- Double-count the selected bad mass over the ten assignments. -/
namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

theorem bool_sum_false_true (f : Bool → ℝ) :
    (∑ b : Bool, f b) = f false + f true := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hu]
  simp

theorem assignment_sum_as_ten (f : K → ℝ) :
    (∑ k : K, f k) = ∑ i : C, (f (i, false) + f (i, true)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact bool_sum_false_true (fun b => f (i, b))

theorem weighted_assignment_count
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)] :
    (∑ k : K, ∑ v ∈ B, if P v k then w v else 0) =
      ∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem weighted_assignment_six
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)]
    (hcount : ∀ v ∈ B, 6 ≤ (Finset.univ.filter (P v)).card) :
    3 * (∑ v ∈ B, w v) / 5 ≤
      (∑ i : C, ((∑ v ∈ B, if P v (i, false) then w v else 0) +
                 (∑ v ∈ B, if P v (i, true) then w v else 0))) / 10 := by
  classical
  have h :
      6 * (∑ v ∈ B, w v) ≤ ∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hn : (6 : ℝ) ≤ ((Finset.univ.filter (P v)).card : ℝ) := by
      exact_mod_cast hcount v hv
    exact mul_le_mul_of_nonneg_right hn (hw v)
  rw [← weighted_assignment_count B w P] at h
  rw [assignment_sum_as_ten] at h
  linarith only [h]

theorem weighted_assignment_two
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)]
    (hcount : ∀ v ∈ B, (Finset.univ.filter (P v)).card ≤ 2) :
    (∑ i : C, ((∑ v ∈ B, if P v (i, false) then w v else 0) +
                (∑ v ∈ B, if P v (i, true) then w v else 0))) / 10 ≤
      (∑ v ∈ B, w v) / 5 := by
  classical
  have h :
      (∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v) ≤
        2 * (∑ v ∈ B, w v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hn : ((Finset.univ.filter (P v)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcount v hv
    exact mul_le_mul_of_nonneg_right hn (hw v)
  rw [← weighted_assignment_count B w P] at h
  rw [assignment_sum_as_ten] at h
  linarith only [h]

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def badChosen (k : K) : Finset W :=
  (bad R c).filter (fun v => selected (pattern R c v) k)

def badChosenPivot (k : K) : Finset W :=
  (bad R c).filter (fun v =>
    selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)

theorem bad_chosen_mass_mean
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) :
    3 * (∑ v ∈ bad R c, w v) / 5 ≤
      (∑ i : C, ((∑ v ∈ badChosen R c (i, false), w v) +
                 (∑ v ∈ badChosen R c (i, true), w v))) / 10 := by
  classical
  have h := weighted_assignment_six (bad R c) w hw
    (fun v k => selected (pattern R c v) k)
    (fun v hv => bad_selected_six R c hSymm hTF hcycle hv)
  simpa only [badChosen, Finset.sum_filter] using h

theorem bad_chosen_pivot_mass_mean
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ i : C, ((∑ v ∈ badChosenPivot R c (i, false), w v) +
                (∑ v ∈ badChosenPivot R c (i, true), w v))) / 10 ≤
      (∑ v ∈ bad R c, w v) / 5 := by
  classical
  have h := weighted_assignment_two (bad R c) w hw
    (fun v k => selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)
    (fun v hv => bad_selected_pivot_two R c hSymm hTF hcycle hv)
  simpa only [badChosenPivot, Finset.sum_filter] using h

end
end MathFleetC5Incidence

namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def fullClass (k : K) : Finset W := twin R c k.1 ∪ twin R c (k.1 + 2)

def literalSet : Finset W := Finset.univ.image c

def extraTwins : Finset W := Finset.univ.filter (fun v =>
  (∃ i : C, v ∈ twin R c i) ∧ v ∉ literalSet c)

def endpoint (k : K) : C := if k.2 then k.1 else k.1 + 2

theorem plus_two_ne : ∀ i : C, i ≠ i + 2 := by decide

theorem pivot_not_index_full :
    ∀ k : K, pivot k ≠ k.1 ∧ pivot k ≠ k.1 + 2 := by decide

theorem pivot_cross_endpoint :
    ∀ k : K, ∀ i ∈ full k, pivot k ∈ pat i → i = endpoint k := by decide

theorem fullClass_index {k : K} {v : W} (hv : v ∈ fullClass R c k) :
    ∃ i ∈ full k, v ∈ twin R c i := by
  rcases Finset.mem_union.mp hv with h | h
  · exact ⟨k.1, by simp [full], h⟩
  · exact ⟨k.1 + 2, by simp [full], h⟩

theorem full_mass (w : W → ℝ) (k : K) :
    (∑ v ∈ fullClass R c k, w v) =
      (∑ v ∈ twin R c k.1, w v) + (∑ v ∈ twin R c (k.1 + 2), w v) := by
  exact Finset.sum_union (twin_classes_disjoint R c (plus_two_ne k.1))

theorem fullClass_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (k : K) : ∀ x ∈ fullClass R c k, ∀ y ∈ fullClass R c k, ¬ R x y :=
  twin_union_independent R c hSymm hTF k.1

theorem full_chosen_disjoint (k : K) :
    Disjoint (fullClass R c k) (badChosen R c k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hb
  obtain ⟨i, _, hi⟩ := fullClass_index R c hv
  exact Finset.disjoint_left.mp (bad_disjoint_twin R c i)
    (Finset.mem_filter.mp hb).1 hi

theorem pivot_not_fullClass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (k : K) : c (pivot k) ∉ fullClass R c k := by
  intro hv
  have hp := literal_mem_twin R c hcycle (pivot k)
  rcases Finset.mem_union.mp hv with h | h
  · exact Finset.disjoint_left.mp
      (twin_classes_disjoint R c (pivot_not_index_full k).1) hp h
  · exact Finset.disjoint_left.mp
      (twin_classes_disjoint R c (pivot_not_index_full k).2) hp h

theorem pivot_not_badChosen
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (k : K) : c (pivot k) ∉ badChosen R c k := by
  intro hb
  exact literal_not_bad R c hcycle (pivot k) (Finset.mem_filter.mp hb).1

theorem bad_to_full_subset_extra
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (fullClass R c k).filter (R b) ⊆ extraTwins R c := by
  intro v hv
  obtain ⟨hvF, hbv⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hiFull, hiTwin⟩ := fullClass_index R c hvF
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ⟨⟨i, hiTwin⟩, ?_⟩⟩
  intro hvLit
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvLit
  subst v
  have heq : j = i := by
    apply pat_injective
    exact ((twin_mem R c).mp (literal_mem_twin R c hcycle j)).symm.trans
      ((twin_mem R c).mp hiTwin)
  subst j
  exact selected_no_full_neighbor R c (Finset.mem_filter.mp hb).2 hiFull hbv

theorem bad_to_full_mass_le
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (∑ x ∈ fullClass R c k, if R b x then w x else 0) ≤
      ∑ x ∈ extraTwins R c, w x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (bad_to_full_subset_extra R c hcycle hb) (fun v _ _ => hw v)

theorem pivot_to_full_subset_endpoint
    (hSymm : ∀ x y, R x y → R y x)
    (k : K) :
    (fullClass R c k).filter (R (c (pivot k))) ⊆ twin R c (endpoint k) := by
  intro v hv
  obtain ⟨hvF, hpv⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hiFull, hiTwin⟩ := fullClass_index R c hvF
  have hpi : pivot k ∈ pat i := by
    rw [← (twin_mem R c).mp hiTwin]
    exact (pattern_mem R c).mpr (hSymm _ _ hpv)
  have heq := pivot_cross_endpoint k i hiFull hpi
  simpa only [heq] using hiTwin

theorem pivot_to_full_mass_le
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (k : K) :
    (∑ x ∈ fullClass R c k, if R (c (pivot k)) x then w x else 0) ≤
      ∑ x ∈ twin R c (endpoint k), w x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (pivot_to_full_subset_endpoint R c hSymm k) (fun v _ _ => hw v)

theorem pivot_to_bad_mass_eq
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (k : K) :
    (∑ b ∈ badChosen R c k, if R (c (pivot k)) b then w b else 0) =
      ∑ b ∈ badChosenPivot R c k, w b := by
  rw [← Finset.sum_filter]
  have heq : (badChosen R c k).filter (R (c (pivot k))) = badChosenPivot R c k := by
    ext v
    simp only [badChosen, badChosenPivot, Finset.mem_filter, pattern_mem]
    constructor
    · rintro ⟨⟨hb, hs⟩, hr⟩
      exact ⟨hb, hs, hSymm _ _ hr⟩
    · rintro ⟨hb, hs, hr⟩
      exact ⟨⟨hb, hs⟩, hSymm _ _ hr⟩
  rw [heq]

end
end MathFleetC5Incidence


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

theorem class_partition_mass (w : W → ℝ) (hsum : (∑ v, w v) = 1) :
    (∑ i : C, ∑ v ∈ twin R c i, w v) = 1 - ∑ v ∈ bad R c, w v := by
  classical
  have hrow (i : C) : (∑ v ∈ twin R c i, w v) =
      ∑ v : W, if pattern R c v = pat i then w v else 0 := by
    unfold twin
    rw [Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun v : W => v ∉ bad R c)) = (bad R c)ᶜ := by
    ext v
    simp
  have hsumc : (∑ i : C, ∑ v ∈ twin R c i, w v) =
      ∑ v ∈ (bad R c)ᶜ, w v := by
    simp_rw [hrow]
    rw [Finset.sum_comm, ← hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hb : v ∈ bad R c
    · have hn := (bad_mem R c).mp hb
      simp [hn, hb]
    · obtain ⟨j, hj⟩ : ∃ j : C, pattern R c v = pat j := by
        by_contra hn
        push_neg at hn
        exact hb ((bad_mem R c).mpr hn)
      have heq (i : C) : (pattern R c v = pat i) ↔ i = j := by
        constructor
        · intro hi
          exact pat_injective i j (hi.symm.trans hj)
        · intro hi
          subst i
          exact hj
      simp [heq, hb]
  have htot := Finset.sum_compl_add_sum (bad R c) w
  rw [hsum] at htot
  linarith only [hsumc, htot]

end
end MathFleetC5Incidence


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

theorem pivot_literal_mass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (j : C) :
    (∑ v ∈ twin R c j, w v) - (∑ v ∈ extraTwins R c, w v) ≤ w (c j) := by
  classical
  have hmem := literal_mem_twin R c hcycle j
  have hsub : (twin R c j).erase (c j) ⊆ extraTwins R c := by
    intro v hv
    have hvne := (Finset.mem_erase.mp hv).1
    have hvt := (Finset.mem_erase.mp hv).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨⟨j, hvt⟩, ?_⟩⟩
    intro hlit
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hlit
    have hkt : v ∈ twin R c k := hk ▸ literal_mem_twin R c hcycle k
    have heq : k = j := pat_injective k j
      (((twin_mem R c).mp hkt).symm.trans ((twin_mem R c).mp hvt))
    exact hvne (hk.symm.trans (congrArg c heq))
  have he := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
  have hs := Finset.sum_erase_add (twin R c j) w hmem
  linarith only [he, hs]

end
end MathFleetC5Incidence
