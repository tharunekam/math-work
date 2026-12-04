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


namespace MathFleetC5Clip

abbrev V := Fin 5

theorem sum_fin5 (f : V → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset V) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

noncomputable def pairSlack (y : V → ℝ) (i : V) : ℝ :=
  2 / 5 - y i - y (i + 2)

theorem pair_slack_nonneg (y : V → ℝ)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    0 ≤ pairSlack y i := by
  unfold pairSlack
  linarith only [hind i]

theorem pair_slack_sum (y : V → ℝ) (e : ℝ) (hsum : (∑ i, y i) = 1 - e) :
    (∑ i, pairSlack y i) = 2 * e := by
  rw [sum_fin5] at hsum ⊢
  change (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) +
    (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) +
    (2 / 5 - y 4 - y 1) = 2 * e
  linarith only [hsum]

theorem class_mass_shift (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (i : V) :
    y i - 1 / 5 = pairSlack y (i + 1) + pairSlack y (i + 2) - e := by
  rw [sum_fin5] at hsum
  fin_cases i
  · change y 0 - 1 / 5 = (2 / 5 - y 1 - y 3) + (2 / 5 - y 2 - y 4) - e
    linarith only [hsum]
  · change y 1 - 1 / 5 = (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) - e
    linarith only [hsum]
  · change y 2 - 1 / 5 = (2 / 5 - y 3 - y 0) + (2 / 5 - y 4 - y 1) - e
    linarith only [hsum]
  · change y 3 - 1 / 5 = (2 / 5 - y 4 - y 1) + (2 / 5 - y 0 - y 2) - e
    linarith only [hsum]
  · change y 4 - 1 / 5 = (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) - e
    linarith only [hsum]

theorem class_mass_clip (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    |y i - 1 / 5| ≤ e := by
  have h0 : y 0 + y 2 ≤ 2 / 5 := hind 0
  have h1 : y 1 + y 3 ≤ 2 / 5 := hind 1
  have h2 : y 2 + y 4 ≤ 2 / 5 := hind 2
  have h3 : y 3 + y 0 ≤ 2 / 5 := hind 3
  have h4 : y 4 + y 1 ≤ 2 / 5 := hind 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change |y 0 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 1 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 2 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 3 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 4 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]

theorem product_remainder (x y a b u v : ℝ)
    (hx : |x - a| ≤ u) (hy : |y - b| ≤ v) :
    |x * y - a * b - a * (y - b) - b * (x - a)| ≤ u * v := by
  have h : x * y - a * b - a * (y - b) - b * (x - a) = (x - a) * (y - b) := by ring
  rw [h, abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem class_pair_remainder (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i j : V) :
    |y i * y j - 1 / 25 - ((y i - 1 / 5) + (y j - 1 / 5)) / 5| ≤ e ^ 2 := by
  have hb := product_remainder (y i) (y j) (1 / 5) (1 / 5) e e
    (class_mass_clip y e hsum hind i) (class_mass_clip y e hsum hind j)
  convert hb using 1 <;> ring_nf

theorem bad_class_remainder (y : V → ℝ) (e b : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (hb : 0 ≤ b) (i : V) :
    |b * y i - b / 5| ≤ b * e := by
  have h : b * y i - b / 5 = b * (y i - 1 / 5) := by ring
  rw [h, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (class_mass_clip y e hsum hind i) hb

theorem sum_bad_class_remainder {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (e : ℝ) (hsumBad : (∑ j, b j) = e)
    (y : V → ℝ) (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (f : ι → V) :
    (∑ j, |b j * y (f j) - b j / 5|) ≤ e ^ 2 := by
  calc
    _ ≤ ∑ j, b j * e :=
      Finset.sum_le_sum (fun j _ => bad_class_remainder y e (b j) hsum hind (hb j) (f j))
    _ = e ^ 2 := by rw [← Finset.sum_mul, hsumBad]; ring

end MathFleetC5Clip


namespace MathFleetC5Clip

noncomputable def pairMass (y : V → ℝ) (i : V) : ℝ := y i + y (i + 2)

noncomputable def endpointMass (y : V → ℝ) (i : V) (b : Bool) : ℝ :=
  match b with
  | false => y (i + 2)
  | true => y i

noncomputable def mean10 (f : V → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

theorem mean10_mono (f g : V → Bool → ℝ) (hle : ∀ i b, f i b ≤ g i b) :
    mean10 f ≤ mean10 g := by
  unfold mean10
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun i _ => add_le_add (hle i false) (hle i true))

theorem mean10_affine (base z zp : V → Bool → ℝ) (a b c : ℝ) :
    mean10 (fun i k => base i k - a * z i k + b * zp i k + c) =
      mean10 base - a * mean10 z + b * mean10 zp + c := by
  unfold mean10
  simp only [sum_fin5]
  ring

theorem ten_base_mean (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) :
    mean10 (fun i b => 2 * (1 / 2 - pairMass y i) * endpointMass y i b) =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 := by
  have hsl := pair_slack_sum y e hsum
  have hterm (i : V) :
      2 * (1 / 2 - pairMass y i) * endpointMass y i false +
        2 * (1 / 2 - pairMass y i) * endpointMass y i true =
          2 * (1 / 25 + (3 / 10) * pairSlack y i - (pairSlack y i) ^ 2) := by
    unfold pairMass endpointMass pairSlack
    ring
  unfold mean10
  simp only [hterm, sum_fin5] at hsl ⊢
  nlinarith only [hsl]

theorem ten_witness_feasible (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hemax : e ≤ 1 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (3 * e + 2 * tau - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 2 * e) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + (2 * tau * e + e ^ 2) := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have htz := mul_nonneg htau (sub_nonneg.mpr (hze i b))
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (add_nonneg he (hz0 i b))
    dsimp [base]
    nlinarith only [hcost i b, hzy, htz, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ha : 0 ≤ (2 : ℝ) / 5 - 2 * e := by linarith only [hemax]
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ ha
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem exists_ten_cost_le (cost : V → Bool → ℝ) (t : ℝ)
    (hmean : mean10 cost ≤ t) : ∃ i b, cost i b ≤ t := by
  by_contra h
  push_neg at h
  unfold mean10 at hmean
  rw [sum_fin5] at hmean
  linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
    h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]

theorem ten_witness_sparse (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hemax : e ≤ 1 / 5 := by linarith only [hsmall, htau]
  have h := ten_cost_mean_upper y e tau hsum hind he htau hemax
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hprod := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hsmall)
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip


namespace MathFleetC5Clip

theorem ten_witness_feasible_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (13 * e / 5 + 6 * tau / 5 - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 3 * e - 2 * tau) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + 0 := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (hz0 i b)
    dsimp [base]
    nlinarith only [hcost i b, hzy, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ hprice
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem ten_witness_sparse_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau := by linarith only [hsmall, he, htau]
  have h := ten_cost_mean_upper_sharp y e tau hsum hind he hprice
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hsmall' : 13 * e / 5 + 6 * tau / 5 - 2 / 25 ≤ 0 := by linarith only [hsmall]
  have hprod := mul_nonpos_of_nonneg_of_nonpos he hsmall'
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip


namespace MathFleetC5Energy

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def cross {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

noncomputable def onSet {V : Type} [DecidableEq V]
    (w : V → ℝ) (S : Finset V) : V → ℝ :=
  fun x => if x ∈ S then w x else 0

theorem cross_add_left {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G (fun x => f x + g x) h = cross G f h + cross G g h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then (f x + g x) * h y else 0) =
      (if G.Adj x y then f x * h y else 0) +
        (if G.Adj x y then g x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_add_right {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G f (fun x => g x + h x) = cross G f g + cross G f h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then f x * (g y + h y) else 0) =
      (if G.Adj x y then f x * g y else 0) +
        (if G.Adj x y then f x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_swap {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : cross G f g = cross G g f := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos hxy.symm, mul_comm]
  · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]

theorem cross_onSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → ℝ) (S T : Finset V) :
    cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, f x * (∑ y ∈ T, if G.Adj x y then g y else 0) := by
  classical
  have hout : cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, ∑ y : V,
        if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x hx hxs
    apply Finset.sum_eq_zero
    intro y hy
    simp only [onSet, if_neg hxs, zero_mul, ite_self]
  rw [hout]
  apply Finset.sum_congr rfl
  intro x hx
  have hin : (∑ y : V, if G.Adj x y then onSet f S x * onSet g T y else 0) =
      ∑ y ∈ T, if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y hy hyt
    simp only [onSet, if_neg hyt, mul_zero, ite_self]
  rw [hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : G.Adj x y <;> simp [onSet, hx, hy, hxy]

theorem restricted_energy_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (F B : Finset V) (p : V) (r y τ z z_p : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ r)
    (hdis : ∀ x ∈ F, x ∉ B) (hpF : p ∉ F) (hpB : p ∉ B)
    (hind : ∀ x ∈ F, ∀ u ∈ F, ¬ G.Adj x u)
    (hmB : (∑ b ∈ B, w b) = z)
    (hBF : ∀ b ∈ B, (∑ x ∈ F, if G.Adj b x then w x else 0) ≤ τ)
    (hpFrow : (∑ x ∈ F, if G.Adj p x then w x else 0) ≤ y)
    (hpBrow : (∑ b ∈ B, if G.Adj p b then w b else 0) ≤ z_p) :
    (∑ x : V, ∑ u : V, if G.Adj x u then
      (if x ∈ F ∪ B then w x else if x = p then r else 0) *
      (if u ∈ F ∪ B then w u else if u = p then r else 0) else 0) ≤
      2 * r * y + 2 * τ * z + 2 * r * z_p + z ^ 2 := by
  classical
  let f := onSet w F
  let b := onSet w B
  let c := onSet (fun _ : V => r) ({p} : Finset V)
  have hsplit : (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) =
      (fun x => (f x + b x) + c x) := by
    funext x
    by_cases hxF : x ∈ F
    · have hxB := hdis x hxF
      have hxp : x ≠ p := fun he => hpF (he ▸ hxF)
      simp [f, b, c, onSet, hxF, hxB, hxp]
    · by_cases hxB : x ∈ B
      · have hxp : x ≠ p := fun he => hpB (he ▸ hxB)
        simp [f, b, c, onSet, hxF, hxB, hxp]
      · by_cases hxp : x = p
        · subst x
          simp [f, b, c, onSet, hpF, hpB]
        · simp [f, b, c, onSet, hxF, hxB, hxp]
  have hff : cross G f f = 0 := by
    have he := cross_onSet G w w F F
    change cross G f f = _ at he
    rw [he]
    apply Finset.sum_eq_zero
    intro x hx
    have hi : (∑ u ∈ F, if G.Adj x u then w u else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [if_neg (hind x hx u hu)]
    rw [hi, mul_zero]
  have hbf : cross G b f ≤ z * τ := by
    have he := cross_onSet G w w B F
    change cross G b f = _ at he
    rw [he]
    calc
      _ ≤ ∑ i ∈ B, w i * τ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (hBF i hi) (hw i))
      _ = z * τ := by rw [← Finset.sum_mul, hmB]
  have hbb : cross G b b ≤ z ^ 2 := by
    have he := cross_onSet G w w B B
    change cross G b b = _ at he
    rw [he]
    have hrow : ∀ i : V, (∑ u ∈ B, if G.Adj i u then w u else 0) ≤ z := by
      intro i
      rw [← hmB]
      apply Finset.sum_le_sum
      intro u hu
      by_cases h : G.Adj i u
      · simp [h]
      · simp [h, hw u]
    calc
      _ ≤ ∑ i ∈ B, w i * z := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (hw i))
      _ = z ^ 2 := by rw [← Finset.sum_mul, hmB]; ring
  have hcf : cross G c f ≤ r * y := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) F
    change cross G c f = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpFrow hr
  have hcb : cross G c b ≤ r * z_p := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) B
    change cross G c b = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpBrow hr
  have hcc : cross G c c = 0 := by
    have he := cross_onSet G (fun _ : V => r) (fun _ : V => r)
      ({p} : Finset V) ({p} : Finset V)
    change cross G c c = _ at he
    rw [he]
    simp [G.loopless.irrefl]
  have hfb := cross_swap G f b
  have hfc := cross_swap G f c
  have hbc := cross_swap G b c
  change cross G
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0)
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) ≤ _
  rw [hsplit]
  simp only [cross_add_left, cross_add_right]
  nlinarith only [hff, hbf, hbb, hcf, hcb, hcc, hfb, hfc, hbc]

end MathFleetC5Energy


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators

theorem near_cycle_sparse_mask {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : C → W)
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hcycle : ∀ i j : C, G.Adj (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : (∑ v, w v) = 1)
    (hind : ∀ T : Finset W, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ v ∈ T, w v) ≤ 2 / 5)
    (hregion : 13 * (∑ v ∈ bad G.Adj c, w v) +
      6 * (∑ v ∈ extraTwins G.Adj c, w v) ≤ 2 / 5) :
    ∃ (I : Finset W) (j : W), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
      let f := fun v => if v ∈ I then w v else if v = j then
        1 / 2 - (∑ u ∈ I, w u) else 0
      25 * (∑ x : W, ∑ u : W, if G.Adj x u then f x * f u else 0) ≤ 1 := by
  let y : C → ℝ := fun i => ∑ v ∈ twin G.Adj c i, w v
  let e : ℝ := ∑ v ∈ bad G.Adj c, w v
  let tau : ℝ := ∑ v ∈ extraTwins G.Adj c, w v
  let F : K → Finset W := fullClass G.Adj c
  let B : K → Finset W := badChosen G.Adj c
  let Mask : K → Finset W := fun k => F k ∪ B k
  let p : K → W := fun k => c (pivot k)
  let z : C → Bool → ℝ := fun i b => ∑ v ∈ B (i,b), w v
  let zp : C → Bool → ℝ := fun i b => ∑ v ∈ badChosenPivot G.Adj c (i,b), w v
  let r : C → Bool → ℝ := fun i b => 1 / 2 - MathFleetC5Clip.pairMass y i - z i b
  let f : C → Bool → W → ℝ := fun i b v =>
    if v ∈ Mask (i,b) then w v else if v = p (i,b) then r i b else 0
  let cost : C → Bool → ℝ := fun i b =>
    ∑ x : W, ∑ v : W, if G.Adj x v then f i b x * f i b v else 0
  have hsym : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have he : 0 ≤ e := Finset.sum_nonneg (fun v _ => hw v)
  have ht : 0 ≤ tau := Finset.sum_nonneg (fun v _ => hw v)
  have hy : (∑ i, y i) = 1 - e := class_partition_mass G.Adj c w hsum
  have hpair : ∀ i : C, y i + y (i + 2) ≤ 2 / 5 := by
    intro i
    have h := hind (F (i,false)) (fullClass_independent G.Adj c hsym hTF (i,false))
    change (∑ v ∈ fullClass G.Adj c (i,false), w v) ≤ 2 / 5 at h
    rw [full_mass] at h
    exact h
  have hdis (k : K) : Disjoint (F k) (B k) := full_chosen_disjoint G.Adj c k
  have hm (i : C) (b : Bool) :
      (∑ v ∈ Mask (i,b), w v) = MathFleetC5Clip.pairMass y i + z i b := by
    change (∑ v ∈ F (i,b) ∪ B (i,b), w v) = _
    rw [Finset.sum_union (hdis (i,b))]
    change (∑ v ∈ fullClass G.Adj c (i,b), w v) + z i b = _
    rw [full_mass] <;> rfl
  have hz0 (i : C) (b : Bool) : 0 ≤ z i b := Finset.sum_nonneg (fun v _ => hw v)
  have hzle (i : C) (b : Bool) : z i b ≤ e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hw v)
  have hzp0 (i : C) (b : Bool) : 0 ≤ zp i b := Finset.sum_nonneg (fun v _ => hw v)
  have hfeas (i : C) (b : Bool) : 0 ≤ r i b ∧ r i b ≤ w (p (i,b)) :=
    MathFleetC5Clip.ten_witness_feasible_sharp y e tau hy hpair he ht hregion i
      (pivot (i,b)) (z i b) (w (p (i,b))) (hz0 i b) (hzle i b)
      (pivot_literal_mass G.Adj c hcycle w hw (pivot (i,b)))
  have hmeanZ : 3 * e / 5 ≤ MathFleetC5Clip.mean10 z :=
    bad_chosen_mass_mean G.Adj c hsym hTF hcycle w hw
  have hmeanP : MathFleetC5Clip.mean10 zp ≤ e / 5 :=
    bad_chosen_pivot_mass_mean G.Adj c hsym hTF hcycle w hw
  have hcost (i : C) (b : Bool) : cost i b ≤
      2 * (1 / 2 - MathFleetC5Clip.pairMass y i) * MathFleetC5Clip.endpointMass y i b -
        2 * z i b * MathFleetC5Clip.endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2 := by
    have hyend : y (endpoint (i,b)) = MathFleetC5Clip.endpointMass y i b := by
      cases b <;> rfl
    have hE := MathFleetC5Energy.restricted_energy_bound G w (F (i,b)) (B (i,b))
      (p (i,b)) (r i b) (y (endpoint (i,b))) tau (z i b) (zp i b)
      hw (hfeas i b).1 (fun _ hx => Finset.disjoint_left.mp (hdis (i,b)) hx)
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
      (fullClass_independent G.Adj c hsym hTF (i,b)) rfl
      (fun _ hb => bad_to_full_mass_le G.Adj c hcycle w hw hb)
      (pivot_to_full_mass_le G.Adj c hsym w hw (i,b))
      (le_of_eq (pivot_to_bad_mass_eq G.Adj c hsym w (i,b)))
    change cost i b ≤ 2 * r i b * y (endpoint (i,b)) +
      2 * tau * z i b + 2 * r i b * zp i b + (z i b)^2 at hE
    rw [hyend] at hE
    have hrmax : r i b ≤ 1 / 10 + 2 * e := by
      have h1 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair i)).1
      have h2 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair (i+2))).1
      dsimp only [r, MathFleetC5Clip.pairMass]
      linarith only [h1, h2, hz0 i b]
    have hbnd := mul_le_mul_of_nonneg_right hrmax (hzp0 i b)
    dsimp only [r] at hE hbnd
    nlinarith only [hE, hbnd]
  obtain ⟨i,b,hcost'⟩ := MathFleetC5Clip.ten_witness_sparse_sharp y e tau hy hpair he ht
    hregion z zp cost hz0 hzle hmeanZ hmeanP hcost
  have hnot : p (i,b) ∉ Mask (i,b) := by
    exact fun hx => (Finset.mem_union.mp hx).elim
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
  have hrid : 1 / 2 - (∑ v ∈ Mask (i,b), w v) = r i b := by
    rw [hm]
    dsimp only [r]
    ring
  refine ⟨Mask (i,b), p (i,b), hnot, ?_, ?_, ?_⟩
  · have hn := (hfeas i b).1
    linarith only [hrid, hn]
  · rw [hrid]
    exact (hfeas i b).2
  · dsimp only
    rw [hrid]
    change 25 * cost i b ≤ 1
    linarith only [hcost']

end
end MathFleetC5Incidence

namespace MathFleetC5Clip

theorem mean10_four_terms (a b c d : V → Bool → ℝ) (x y z : ℝ) :
    mean10 (fun i k => a i k - x * b i k + y * c i k + z * d i k) =
      mean10 a - x * mean10 b + y * mean10 c + z * mean10 d := by
  unfold mean10
  simp only [sum_fin5]
  ring

theorem literal_ten_sparse (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (he : 0 ≤ e) (ht : 0 ≤ tau)
    (hregion : e + tau ≤ 1 / 20) (hymin : ∀ i, 9 / 50 ≤ y i)
    (z zp t cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hzle : ∀ i b, z i b ≤ e)
    (ht0 : ∀ i b, 0 ≤ t i b)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hmeanT : mean10 t = 2 * tau / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
      2 * z i b * endpointMass y i b + 2 * t i b * z i b +
      (7 / 25) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpnt (i : V) (b : Bool) : cost i b ≤
      base i b - (9 / 25 - e) * z i b +
        (7 / 25) * zp i b + (2 * e) * t i b := by
    have hmin : 9 / 50 ≤ endpointMass y i b := by
      cases b
      · exact hymin (i + 2)
      · exact hymin i
    have h1 := mul_le_mul_of_nonneg_left hmin (hz0 i b)
    have h2 := mul_le_mul_of_nonneg_left (hzle i b) (ht0 i b)
    have h3 := mul_le_mul_of_nonneg_left (hzle i b) (hz0 i b)
    dsimp only [base]
    nlinarith only [hcost i b, h1, h2, h3]
  have hm := mean10_mono cost _ hpnt
  rw [mean10_four_terms, hmeanT] at hm
  have hb : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hb] at hm
  have hss : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ (9 : ℝ) / 25 - e := by linarith only [ht, hregion]
  have hz := mul_le_mul_of_nonneg_left hmeanZ hc
  have hreg := mul_le_mul_of_nonneg_left hregion he
  apply exists_ten_cost_le cost
  nlinarith only [hm, hz, hmeanP, hreg, hss, sq_nonneg e]

end MathFleetC5Clip

namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def fullExtra (k : K) : Finset W :=
  (extraTwins R c).filter (fun v => v ∈ fullClass R c k)

theorem full_extra_count {v : W} (hv : v ∈ extraTwins R c) :
    (Finset.univ.filter (fun k : K => v ∈ fullClass R c k)).card = 4 := by
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hv).2.1
  have heq : Finset.univ.filter (fun k : K => v ∈ fullClass R c k) =
      Finset.univ.filter (fun k : K => j ∈ full k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i, hi, hvi⟩ := fullClass_index R c h
      have hij : i = j := pat_injective i j
        (((twin_mem R c).mp hvi).symm.trans ((twin_mem R c).mp hj))
      exact hij ▸ hi
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.mem_union_left _ (h ▸ hj)
      · have hj' : j = k.1 + 2 := Finset.mem_singleton.mp h
        exact Finset.mem_union_right _ (hj' ▸ hj)
  rw [heq, literal_full_count]

theorem full_extra_mean (w : W → ℝ) :
    MathFleetC5Clip.mean10 (fun i b => ∑ v ∈ fullExtra R c (i,b), w v) =
      2 * (∑ v ∈ extraTwins R c, w v) / 5 := by
  classical
  have h := weighted_assignment_count (extraTwins R c) w
    (fun v k => v ∈ fullClass R c k)
  have heq : (∑ v ∈ extraTwins R c,
      ((Finset.univ.filter (fun k : K => v ∈ fullClass R c k)).card : ℝ) * w v) =
      4 * ∑ v ∈ extraTwins R c, w v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [full_extra_count R c hv]
    norm_num
  rw [heq, assignment_sum_as_ten] at h
  unfold MathFleetC5Clip.mean10 fullExtra
  simp only [Finset.sum_filter]
  linarith only [h]

theorem bad_to_full_extra_mass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (∑ x ∈ fullClass R c k, if R b x then w x else 0) ≤
      ∑ x ∈ fullExtra R c k, w x := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hw v)
  intro v hv
  exact Finset.mem_filter.mpr
    ⟨bad_to_full_subset_extra R c hcycle hb hv, (Finset.mem_filter.mp hv).1⟩

end
end MathFleetC5Incidence

namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

theorem literal_cycle_sparse_mask {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : C → W)
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hcycle : ∀ i j : C, G.Adj (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : (∑ v, w v) = 1)
    (hind : ∀ T : Finset W, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ v ∈ T, w v) ≤ 2 / 5)
    (hliteral : ∀ i, 9 / 50 ≤ w (c i))
    (houtside : (∑ v ∈ (literalSet c)ᶜ, w v) ≤ 1 / 20) :
    ∃ (I : Finset W) (j : W), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
      let f := fun v => if v ∈ I then w v else if v = j then
        1 / 2 - (∑ u ∈ I, w u) else 0
      25 * (∑ x : W, ∑ u : W, if G.Adj x u then f x * f u else 0) ≤ 1 := by
  let y : C → ℝ := fun i => ∑ v ∈ twin G.Adj c i, w v
  let e : ℝ := ∑ v ∈ bad G.Adj c, w v
  let tau : ℝ := ∑ v ∈ extraTwins G.Adj c, w v
  let t : C → Bool → ℝ := fun i b => ∑ v ∈ fullExtra G.Adj c (i,b), w v
  let F : K → Finset W := fullClass G.Adj c
  let B : K → Finset W := badChosen G.Adj c
  let Mask : K → Finset W := fun k => F k ∪ B k
  let p : K → W := fun k => c (pivot k)
  let z : C → Bool → ℝ := fun i b => ∑ v ∈ B (i,b), w v
  let zp : C → Bool → ℝ := fun i b => ∑ v ∈ badChosenPivot G.Adj c (i,b), w v
  let r : C → Bool → ℝ := fun i b => 1 / 2 - MathFleetC5Clip.pairMass y i - z i b
  let f : C → Bool → W → ℝ := fun i b v =>
    if v ∈ Mask (i,b) then w v else if v = p (i,b) then r i b else 0
  let cost : C → Bool → ℝ := fun i b =>
    ∑ x : W, ∑ v : W, if G.Adj x v then f i b x * f i b v else 0
  have hsym : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have he : 0 ≤ e := Finset.sum_nonneg (fun v _ => hw v)
  have ht : 0 ≤ tau := Finset.sum_nonneg (fun v _ => hw v)
  have hregion : e + tau ≤ 1 / 20 := by
    have hd : Disjoint (bad G.Adj c) (extraTwins G.Adj c) := by
      apply Finset.disjoint_left.mpr
      intro v hb ht'
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ht').2.1
      exact (bad_mem G.Adj c).mp hb i ((twin_mem G.Adj c).mp hi)
    have hsub : bad G.Adj c ∪ extraTwins G.Adj c ⊆ (literalSet c)ᶜ := by
      intro v hv
      apply Finset.mem_compl.mpr
      rcases Finset.mem_union.mp hv with hb | htw
      · intro h
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        subst v
        exact (bad_mem G.Adj c).mp hb i
          ((twin_mem G.Adj c).mp (literal_mem_twin G.Adj c hcycle i))
      · exact (Finset.mem_filter.mp htw).2.2
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun v _ _ => hw v)
    rw [Finset.sum_union hd] at hh
    exact le_trans hh houtside
  have hymin (i : C) : 9 / 50 ≤ y i := by
    have h := Finset.single_le_sum (fun x _ => hw x) (literal_mem_twin G.Adj c hcycle i)
    exact le_trans (hliteral i) h
  have ht0 (i : C) (b : Bool) : 0 ≤ t i b := Finset.sum_nonneg (fun v _ => hw v)
  have hmeanT : MathFleetC5Clip.mean10 t = 2 * tau / 5 := full_extra_mean G.Adj c w
  have hy : (∑ i, y i) = 1 - e := class_partition_mass G.Adj c w hsum
  have hpair : ∀ i : C, y i + y (i + 2) ≤ 2 / 5 := by
    intro i
    have h := hind (F (i,false)) (fullClass_independent G.Adj c hsym hTF (i,false))
    change (∑ v ∈ fullClass G.Adj c (i,false), w v) ≤ 2 / 5 at h
    rw [full_mass] at h
    exact h
  have hdis (k : K) : Disjoint (F k) (B k) := full_chosen_disjoint G.Adj c k
  have hm (i : C) (b : Bool) :
      (∑ v ∈ Mask (i,b), w v) = MathFleetC5Clip.pairMass y i + z i b := by
    change (∑ v ∈ F (i,b) ∪ B (i,b), w v) = _
    rw [Finset.sum_union (hdis (i,b))]
    change (∑ v ∈ fullClass G.Adj c (i,b), w v) + z i b = _
    rw [full_mass] <;> rfl
  have hz0 (i : C) (b : Bool) : 0 ≤ z i b := Finset.sum_nonneg (fun v _ => hw v)
  have hzle (i : C) (b : Bool) : z i b ≤ e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hw v)
  have hzp0 (i : C) (b : Bool) : 0 ≤ zp i b := Finset.sum_nonneg (fun v _ => hw v)
  have hrmax (i : C) (b : Bool) : r i b ≤ 7 / 50 := by
    dsimp only [r, MathFleetC5Clip.pairMass]
    linarith only [hymin i, hymin (i + 2), hz0 i b]
  have hfeas (i : C) (b : Bool) : 0 ≤ r i b ∧ r i b ≤ w (p (i,b)) := by
    constructor
    · dsimp only [r, MathFleetC5Clip.pairMass]
      linarith only [hpair i, hzle i b, hregion, ht]
    · change r i b ≤ w (c (pivot (i,b)))
      linarith only [hrmax i b, hliteral (pivot (i,b))]
  have hmeanZ : 3 * e / 5 ≤ MathFleetC5Clip.mean10 z :=
    bad_chosen_mass_mean G.Adj c hsym hTF hcycle w hw
  have hmeanP : MathFleetC5Clip.mean10 zp ≤ e / 5 :=
    bad_chosen_pivot_mass_mean G.Adj c hsym hTF hcycle w hw
  have hcost (i : C) (b : Bool) : cost i b ≤
      2 * (1 / 2 - MathFleetC5Clip.pairMass y i) * MathFleetC5Clip.endpointMass y i b -
        2 * z i b * MathFleetC5Clip.endpointMass y i b + 2 * t i b * z i b +
        (7 / 25) * zp i b + (z i b) ^ 2 := by
    have hyend : y (endpoint (i,b)) = MathFleetC5Clip.endpointMass y i b := by
      cases b <;> rfl
    have hE := MathFleetC5Energy.restricted_energy_bound G w (F (i,b)) (B (i,b))
      (p (i,b)) (r i b) (y (endpoint (i,b))) (t i b) (z i b) (zp i b)
      hw (hfeas i b).1 (fun _ hx => Finset.disjoint_left.mp (hdis (i,b)) hx)
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
      (fullClass_independent G.Adj c hsym hTF (i,b)) rfl
      (fun _ hb => bad_to_full_extra_mass G.Adj c hcycle w hw hb)
      (pivot_to_full_mass_le G.Adj c hsym w hw (i,b))
      (le_of_eq (pivot_to_bad_mass_eq G.Adj c hsym w (i,b)))
    change cost i b ≤ 2 * r i b * y (endpoint (i,b)) +
      2 * t i b * z i b + 2 * r i b * zp i b + (z i b)^2 at hE
    rw [hyend] at hE
    have hbnd := mul_le_mul_of_nonneg_right (hrmax i b) (hzp0 i b)
    dsimp only [r] at hE hbnd
    nlinarith only [hE, hbnd]
  obtain ⟨i,b,hcost'⟩ := MathFleetC5Clip.literal_ten_sparse y e tau hy he ht
    hregion hymin z zp t cost hz0 hzle ht0 hmeanZ hmeanP hmeanT hcost
  have hnot : p (i,b) ∉ Mask (i,b) := by
    exact fun hx => (Finset.mem_union.mp hx).elim
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
  have hrid : 1 / 2 - (∑ v ∈ Mask (i,b), w v) = r i b := by
    rw [hm]
    dsimp only [r]
    ring
  refine ⟨Mask (i,b), p (i,b), hnot, ?_, ?_, ?_⟩
  · have hn := (hfeas i b).1
    linarith only [hrid, hn]
  · rw [hrid]
    exact (hfeas i b).2
  · dsimp only
    rw [hrid]
    change 25 * cost i b ≤ 1
    linarith only [hcost']

end
end MathFleetC5Incidence
