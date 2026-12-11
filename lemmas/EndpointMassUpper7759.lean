import lemmas.EndpointWeightCore7759

/-!
# A finite upper bound for the canonical endpoint sum

Every positively weighted label through `N` gives a distinct pair consisting of
a lower mark through `N` and an upper mark through `2*N`. Summing the lower-end
weights over that rectangle proves the upper half of the W96/6b31 finite
endpoint sandwich, using the unchanged mark predicate from session 3727.

This finite upper bound needs no additional Sidon or density hypothesis. It does
not establish a regular asymptotic profile or the registered bounded-means result.
Formalization: sess-20261211-2243-7759.
-/

namespace EndpointMassUpper7759

open EndpointGapInvolution EndpointWeightCore7759

private theorem weight_zero_outside (N a : Nat) (ha : ¬ (0 < a ∧ a ≤ N)) :
    weight N a = 0 := by
  unfold weight
  by_cases hz : a = 0
  · subst a
    simp only [Nat.div_zero]
    rfl
  · rw [Nat.div_eq_of_lt (by omega : N < a)]
    rfl

private theorem sum_active_labels (b : Nat → Nat) (N : Nat) (xs : List Nat) :
    ((List.filter (fun d => decide (0 < b d ∧ b d ≤ N)) xs).map
      (fun d => weight N (b d))).sum = (xs.map (fun d => weight N (b d))).sum := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : 0 < b d ∧ b d ≤ N
    · rw [List.filter_cons, if_pos (by simpa only [decide_eq_true_eq] using hd)]
      simp only [List.map_cons, List.sum_cons, ih]
    · have hz := weight_zero_outside N (b d) hd
      rw [List.filter_cons, if_neg (by simpa only [decide_eq_true_eq] using hd)]
      simp only [List.map_cons, List.sum_cons, hz, Nat.zero_add, ih]

private theorem rectangle_row_sum (w : Nat → Nat) (x : Nat) (ys : List Nat) :
    ((ys.map (fun y => (x, y))).map (fun p => w p.1)).sum = ys.length * w x := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem rectangle_weight_sum (w : Nat → Nat) (xs ys : List Nat) :
    ((xs.flatMap (fun x => ys.map (fun y => (x, y)))).map
      (fun p => w p.1)).sum = ys.length * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      rectangle_row_sum, List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- The actual endpoint sum is bounded by the number of possible upper marks
times the sum of the lower-mark weights. The statement holds for every code. -/
theorem endpointMass_upper (b : Nat → Nat) (N : Nat) :
    endpointMass b N ≤ population b (2 * N) * markWeight b N := by
  classical
  let active := (positiveLabels N).filter (fun d => decide (0 < b d ∧ b d ≤ N))
  let pair := fun d => (b d, b d + d)
  let lo := markPrefix b N
  let hi := markPrefix b (2 * N)
  let rectangle := lo.flatMap (fun x => hi.map (fun y => (x, y)))
  have hn : active.Nodup :=
    List.Pairwise.filter _ (positiveLabels_nodup N)
  have hp : (active.map pair).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp ?_ hn
    intro d e hne heq
    have first := congrArg Prod.fst heq
    have second := congrArg Prod.snd heq
    dsimp [pair] at first second
    exact hne (by omega)
  have hs : ∀ p ∈ active.map pair, p ∈ rectangle := by
    intro p hp'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp'
    have hd' := List.mem_filter.mp hd
    have hlabel := mem_positiveLabels.mp hd'.1
    have hactive : 0 < b d ∧ b d ≤ N := of_decide_eq_true hd'.2
    apply List.mem_flatMap.mpr
    refine ⟨b d, ?_, ?_⟩
    · exact mem_markPrefix.mpr
        ⟨hactive.1, hactive.2, lowerMark hlabel.1 hactive.1⟩
    · apply List.mem_map.mpr
      refine ⟨b d + d, ?_, rfl⟩
      exact mem_markPrefix.mpr
        ⟨by omega, by omega, upperMark hlabel.1 hactive.1⟩
  calc
    endpointMass b N = (active.map (fun d => weight N (b d))).sum :=
      (sum_active_labels b N (positiveLabels N)).symm
    _ = ((active.map pair).map (fun p => weight N p.1)).sum := by
      simp only [List.map_map]
      rfl
    _ ≤ (rectangle.map (fun p => weight N p.1)).sum :=
      sum_map_le_of_nodup_subset (fun p => weight N p.1) _ _ hp hs
    _ = population b (2 * N) * markWeight b N :=
      rectangle_weight_sum (weight N) lo hi

/-- The finite upper endpoint bound under precisely the registered consistency
premise. The stronger unconditional counting bound proves this specialization. -/
theorem endpointMass_upper_of_consistent {b : Nat → Nat} (_code : Consistent b)
    (N : Nat) : endpointMass b N ≤ population b (2 * N) * markWeight b N :=
  endpointMass_upper b N

end EndpointMassUpper7759
