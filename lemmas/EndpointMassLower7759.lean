import lemmas.EndpointWeightCore7759

/-!
# The finite endpoint-mass lower bound

The original `EndpointGapInvolution.Consistent` predicate assigns the gap of any
increasing marked pair to its lower endpoint. Hence different marked pairs have
different positive gap labels. Their weighted sum embeds in the canonical
endpoint mass, and the decreasing-pair inequality supplies the factor two.

This connects the actual W96/6b31 natural endpoint weights to the original 3727
mark and consistency predicates. It establishes a finite estimate, without
claiming the remaining analytic input or registered Erdős 1191(i) conclusion.

Session: sess-20261211-2243-7759.
-/

namespace EndpointMassLower7759

open EndpointGapInvolution EndpointWeightCore7759 DecreasingPairWeight7759

/-- Both coordinates of an enumerated pair occur in the original list. -/
theorem orderedPairs_members (xs : List Nat) :
    ∀ p ∈ orderedPairs xs, p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    intro p hp
    cases List.mem_append.mp hp with
    | inl hrow =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hrow
      exact ⟨by simp, by simp [hy]⟩
    | inr htail =>
      have hm := ih p htail
      exact ⟨by simp [hm.1], by simp [hm.2]⟩

/-- A strictly increasing list gives a strictly increasing pair at every index pair. -/
theorem orderedPairs_lt (xs : List Nat) :
    xs.Pairwise (fun x y => x < y) → ∀ p ∈ orderedPairs xs, p.1 < p.2 := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    intro h p hp
    have hs := List.pairwise_cons.mp h
    cases List.mem_append.mp hp with
    | inl hrow =>
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hrow
      exact hs.1 y hy
    | inr htail => exact ih hs.2 p htail

/-- Distinct source entries ensure that the enumerated endpoint pairs are distinct. -/
theorem orderedPairs_nodup (xs : List Nat) : xs.Nodup → (orderedPairs xs).Nodup := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    intro h
    have hs := List.nodup_cons.mp h
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_injective_on (fun y => (x, y)) xs hs.2
      (fun _ _ _ _ he => congrArg Prod.snd he), ih hs.2, ?_⟩
    intro p hp q hq he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    cases he
    exact hs.1 (orderedPairs_members xs _ hq).1

/-- Mapping values preserves the enumeration of their ordered index pairs. -/
theorem orderedPairs_map (w : Nat → Nat) (xs : List Nat) :
    orderedPairs (xs.map w) =
      (orderedPairs xs).map (fun p => (w p.1, w p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, orderedPairs, List.map_append, List.map_map,
      Function.comp_def, ih]

/-- The left pair weight after mapping is the sum of weights of the original
lower endpoints, with each pair appearing once. -/
theorem leftPairSum_map_eq (w : Nat → Nat) (xs : List Nat) :
    leftPairSum (xs.map w) = ((orderedPairs xs).map (fun p => w p.1)).sum := by
  rw [leftPairSum_eq_pairs, orderedPairs_map, List.map_map]
  rfl

/-- All gaps between the canonical increasing marks, enumerated by endpoint pair. -/
noncomputable def gapLabels (b : Nat → Nat) (N : Nat) : List Nat :=
  (orderedPairs (markPrefix b N)).map (fun p => p.2 - p.1)

/-- Each enumerated gap is positive and at most the original horizon. -/
theorem gapLabels_subset (b : Nat → Nat) (N : Nat) :
    ∀ d ∈ gapLabels b N, d ∈ positiveLabels N := by
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  have hm := orderedPairs_members (markPrefix b N) p hp
  have hy := mem_markPrefix.mp hm.2
  have hlt := orderedPairs_lt (markPrefix b N) (markPrefix_increasing b N) p hp
  exact mem_positiveLabels.mpr ⟨by omega, by omega⟩

/-- The unchanged consistency predicate identifies the lower endpoint of every
enumerated marked pair from its gap label. -/
theorem pair_gap_code (b : Nat → Nat) (N : Nat) (code : Consistent b)
    (p : Nat × Nat) (hp : p ∈ orderedPairs (markPrefix b N)) :
    b (p.2 - p.1) = p.1 := by
  have hm := orderedPairs_members (markPrefix b N) p hp
  have hx := mem_markPrefix.mp hm.1
  have hy := mem_markPrefix.mp hm.2
  exact difference code hx.2.2 hy.2.2
    (orderedPairs_lt (markPrefix b N) (markPrefix_increasing b N) p hp)

/-- Equal gap labels force both endpoints to agree, by exact consistency. -/
theorem pair_gap_injective (b : Nat → Nat) (N : Nat) (code : Consistent b) :
    ∀ p ∈ orderedPairs (markPrefix b N), ∀ q ∈ orderedPairs (markPrefix b N),
      p.2 - p.1 = q.2 - q.1 → p = q := by
  intro p hp q hq he
  have hc₁ := pair_gap_code b N code p hp
  have hc₂ := pair_gap_code b N code q hq
  have hl₁ := orderedPairs_lt (markPrefix b N) (markPrefix_increasing b N) p hp
  have hl₂ := orderedPairs_lt (markPrefix b N) (markPrefix_increasing b N) q hq
  have hf : p.1 = q.1 := by
    rw [he] at hc₁
    exact hc₁.symm.trans hc₂
  exact Prod.ext hf (by omega)

/-- No positive gap label is charged twice by the marked-pair sum. -/
theorem gapLabels_nodup (b : Nat → Nat) (N : Nat) (code : Consistent b) :
    (gapLabels b N).Nodup :=
  nodup_map_of_injective_on (fun p : Nat × Nat => p.2 - p.1)
    (orderedPairs (markPrefix b N))
    (orderedPairs_nodup (markPrefix b N) (markPrefix_nodup b N))
    (pair_gap_injective b N code)

/-- Weights of the injective gap labels are exactly the lower-endpoint pair weights. -/
theorem gap_weight_sum (b : Nat → Nat) (N : Nat) (code : Consistent b) :
    ((gapLabels b N).map (fun d => weight N (b d))).sum =
      leftPairSum ((markPrefix b N).map (weight N)) := by
  rw [leftPairSum_map_eq]
  simp only [gapLabels, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  change weight N (b (p.2 - p.1)) = weight N p.1
  rw [pair_gap_code b N code p hp]

/-- The pair sum is a duplicate-free subcollection of the actual endpoint mass. -/
theorem leftPairSum_le_endpointMass (b : Nat → Nat) (N : Nat) (code : Consistent b) :
    leftPairSum ((markPrefix b N).map (weight N)) ≤ endpointMass b N := by
  have h := sum_map_le_of_nodup_subset (fun d => weight N (b d))
    (gapLabels b N) (positiveLabels N) (gapLabels_nodup b N code)
    (gapLabels_subset b N)
  rw [gap_weight_sum b N code] at h
  exact h

/-- The canonical finite endpoint-mass lower bound at every natural horizon,
including zero. All marks, labels and weights retain their original definitions. -/
theorem endpointMass_lower (b : Nat → Nat) (N : Nat) (code : Consistent b) :
    (population b N - 1) * markWeight b N ≤ 2 * endpointMass b N := by
  have hf := endpoint_pair_bound N (markPrefix b N) (markPrefix_increasing b N)
    (fun a ha => (mem_markPrefix.mp ha).1)
  have hp := leftPairSum_le_endpointMass b N code
  change ((markPrefix b N).length - 1) *
    ((markPrefix b N).map (weight N)).sum ≤ 2 * endpointMass b N
  change ((markPrefix b N).length - 1) *
    ((markPrefix b N).map (weight N)).sum ≤
      2 * leftPairSum ((markPrefix b N).map (weight N)) at hf
  omega

end EndpointMassLower7759
