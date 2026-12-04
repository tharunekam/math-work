import C4IndependentCounting

/-!
# Exact positivity balances for private-neighbor exchanges

The results in this file are finite-set accounting statements for arbitrary
simple graphs. They do not assume C4-freeness and do not assert that a positive
proportion of roots have private neighbors. In particular, they do not settle
the Erdős 159 root statement.

An exchange removes a positive old root and inserts a positive new root.
Erasing those two roots cancels their equal contributions before counting
gains and losses on the surviving roots.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u}

/-- The exact difference-of-cardinalities identity, without natural subtraction. -/
theorem finset_gain_loss_identity [DecidableEq V] (A B : Finset V) :
    B.card + (A \ B).card = A.card + (B \ A).card := by
  have hAB : Disjoint A (B \ A) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 hv
  have hBA : Disjoint B (A \ B) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 hv
  have hunion : A ∪ (B \ A) = B ∪ (A \ B) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hcard := Finset.card_union_of_disjoint hAB
  rw [hunion, Finset.card_union_of_disjoint hBA] at hcard
  exact hcard

/-- A cardinally nonincreasing change gains at most as many elements as it loses. -/
theorem finset_gains_le_losses_of_card_le [DecidableEq V] {A B : Finset V}
    (hcard : B.card ≤ A.card) : (B \ A).card ≤ (A \ B).card := by
  have hbalance := finset_gain_loss_identity A B
  omega

variable (G : SimpleGraph V)

/-- Roots in `I` that have at least one private neighbor. -/
noncomputable def positivePrivateRoots (I : Finset V) : Finset V := by
  classical
  exact I.filter (fun v => ∃ x, PrivateNeighbor G I v x)

@[simp] theorem mem_positivePrivateRoots {I : Finset V} {v : V} :
    v ∈ positivePrivateRoots G I ↔ v ∈ I ∧ ∃ x, PrivateNeighbor G I v x := by
  classical
  simp only [positivePrivateRoots, Finset.mem_filter]

theorem positivePrivateRoots_subset (I : Finset V) :
    positivePrivateRoots G I ⊆ I := by
  intro v hv
  exact ((mem_positivePrivateRoots G).mp hv).1

/-- Primary private optimality among all maximum independent sets. -/
def IsPrivateOptimalMaximum [Finite V] (I : Finset V) : Prop :=
  G.IsMaximumIndepSet I ∧
    ∀ J : Finset V, G.IsMaximumIndepSet J →
      (positivePrivateRoots G J).card ≤ (positivePrivateRoots G I).card

/-- Every finite graph admits a maximum independent set with maximal primary score. -/
theorem private_optimal_maximum_exists [Finite V] :
    ∃ I : Finset V, IsPrivateOptimalMaximum G I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let choices : Finset (Finset V) :=
    Finset.univ.filter (fun I : Finset V => G.IsMaximumIndepSet I)
  have hchoices : choices.Nonempty := by
    obtain ⟨I, hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
  obtain ⟨I, hI, hoptimal⟩ := Finset.exists_max_image choices
    (fun J => (positivePrivateRoots G J).card) hchoices
  refine ⟨I, (Finset.mem_filter.mp hI).2, ?_⟩
  intro J hJ
  exact hoptimal J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)

/-- Primary optimality bounds all gained positive roots by all lost positive roots. -/
theorem private_optimal_gains_le_losses [Finite V] [DecidableEq V]
    {I J : Finset V} (hI : IsPrivateOptimalMaximum G I)
    (hJ : G.IsMaximumIndepSet J) :
    (positivePrivateRoots G J \ positivePrivateRoots G I).card ≤
      (positivePrivateRoots G I \ positivePrivateRoots G J).card := by
  exact finset_gains_le_losses_of_card_le (hI.2 J hJ)

/-- Cancel one positive root on each side before comparing genuine gains and losses. -/
theorem private_optimal_erased_gains_le_losses [Finite V] [DecidableEq V]
    {I J : Finset V} (hI : IsPrivateOptimalMaximum G I)
    (hJ : G.IsMaximumIndepSet J) {v x : V}
    (hv : v ∈ positivePrivateRoots G I) (hx : x ∈ positivePrivateRoots G J) :
    ((positivePrivateRoots G J).erase x \ (positivePrivateRoots G I).erase v).card ≤
      ((positivePrivateRoots G I).erase v \ (positivePrivateRoots G J).erase x).card := by
  have hcard := hI.2 J hJ
  have hold := Finset.card_erase_add_one hv
  have hnew := Finset.card_erase_add_one hx
  apply finset_gains_le_losses_of_card_le
  omega

/-- Membership among old positive roots after the exchanged root is removed. -/
theorem mem_erased_positivePrivateRoots [DecidableEq V]
    {I : Finset V} {v u : V} :
    u ∈ (positivePrivateRoots G I).erase v ↔
      u ∈ I.erase v ∧ ∃ q, PrivateNeighbor G I u q := by
  simp only [Finset.mem_erase, mem_positivePrivateRoots]
  tauto

/-- The new positive roots, after removing the new root, lie on exactly the old survivors. -/
theorem mem_swapped_erased_positivePrivateRoots [DecidableEq V]
    {I : Finset V} {v x u : V} (hx : x ∉ I) :
    u ∈ (positivePrivateRoots G (insert x (I.erase v))).erase x ↔
      u ∈ I.erase v ∧ ∃ q, PrivateNeighbor G (insert x (I.erase v)) u q := by
  constructor
  · intro hu
    obtain ⟨hux, hpos⟩ := Finset.mem_erase.mp hu
    obtain ⟨hmem, hprivate⟩ := (mem_positivePrivateRoots G).mp hpos
    rcases Finset.mem_insert.mp hmem with heq | hsurvive
    · exact (hux heq).elim
    · exact ⟨hsurvive, hprivate⟩
  · rintro ⟨hu, hprivate⟩
    apply Finset.mem_erase.mpr
    refine ⟨?_, (mem_positivePrivateRoots G).mpr ⟨?_, hprivate⟩⟩
    · intro heq
      apply hx
      simpa only [heq] using Finset.mem_of_mem_erase hu
    · exact Finset.mem_insert.mpr (Or.inr hu)

/-- A private swap has the cancelled balance whenever its two exact graph facts are supplied. -/
theorem private_swap_gains_le_losses [Finite V] [DecidableEq V]
    {I : Finset V} (hI : IsPrivateOptimalMaximum G I) {v x : V}
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x)
    (hJ : G.IsMaximumIndepSet (insert x (I.erase v)))
    (hreverse : PrivateNeighbor G (insert x (I.erase v)) x v) :
    ((positivePrivateRoots G (insert x (I.erase v))).erase x \
      (positivePrivateRoots G I).erase v).card ≤
      ((positivePrivateRoots G I).erase v \
        (positivePrivateRoots G (insert x (I.erase v))).erase x).card := by
  apply private_optimal_erased_gains_le_losses G hI hJ
  · exact (mem_positivePrivateRoots G).mpr ⟨hv, x, hx⟩
  · exact (mem_positivePrivateRoots G).mpr ⟨Finset.mem_insert_self _ _, v, hreverse⟩

end Erdos159Research
