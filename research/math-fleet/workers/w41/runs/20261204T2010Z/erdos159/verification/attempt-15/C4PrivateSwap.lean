import C4PrivateExchange

/-!
# Exact private-neighbor fibers under a private swap

Replacing a vertex `v` of an independent set by a private neighbor `x`
preserves independence and cardinality. The unchanged-root membership
identity needs only independence. The replacement-root identity uses
maximum cardinality, both for old domination and for the private-fiber
clique property. None of these statements assumes C4-freeness.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

@[simp] theorem mem_privateFinset [Fintype V] {I : Finset V} {v q : V} :
    q ∈ privateFinset G I v ↔ PrivateNeighbor G I v q := by
  classical
  simp only [privateFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A private neighbor may replace its root in an independent set. -/
theorem private_swap_isIndepSet [DecidableEq V] {I : Finset V} {v x : V}
    (hI : G.IsIndepSet I) (hx : PrivateNeighbor G I v x) :
    G.IsIndepSet (insert x (I.erase v) : Finset V) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | haerase
  · rcases Finset.mem_insert.mp hb with rfl | hberase
    · exact (hab rfl).elim
    · intro hxb
      exact (Finset.mem_erase.mp hberase).1
        (hx.2.2 b (Finset.mem_of_mem_erase hberase) hxb)
  · rcases Finset.mem_insert.mp hb with rfl | hberase
    · intro hax
      exact (Finset.mem_erase.mp haerase).1
        (hx.2.2 a (Finset.mem_of_mem_erase haerase) hax.symm)
    · exact hI (Finset.mem_of_mem_erase haerase) (Finset.mem_of_mem_erase hberase) hab

/-- A private swap has exactly the original cardinality. -/
theorem private_swap_card [DecidableEq V] {I : Finset V} {v x : V}
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (insert x (I.erase v)).card = I.card := by
  have hxerase : x ∉ I.erase v := fun h => hx.1 (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hxerase]
  exact Finset.card_erase_add_one hv

/-- Maximum cardinality is preserved by a private swap. -/
theorem private_swap_isMaximumIndepSet [Finite V] [DecidableEq V]
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    G.IsMaximumIndepSet (insert x (I.erase v)) := by
  refine ⟨private_swap_isIndepSet G hI.isIndepSet hx, ?_⟩
  intro K hK
  rw [private_swap_card G hv hx]
  exact hI.maximum K hK

/-- The removed root is private to its replacement. -/
theorem privateNeighbor_swap_reverse [DecidableEq V] {I : Finset V} {v x : V}
    (hI : G.IsIndepSet I) (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) x v := by
  refine ⟨?_, hx.2.1.symm, ?_⟩
  · intro hvnew
    rcases Finset.mem_insert.mp hvnew with hvx | hverase
    · exact hx.2.1.ne hvx
    · exact (Finset.mem_erase.mp hverase).1 rfl
  · intro z hz hvz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rfl
    · exact (hI hv (Finset.mem_of_mem_erase hz) hvz.ne hvz).elim

/--
At an unchanged root, the new private vertices are precisely the surviving
old private vertices and the old two-root vertices that avoid `x`.
When `v ∈ I`, the second alternative states the exact old support `{u, v}`.
Without that additional membership hypothesis the formula remains valid,
but its two alternatives need not be disjoint.
-/
theorem privateNeighbor_swap_of_ne_iff [DecidableEq V]
    {I : Finset V} {u v x q : V} (hI : G.IsIndepSet I)
    (hu : u ∈ I) (huv : u ≠ v) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) u q ↔
      (PrivateNeighbor G I u q ∧ ¬ G.Adj x q) ∨
      (q ∉ I ∧ G.Adj u q ∧ G.Adj v q ∧
        (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q) := by
  have hxu : x ≠ u := fun heq => hx.1 (heq.symm ▸ hu)
  constructor
  · intro hq
    have hqI : q ∉ I := by
      intro hqin
      exact hI hu hqin hq.2.1.ne hq.2.1
    have havoid : ¬ G.Adj x q := by
      intro hxq
      exact hxu (hq.2.2 x (Finset.mem_insert_self _ _) hxq.symm)
    have hsupport : ∀ z ∈ I, G.Adj q z → z = u ∨ z = v := by
      intro z hz hqz
      by_cases hzv : z = v
      · exact Or.inr hzv
      · exact Or.inl (hq.2.2 z
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hz⟩)) hqz)
    by_cases hvq : G.Adj v q
    · exact Or.inr ⟨hqI, hq.2.1, hvq, hsupport, havoid⟩
    · apply Or.inl
      refine ⟨⟨hqI, hq.2.1, ?_⟩, havoid⟩
      intro z hz hqz
      rcases hsupport z hz hqz with hzu | hzv
      · exact hzu
      · subst z
        exact (hvq hqz.symm).elim
  · intro hq
    have hdata : q ∉ I ∧ G.Adj u q ∧
        (∀ z ∈ I, G.Adj q z → z = u ∨ z = v) ∧ ¬ G.Adj x q := by
      rcases hq with ⟨hp, havoid⟩ | ⟨hqI, huq, _, hsupport, havoid⟩
      · exact ⟨hp.1, hp.2.1,
          fun z hz hqz => Or.inl (hp.2.2 z hz hqz), havoid⟩
      · exact ⟨hqI, huq, hsupport, havoid⟩
    have hqx : q ≠ x := by
      intro heq
      have hxu' : G.Adj x u := by simpa only [heq] using hdata.2.1.symm
      exact huv (hx.2.2 u hu hxu')
    refine ⟨?_, hdata.2.1, ?_⟩
    · intro hqnew
      rcases Finset.mem_insert.mp hqnew with hqx' | hqerase
      · exact hqx hqx'
      · exact hdata.1 (Finset.mem_of_mem_erase hqerase)
    · intro z hz hqz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hdata.2.2.2 hqz.symm).elim
      · rcases hdata.2.2.1 z (Finset.mem_of_mem_erase hz) hqz with hzu | hzv
        · exact hzu
        · exact ((Finset.mem_erase.mp hz).1 hzv).elim

/--
For a maximum independent set, the replacement root gets precisely the
removed root and all other old private vertices of that root.
-/
theorem privateNeighbor_swap_root_iff [Finite V] [DecidableEq V]
    {I : Finset V} {v x q : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    PrivateNeighbor G (insert x (I.erase v)) x q ↔
      q = v ∨ (PrivateNeighbor G I v q ∧ q ≠ x) := by
  constructor
  · intro hq
    by_cases hqv : q = v
    · exact Or.inl hqv
    · apply Or.inr
      have hqI : q ∉ I := by
        intro hqin
        exact hq.1 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqv, hqin⟩))
      have hsupport : ∀ z ∈ I, G.Adj q z → z = v := by
        intro z hz hqz
        by_contra hzv
        have hzx : z = x := hq.2.2 z
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hz⟩)) hqz
        exact hx.1 (hzx ▸ hz)
      obtain ⟨a, ha, hqa⟩ := maximum_independent_dominates G hI hqI
      have hvq : G.Adj v q := by
        have hav := hsupport a ha hqa
        simpa only [hav] using hqa.symm
      refine ⟨⟨hqI, hvq, hsupport⟩, ?_⟩
      intro hqx
      subst q
      exact hq.1 (Finset.mem_insert_self _ _)
  · rintro (rfl | ⟨hq, hqx⟩)
    · exact privateNeighbor_swap_reverse G hI.isIndepSet hv hx
    · refine ⟨?_, private_neighbors_adj G hI hv hx hq hqx.symm, ?_⟩
      · intro hqnew
        rcases Finset.mem_insert.mp hqnew with hqx' | hqerase
        · exact hqx hqx'
        · exact hq.1 (Finset.mem_of_mem_erase hqerase)
      · intro z hz hqz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rfl
        · exact ((Finset.mem_erase.mp hz).1
            (hq.2.2 z (Finset.mem_of_mem_erase hz) hqz)).elim

/-- The replacement-root formula as an exact equality of finite fibers. -/
theorem privateFinset_swap_root [Fintype V] [DecidableEq V]
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    privateFinset G (insert x (I.erase v)) x =
      insert v ((privateFinset G I v).erase x) := by
  ext q
  simp only [mem_privateFinset, Finset.mem_insert, Finset.mem_erase]
  rw [privateNeighbor_swap_root_iff G hI hv hx]
  tauto

/-- The removed root and its replacement have equal private-fiber sizes. -/
theorem privateFinset_swap_root_card [Fintype V] [DecidableEq V]
    {I : Finset V} {v x : V} (hI : G.IsMaximumIndepSet I)
    (hv : v ∈ I) (hx : PrivateNeighbor G I v x) :
    (privateFinset G (insert x (I.erase v)) x).card =
      (privateFinset G I v).card := by
  rw [privateFinset_swap_root G hI hv hx]
  have hvnot : v ∉ (privateFinset G I v).erase x := by
    intro hvp
    exact ((mem_privateFinset G).mp (Finset.mem_of_mem_erase hvp)).1 hv
  rw [Finset.card_insert_of_notMem hvnot]
  exact Finset.card_erase_add_one ((mem_privateFinset G).mpr hx)

end Erdos159Research
