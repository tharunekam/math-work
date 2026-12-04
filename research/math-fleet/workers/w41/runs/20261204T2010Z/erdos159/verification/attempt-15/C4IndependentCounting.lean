import Mathlib

/-!
# Elementary independent-set counting in C4-free graphs

Research helpers for Erdős 159. These statements establish only a quadratic
baseline. They do not give the fixed exponent saving required by Erdős 159.
The cycle exclusion below uses Mathlib's actual `cycleGraph` and `IsContained`.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Any two distinct vertices have at most one common neighbor. -/
def CommonNeighborUnique : Prop :=
  ∀ ⦃a c b d : V⦄, a ≠ c →
    G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d → b = d

/-- Four edges with distinct opposite vertices give an actual non-induced C4 copy. -/
theorem cycleFour_contained_of_edges {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : (cycleGraph 4).IsContained G := by
  classical
  let f : Fin 4 → V := ![a, b, c, d]
  have hba := hab.symm
  have hcb := hbc.symm
  have hdc := hcd.symm
  have had := hda.symm
  have hneab := hab.ne
  have hnebc := hbc.ne
  have hnecd := hcd.ne
  have hneda := hda.ne
  refine ⟨{
    toHom := {
      toFun := f
      map_rel' := ?_ }
    injective' := ?_ }⟩
  · intro i j hij
    have htable : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
        (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by decide
    rcases htable i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hba
    · exact hbc
    · exact hcb
    · exact hcd
    · exact hdc
    · exact hda
    · exact had
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

/-- Exact bridge between the official cycle exclusion and common-neighbor uniqueness. -/
theorem not_cycleFour_contained_iff :
    ¬ (cycleGraph 4).IsContained G ↔ CommonNeighborUnique G := by
  constructor
  · intro h a c b d hac hab hcb had hcd
    by_contra hbd
    exact h (cycleFour_contained_of_edges G hab hcb.symm hcd had.symm hac hbd)
  · intro h ⟨f⟩
    have h02 : f (0 : Fin 4) ≠ f (2 : Fin 4) := by
      intro heq
      exact (by decide : (0 : Fin 4) ≠ 2) (f.injective heq)
    have h13 : f (1 : Fin 4) = f (3 : Fin 4) :=
      h h02 (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
        (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)

/-- An outside vertex whose only neighbor in `I` is `v`. -/
def PrivateNeighbor (I : Finset V) (v x : V) : Prop :=
  x ∉ I ∧ G.Adj v x ∧ ∀ u ∈ I, G.Adj x u → u = v

private theorem independent_insert [DecidableEq V] {I : Finset V} {x : V}
    (hI : G.IsIndepSet I) (hx : ∀ y ∈ I, ¬ G.Adj x y) :
    G.IsIndepSet ((insert x I : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hx b hb
  · rcases hb with rfl | hb
    · intro hax
      exact hx a ha hax.symm
    · exact hI ha hb hab

/-- Maximum independent sets dominate every outside vertex. -/
theorem maximum_independent_dominates [Finite V] {I : Finset V}
    (hI : G.IsMaximumIndepSet I) {x : V} (hx : x ∉ I) :
    ∃ v ∈ I, G.Adj x v := by
  classical
  by_contra h
  have hno : ∀ v ∈ I, ¬ G.Adj x v := by
    intro v hv hxv
    exact h ⟨v, hv, hxv⟩
  have hbound := hI.maximum (insert x I) (independent_insert G hI.isIndepSet hno)
  rw [Finset.card_insert_of_notMem hx] at hbound
  omega

/-- Two nonadjacent private neighbors could replace their common neighbor in `I`. -/
theorem private_neighbors_adj [Finite V] {I : Finset V}
    (hI : G.IsMaximumIndepSet I) {v x y : V} (hv : v ∈ I)
    (hx : PrivateNeighbor G I v x) (hy : PrivateNeighbor G I v y)
    (hxy : x ≠ y) : G.Adj x y := by
  classical
  by_contra hnot
  have herase : G.IsIndepSet (I.erase v) := by
    intro a ha b hb hab
    exact hI.isIndepSet (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have hny : ∀ a ∈ I.erase v, ¬ G.Adj y a := by
    intro a ha hya
    exact (Finset.mem_erase.mp ha).1 (hy.2.2 a (Finset.mem_of_mem_erase ha) hya)
  have hnx : ∀ a ∈ insert y (I.erase v), ¬ G.Adj x a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hnot
    · intro hxa
      exact (Finset.mem_erase.mp ha).1 (hx.2.2 a (Finset.mem_of_mem_erase ha) hxa)
  have hJ : G.IsIndepSet ((insert x (insert y (I.erase v)) : Finset V) : Set V) :=
    independent_insert G (independent_insert G herase hny) hnx
  have hyerase : y ∉ I.erase v := fun hy' => hy.1 (Finset.mem_of_mem_erase hy')
  have hxinsert : x ∉ insert y (I.erase v) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxy, fun hx' => hx.1 (Finset.mem_of_mem_erase hx')⟩
  have hbound := hI.maximum (insert x (insert y (I.erase v))) hJ
  rw [Finset.card_insert_of_notMem hxinsert,
    Finset.card_insert_of_notMem hyerase] at hbound
  have hcard := Finset.card_erase_add_one hv
  omega

/-- A clique inside one neighborhood in a C4-free graph has at most two vertices. -/
theorem neighbor_clique_card_le_two (hc4 : CommonNeighborUnique G)
    {S : Finset V} {v : V} (hS : G.IsClique S)
    (hv : ∀ x ∈ S, G.Adj v x) : S.card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
  have heq : a = c := hc4 (hv b hb).ne (hv a ha)
    (hS hb ha hab.symm) (hv c hc) (hS hb hc hbc)
  exact hac heq

noncomputable def privateFinset [Fintype V] (I : Finset V) (v : V) : Finset V := by
  classical
  exact univ.filter (PrivateNeighbor G I v)

/-- The private-neighbor fiber of a maximum independent set has cardinality at most two. -/
theorem privateFinset_card_le_two [Fintype V] (hc4 : CommonNeighborUnique G)
    {I : Finset V} (hI : G.IsMaximumIndepSet I) {v : V} (hv : v ∈ I) :
    (privateFinset G I v).card ≤ 2 := by
  classical
  apply neighbor_clique_card_le_two G hc4
  · intro x hx y hy hxy
    exact private_neighbors_adj G hI hv
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.2.1

noncomputable def commonFinset [Fintype V] (p : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x => ∀ a ∈ p, G.Adj x a)

/-- An unordered pair has at most one common neighbor. -/
theorem commonFinset_card_le_one [Fintype V] (hc4 : CommonNeighborUnique G)
    {p : Finset V} (hp : p.card = 2) : (commonFinset G p).card ≤ 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  exact hc4 hab (hx' a (by simp)).symm (hx' b (by simp)).symm
    (hy' a (by simp)).symm (hy' b (by simp)).symm

/-- Elementary quadratic baseline, expressed using the actual maximum-independent-set API. -/
theorem maximum_independent_count_bound [Fintype V]
    (hC4 : ¬ (cycleGraph 4).IsContained G)
    {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    Fintype.card V ≤ 3 * I.card + I.card.choose 2 := by
  classical
  have hc4 := (not_cycleFour_contained_iff G).mp hC4
  let small : Finset V := I.biUnion (privateFinset G I)
  let large : Finset V := (I.powersetCard 2).biUnion (commonFinset G)
  have hsmall : small.card ≤ I.card * 2 := by
    exact Finset.card_biUnion_le_card_mul I (privateFinset G I) 2
      (fun v hv => privateFinset_card_le_two G hc4 hI hv)
  have hlarge : large.card ≤ I.card.choose 2 := by
    simpa only [Finset.card_powersetCard, Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul (I.powersetCard 2) (commonFinset G) 1
        (fun p hp => commonFinset_card_le_one G hc4 (Finset.mem_powersetCard.mp hp).2))
  have hcover : (univ : Finset V) ⊆ (I ∪ small) ∪ large := by
    intro x _
    by_cases hx : x ∈ I
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
    · obtain ⟨v, hv, hxv⟩ := maximum_independent_dominates G hI hx
      by_cases hw : ∃ w ∈ I, w ≠ v ∧ G.Adj x w
      · obtain ⟨w, hwI, hwv, hxw⟩ := hw
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_biUnion.mpr
        refine ⟨{v, w}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hv
          · rcases Finset.mem_singleton.mp ha with rfl
            exact hwI
        · simp [hwv.symm]
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hxv
          · rcases Finset.mem_singleton.mp ha with rfl
            exact hxw
      · have hp : PrivateNeighbor G I v x := by
          refine ⟨hx, hxv.symm, ?_⟩
          intro a ha hxa
          by_contra hav
          exact hw ⟨a, ha, hav, hxa⟩
        apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hcovercard := Finset.card_le_card hcover
  have hfirst := Finset.card_union_le I small
  have hsecond := Finset.card_union_le (I ∪ small) large
  simp only [Finset.card_univ] at hcovercard
  omega

/-- The same baseline written in terms of Mathlib's independence number. -/
theorem indepNum_count_bound [Fintype V] (hC4 : ¬ (cycleGraph 4).IsContained G) :
    Fintype.card V ≤ 3 * G.indepNum + G.indepNum.choose 2 := by
  obtain ⟨I, hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
  have hbound := maximum_independent_count_bound G hC4 hI
  have hcard := SimpleGraph.maximumIndepSet_card_eq_indepNum (G := G) I hI
  simpa only [hcard] using hbound

end Erdos159Research
