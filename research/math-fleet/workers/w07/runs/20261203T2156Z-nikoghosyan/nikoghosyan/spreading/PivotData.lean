import ContactRoutes

namespace W07Niko
open SimpleGraph
namespace Spreading
variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

variable [Fintype I]

noncomputable def foreignBases (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ i ≠ j ∧ (S.contacts i j).Nonempty

@[simp] lemma mem_foreignBases (S : Spreading G base) {i j : I} :
    j ∈ S.foreignBases i ↔ i ≠ j ∧ (S.contacts i j).Nonempty := by
  classical
  simp [foreignBases]

noncomputable def trivialRows (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ (S.leg j).path.length = 0 ∧ G.Adj (base j) (S.hub i false)

lemma mem_trivialRows (S : Spreading G base) {i j : I} :
    j ∈ S.trivialRows i ↔ (S.leg j).path.length = 0 ∧ G.Adj (base j) (S.hub i false) := by
  classical
  simp [trivialRows]

omit [Fintype I] in
lemma base_injective (S : Spreading G base) : Function.Injective base := by
  intro i j h
  by_contra ne
  exact S.separate ne (S.leg i).path.start_mem_support (by rw [h]; exact (S.leg j).path.start_mem_support)

omit [Fintype I] in
lemma base_adj_hub (S : Spreading G base) {i : I} (h : (S.leg i).path.length ≠ 0) :
    G.Adj (base i) (S.hub i false) := by
  have a := (S.leg i).path.adj_getVert_succ (show 0 < (S.leg i).path.length by omega)
  simpa [hub] using a

omit [Fintype I] in
lemma tip_not_prefix_one (S : Spreading G base) {i : I} (hl : 2 ≤ (S.leg i).path.length) :
    (S.leg i).tip ∉ ((S.leg i).path.take 1).support := by
  let P := (S.leg i).path
  intro hm
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have eq : P.getVert (min 1 n) = P.getVert P.length := by
    simpa only [Walk.take_getVert, Walk.getVert_length] using hn
  have hinj := (S.leg i).simple.getVert_injOn
  have idx : min 1 n = P.length := hinj (show min 1 n ∈ {k | k ≤ P.length} by
    change min 1 n ≤ P.length
    exact (Nat.min_le_left _ _).trans (by dsimp [P]; omega))
    (show P.length ∈ {k | k ≤ P.length} by exact Nat.le_refl _) eq
  have q := Nat.min_le_left 1 n
  dsimp [P] at idx
  omega

lemma foreign_not_trivial (S : Spreading G base) (hS : S.Extremal) {i j : I}
    (hl : 2 ≤ (S.leg i).path.length) (hj : j ∈ S.foreignBases i) :
    (S.leg j).path.length ≠ 0 := by
  rintro hj0
  have hs : (S.leg j).path.support = [base j] :=
    Walk.nil_iff_support_eq.mp (by simpa using hj0)
  obtain ⟨w, hw⟩ := (S.mem_foreignBases.mp hj).2
  obtain ⟨hw₁, hw₂⟩ := S.mem_contacts.mp hw
  have heq : w = base j := by simpa [hs] using hw₁
  have hpre := S.trivial_neighbor_own_prefix hS hj0 (S.leg i).path.end_mem_support
    (heq ▸ hw₂.symm)
  exact S.tip_not_prefix_one hl hpre

lemma A_B_disjoint (S : Spreading G base) (hS : S.Extremal) {i : I}
    (hl : 2 ≤ (S.leg i).path.length) :
    Disjoint (S.foreignBases i) (S.trivialRows i) :=
  Finset.disjoint_left.mpr fun _ hj hk ↦
    S.foreign_not_trivial hS hl hj (S.mem_trivialRows.mp hk).1

lemma degree_eq_own_add_foreign [Fintype V] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) :
    G.degree (S.leg i).tip = (S.contacts i i).card +
      ∑ j ∈ S.foreignBases i, (S.contacts i j).card := by
  classical
  have inc : i ∉ S.foreignBases i := by simp
  have hu : insert i (S.foreignBases i) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ j ∈ (Finset.univ : Finset I), j ∉ insert i (S.foreignBases i) →
      (S.contacts i j).card = 0 := by
    intro j _ hn
    have neq : i ≠ j := fun h ↦ hn (by simp [h])
    have hn' : ¬ (S.contacts i j).Nonempty := fun h ↦
      hn (Finset.mem_insert_of_mem (S.mem_foreignBases.mpr ⟨neq,h⟩))
    simpa using hn'
  rw [S.degree_eq_sum_contacts hS, ← Finset.sum_subset hu hzero, Finset.sum_insert inc]

omit [Fintype I] in
lemma unit_hub_eq_tip (S : Spreading G base) {i : I} (hl : (S.leg i).path.length = 1) :
    S.hub i false = (S.leg i).tip := by
  exact (S.leg i).path.getVert_of_length_le hl.le

omit [Fintype I] in
lemma unit_own_card (S : Spreading G base) {i : I} (hl : (S.leg i).path.length = 1) :
    (S.contacts i i).card = 1 := by
  have le := S.own_contacts_card i
  have adj := (S.leg i).path.adj_of_length_eq_one hl
  have hm := S.mem_contacts.mpr ⟨(S.leg i).path.start_mem_support, adj.symm⟩
  have pos := Finset.card_pos.mpr (show (S.contacts i i).Nonempty from ⟨_,hm⟩)
  omega

lemma unit_B_card [Fintype V] [DecidableRel G.Adj] (S : Spreading G base) {i : I}
    (hl : (S.leg i).path.length = 1) :
    (S.trivialRows i).card + 1 ≤ G.degree (S.leg i).tip := by
  classical
  have hbad : i ∉ S.trivialRows i := fun h ↦ by
    have hz := (S.mem_trivialRows.mp h).1
    omega
  let T := insert i (S.trivialRows i)
  have sub : T.image base ⊆ G.neighborFinset (S.leg i).tip := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    apply (G.mem_neighborFinset ..).mpr
    rcases Finset.mem_insert.mp hj with rfl | hb
    · exact ((S.leg j).path.adj_of_length_eq_one hl).symm
    · have ha := (S.mem_trivialRows.mp hb).2
      rw [S.unit_hub_eq_tip hl] at ha
      exact ha.symm
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ S.base_injective] at hh
  change (insert i (S.trivialRows i)).card ≤ _ at hh
  rwa [Finset.card_insert_of_notMem hbad] at hh

end Spreading
end W07Niko
