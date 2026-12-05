import OMAReductions.R_Erdos64_erdos_64_R4
import Mathlib

/-! A four-edge path outside the closed neighborhood of a root closes through
the root when its endpoints have distinct parents. This applies both to paths
inside the second layer and to paths through an exterior vertex. -/

namespace W141.LeafPaths

open SimpleGraph Finset

def Away {V : Type*} (G : SimpleGraph V) (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.Adj v x

theorem cycle_of_leaf_path {V : Type*} (G : SimpleGraph V)
    {v left right a b c d e : V}
    (vleft : G.Adj v left) (vright : G.Adj v right)
    (la : G.Adj left a) (er : G.Adj e right) (parents : left ≠ right)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (distinct : [a,b,c,d,e].Nodup)
    (away : ∀ x ∈ [a,b,c,d,e], Away G v x) : cycleGraph 8 ⊑ G := by
  have nd : ([a,b,c,d,e] ++ [right,v,left]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct, ?_, ?_⟩
    · simp [vright.ne.symm, parents.symm, vleft.ne]
    · intro x hx y hy eq
      have h := away x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact h.2 (eq.symm ▸ vright)
      · exact h.1 eq
      · exact h.2 (eq.symm ▸ vleft)
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [a,b,c,d,e,right,v,left]
    (by simp) nd (by simp [ab, bc, cd, de, er, vright.symm, vleft]) (by simpa using la)
  simpa using ring

/-- Four vertices with different parent labels leave a choice after excluding
two vertices and one label. -/
theorem fourth_group {V P : Type*} (T : Finset V) (label : V → P)
    (size : T.card = 4) (inj : Set.InjOn label (T : Set V)) (a b c : V) :
    ∃ d ∈ T, d ≠ a ∧ d ≠ b ∧ label d ≠ label c := by
  classical
  by_contra none
  let S := (T.erase a).erase b
  have facts {x : V} (hx : x ∈ S) : x ∈ T ∧ x ≠ a ∧ x ≠ b := by
    obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hx
    obtain ⟨ha, ht⟩ := Finset.mem_erase.mp ha
    exact ⟨ht, ha, hb⟩
  have same {x : V} (hx : x ∈ S) : label x = label c := by
    by_contra ne
    obtain ⟨ht, ha, hb⟩ := facts hx
    exact none ⟨x, ht, ha, hb, ne⟩
  have small : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    exact inj (facts hx).1 (facts hy).1 ((same hx).trans (same hy).symm))
  have erase_bound (A : Finset V) (x : V) : A.card ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · rw [Finset.card_erase_of_mem hx]
      omega
    · simp [hx]
  have h₁ := erase_bound T a
  have h₂ := erase_bound (T.erase a) b
  change ((T.erase a).erase b).card ≤ 1 at small
  omega

/-- One exterior vertex reaching all four groups forbids a two-edge path from
any of its leaf neighbors. -/
theorem exterior_path_closes {V : Type*} (G : SimpleGraph V)
    {v q a b c : V} (T : Finset V) (parent : V → V)
    (size : T.card = 4) (inj : Set.InjOn parent (T : Set V))
    (targets : ∀ d ∈ T, G.Adj q d ∧ Away G v d ∧ G.Adj v (parent d) ∧ G.Adj (parent d) d)
    (vc : G.Adj v (parent c)) (pc : G.Adj (parent c) c)
    (qa : G.Adj q a) (ab : G.Adj a b) (bc : G.Adj b c)
    (distinct : [c,b,a,q].Nodup) (away : ∀ x ∈ [c,b,a,q], Away G v x) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨d, hd, hda, hdb, groups⟩ := fourth_group T parent size inj a b c
  obtain ⟨qd, dAway, vd, pd⟩ := targets d hd
  have hdc : d ≠ c := fun h => groups (congrArg parent h)
  have nd : ([c,b,a,q] ++ [d]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdc.symm
    · exact hdb.symm
    · exact hda.symm
    · exact qd.ne
  refine cycle_of_leaf_path G vc vd pc pd.symm groups.symm bc.symm ab.symm qa.symm qd nd ?_
  intro x hx
  change x ∈ [c,b,a,q] ++ [d] at hx
  rcases List.mem_append.mp hx with h | h
  · exact away x h
  · obtain rfl := List.mem_singleton.mp h
    exact dAway

end W141.LeafPaths
