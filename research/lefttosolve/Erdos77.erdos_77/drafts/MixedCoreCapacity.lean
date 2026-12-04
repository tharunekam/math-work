import Support
import Mathlib.Tactic.IntervalCases

namespace Erdos77MixedCoreCapacity

theorem small_product_le_two (i j : ℕ) (h : i + j ≤ 3) : i * j ≤ 2 := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  interval_cases i <;> interval_cases j <;> omega

theorem inter_card_sum_le {V : Type*} [DecidableEq V]
    (K E W : Finset V) (hEW : Disjoint E W) :
    (K ∩ E).card + (K ∩ W).card ≤ K.card := by
  have hd : Disjoint (K ∩ E) (K ∩ W) :=
    Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.disjoint_left.mp hEW) (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (Finset.mem_inter.mp hx).1
  · exact (Finset.mem_inter.mp hx).1

theorem union_inter_eq_of_disjoint {V : Type*} [DecidableEq V]
    (S K E : Finset V) (hSE : Disjoint S E) :
    (S ∪ K) ∩ E = K ∩ E := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx, he⟩
    rcases hx with hs | hk
    · exact False.elim ((Finset.disjoint_left.mp hSE) hs he)
    · exact ⟨hk, he⟩
  · rintro ⟨hk, he⟩
    exact ⟨Or.inr hk, he⟩

/-- A residual paint excludes every k-clique whose crossing rectangle has at
most two pairs (including zero by the two prescribed avoiding graphs). -/
theorem pinned_small_clique_exclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (E W S X : Finset V) (k a : ℕ)
    (hEW : Disjoint E W) (hSE : Disjoint S E) (hSW : Disjoint S W)
    (ha : a ≤ 3) (hak : a ≤ k) (hS : G.IsNClique (k - a) S)
    (hcross : ∀ s ∈ S, ∀ x ∈ X, G.Adj s x)
    (hsafe : ∀ K : Finset V, (K ∩ E).card * (K ∩ W).card ≤ 2 →
      ¬ G.IsNClique k K) :
    ∀ C ⊆ X, ¬ G.IsNClique a C := by
  intro C hCX hC
  have hu := Erdos77Common.union_isNClique_of_cross hS hC
    (fun s hs x hx => hcross s hs x (hCX hx))
  have hk : k - a + a = k := Nat.sub_add_cancel hak
  rw [hk] at hu
  have hsum := inter_card_sum_le C E W hEW
  rw [hC.card_eq] at hsum
  have hp := small_product_le_two (C ∩ E).card (C ∩ W).card (hsum.trans ha)
  have hp' : ((S ∪ C) ∩ E).card * ((S ∪ C) ∩ W).card ≤ 2 := by
    simpa only [union_inter_eq_of_disjoint S C E hSE,
      union_inter_eq_of_disjoint S C W hSW] using hp
  exact hsafe (S ∪ C) hp' hu

/-- Both retained pins give an actual smaller Ramsey threshold for the
UNION of the residual old and new endpoint group, even though the lifted
graph need not avoid longer mixed witnesses. -/
theorem short_pinned_group_capacity {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (E W S T X : Finset V) (k a b : ℕ)
    (hEW : Disjoint E W) (hSE : Disjoint S E) (hSW : Disjoint S W)
    (hTE : Disjoint T E) (hTW : Disjoint T W)
    (ha : a ≤ 3) (hb : b ≤ 3) (hak : a ≤ k) (hbk : b ≤ k)
    (hS : G.IsNClique (k - a) S) (hT : Gᶜ.IsNClique (k - b) T)
    (hr : ∀ s ∈ S, ∀ x ∈ X, G.Adj s x)
    (hblue : ∀ t ∈ T, ∀ x ∈ X, Gᶜ.Adj t x)
    (hsafeR : ∀ K : Finset V, (K ∩ E).card * (K ∩ W).card ≤ 2 →
      ¬ G.IsNClique k K)
    (hsafeB : ∀ K : Finset V, (K ∩ E).card * (K ∩ W).card ≤ 2 →
      ¬ Gᶜ.IsNClique k K) :
    X.card ≤ SimpleGraph.classicalRamsey a b - 1 := by
  have hR := pinned_small_clique_exclusion G E W S X k a
    hEW hSE hSW ha hak hS hr hsafeR
  have hB := pinned_small_clique_exclusion Gᶜ E W T X k b
    hEW hTE hTW hb hbk hT hblue hsafeB
  by_contra h
  have hcard : SimpleGraph.classicalRamsey a b ≤ X.card := by omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G a b X hcard with
    ⟨C, hCX, hC⟩ | ⟨C, hCX, hC⟩
  · exact hR C hCX hC
  · exact hB C hCX hC

end Erdos77MixedCoreCapacity

#print axioms Erdos77MixedCoreCapacity.small_product_le_two
#print axioms Erdos77MixedCoreCapacity.inter_card_sum_le
#print axioms Erdos77MixedCoreCapacity.union_inter_eq_of_disjoint
#print axioms Erdos77MixedCoreCapacity.pinned_small_clique_exclusion
#print axioms Erdos77MixedCoreCapacity.short_pinned_group_capacity
