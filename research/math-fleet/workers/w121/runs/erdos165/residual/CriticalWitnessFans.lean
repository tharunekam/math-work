import Mathlib

namespace Erdos165.CriticalWitnessFans

variable {V : Type*} [DecidableEq V]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

/-- A near-maximum witness permits at most one net gain
after replacing a subset of its vertices. -/
theorem replacement_slack (E : V → V → Prop) {T P X : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (hT : Independent E T) (hX : Independent E X)
    (hP : P ⊆ T) (hd : Disjoint T X)
    (havoid : ∀ x ∈ X, ∀ z ∈ T \ P, ¬ E x z)
    (hcap : ∀ I : Finset V, Independent E I → I.card ≤ T.card + 1) :
    X.card ≤ P.card + 1 := by
  classical
  have hi : Independent E ((T \ P) ∪ X) := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hT x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    · intro hxy
      exact havoid y hy x hx (symm _ _ hxy)
    · exact havoid x hx y hy
    · exact hX x hx y hy
  have hdisj : Disjoint (T \ P) X := by
    rw [Finset.disjoint_left]
    intro z hz hzx
    exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hz).1 hzx
  have hb := hcap _ hi
  rw [Finset.card_union_of_disjoint hdisj] at hb
  have hp := Finset.card_sdiff_add_card_eq_card hP
  omega

/-- Two disjoint gain-one replacement blocks must have a cross edge. -/
theorem disjoint_gain_conflict (E : V → V → Prop)
    {T P Q X Y : Finset V}
    (symm : ∀ x y, E x y → E y x)
    (hT : Independent E T) (hX : Independent E X) (hY : Independent E Y)
    (hP : P ⊆ T) (hQ : Q ⊆ T)
    (hpq : Disjoint P Q) (hxy : Disjoint X Y)
    (htx : Disjoint T X) (hty : Disjoint T Y)
    (havoidX : ∀ x ∈ X, ∀ z ∈ T \ P, ¬ E x z)
    (havoidY : ∀ y ∈ Y, ∀ z ∈ T \ Q, ¬ E y z)
    (hgX : P.card + 1 ≤ X.card)
    (hgY : Q.card + 1 ≤ Y.card)
    (hcap : ∀ I : Finset V, Independent E I → I.card ≤ T.card + 1) :
    ∃ x ∈ X, ∃ y ∈ Y, E x y := by
  classical
  by_contra hn
  push_neg at hn
  have hi : Independent E (X ∪ Y) := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hX x hx y hy
    · exact hn x hx y hy
    · intro h
      exact hn y hy x hx (symm _ _ h)
    · exact hY x hx y hy
  have hsub : P ∪ Q ⊆ T := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hP hz
    · exact hQ hz
  have hd : Disjoint T (X ∪ Y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with hz' | hz'
    · exact Finset.disjoint_left.mp htx hz hz'
    · exact Finset.disjoint_left.mp hty hz hz'
  have ha : ∀ x ∈ X ∪ Y, ∀ z ∈ T \ (P ∪ Q), ¬ E x z := by
    intro x hx z hz
    obtain ⟨hzT, hzPQ⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hx with hx | hx
    · exact havoidX x hx z (Finset.mem_sdiff.mpr
        ⟨hzT, fun hp => hzPQ (Finset.mem_union.mpr (Or.inl hp))⟩)
    · exact havoidY x hx z (Finset.mem_sdiff.mpr
        ⟨hzT, fun hq => hzPQ (Finset.mem_union.mpr (Or.inr hq))⟩)
  have hb := replacement_slack E symm hT hi hsub hd ha hcap
  rw [Finset.card_union_of_disjoint hxy,
    Finset.card_union_of_disjoint hpq] at hb
  omega

/-- If all slots have occupancy at most two, and at most one
has occupancy two, their total is at most the one-per-slot budget plus one. -/
theorem sum_slots {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℕ)
    (h2 : ∀ i ∈ S, f i ≤ 2)
    (hunique : ∀ i ∈ S, ∀ j ∈ S, 1 < f i → 1 < f j → i = j) :
    ∑ i ∈ S, f i ≤ S.card + 1 := by
  classical
  by_cases h : ∃ i ∈ S, 1 < f i
  · obtain ⟨i, hi, hfi⟩ := h
    have hs : ∑ j ∈ S.erase i, f j ≤ (S.erase i).card := by
      calc
        ∑ j ∈ S.erase i, f j ≤ ∑ _j ∈ S.erase i, 1 := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_erase.mp hj
          by_contra hbad
          exact hj'.1 (hunique j hj'.2 i hi (by omega) hfi)
        _ = (S.erase i).card := by simp
    have he := Finset.sum_erase_add S f hi
    have hc := Finset.card_erase_of_mem hi
    have hf := h2 i hi
    omega
  · have hs : ∑ j ∈ S, f j ≤ S.card := by
      calc
        ∑ j ∈ S, f j ≤ ∑ _j ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro j hj
          by_contra hbad
          exact h ⟨j, hj, by omega⟩
        _ = S.card := by simp
    omega

/-- Semicomplete fan upper bound in the exact zero-one slot model.
A and B encode the two endpoint indicators; t,x,y encode the three
vertex indicators in each slot. -/
theorem semicomplete_fan_capacity {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (arc : ι → ι → Prop)
    (A B : ℕ) (t x y : ι → ℕ)
    (huv : A + B ≤ 1)
    (htx : ∀ i ∈ S, t i + x i ≤ 1)
    (hty : ∀ i ∈ S, t i + y i ≤ 1)
    (hux : ∀ i ∈ S, A + x i ≤ 1)
    (hvy : ∀ i ∈ S, B + y i ≤ 1)
    (hcross : ∀ i ∈ S, ∀ j ∈ S, arc i j → x i + y j ≤ 1)
    (hsemi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → arc i j ∨ arc j i) :
    A + B + ∑ i ∈ S, (t i + x i + y i) ≤ S.card + 1 := by
  classical
  let f := fun i => t i + x i + y i
  change A + B + ∑ i ∈ S, f i ≤ S.card + 1
  by_cases he : A + B = 0
  · have h2 : ∀ i ∈ S, f i ≤ 2 := by
      intro i hi
      have h1 := htx i hi
      have h2 := hty i hi
      dsimp [f]
      omega
    have huniq : ∀ i ∈ S, ∀ j ∈ S, 1 < f i → 1 < f j → i = j := by
      intro i hi j hj hfi hfj
      by_contra hne
      have h1 := htx i hi
      have h2 := hty i hi
      have h3 := htx j hj
      have h4 := hty j hj
      dsimp [f] at hfi hfj
      rcases hsemi i hi j hj hne with h | h
      · have hc := hcross i hi j hj h
        omega
      · have hc := hcross j hj i hi h
        omega
    have hs := sum_slots S f h2 huniq
    omega
  · have hs : ∑ i ∈ S, f i ≤ S.card := by
      calc
        ∑ i ∈ S, f i ≤ ∑ _i ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          have h1 := htx i hi
          have h2 := hty i hi
          have h3 := hux i hi
          have h4 := hvy i hi
          dsimp [f]
          omega
        _ = S.card := by simp
    omega


/-- A slot can contribute one extra vertex exactly when it is full. -/
theorem sum_slots_filter {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℕ) (h2 : ∀ i ∈ S, f i ≤ 2) :
    ∑ i ∈ S, f i ≤ S.card + (S.filter (fun i => 1 < f i)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hrest : ∀ j ∈ S, f j ≤ 2 := by
      intro j hj
      exact h2 j (Finset.mem_insert_of_mem hj)
    have hb := ih hrest
    have hfi := h2 i (Finset.mem_insert_self i S)
    have hn : i ∉ S.filter (fun j => 1 < f j) := by
      simp [hi]
    by_cases h : 1 < f i
    · rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      simp only [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hn]
      omega
    · rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      simp only [Finset.filter_insert, if_neg h]
      omega

/-- General upper bound using the independence rank of the arbitrary
undirected conflict graph underlying the directed fan. -/
theorem arbitrary_fan_capacity {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (arc : ι → ι → Prop)
    (A B q : ℕ) (t x y : ι → ℕ)
    (huv : A + B ≤ 1)
    (htx : ∀ i ∈ S, t i + x i ≤ 1)
    (hty : ∀ i ∈ S, t i + y i ≤ 1)
    (hux : ∀ i ∈ S, A + x i ≤ 1)
    (hvy : ∀ i ∈ S, B + y i ≤ 1)
    (hcross : ∀ i ∈ S, ∀ j ∈ S, arc i j → x i + y j ≤ 1)
    (hq : ∀ D : Finset ι, D ⊆ S →
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ arc i j) → D.card ≤ q) :
    A + B + ∑ i ∈ S, (t i + x i + y i) ≤ S.card + max 1 q := by
  classical
  let f := fun i => t i + x i + y i
  change A + B + ∑ i ∈ S, f i ≤ S.card + max 1 q
  have hm1 : 1 ≤ max 1 q := le_max_left _ _
  have hmq : q ≤ max 1 q := le_max_right _ _
  by_cases he : A + B = 0
  · have h2 : ∀ i ∈ S, f i ≤ 2 := by
      intro i hi
      have h1 := htx i hi
      have h2 := hty i hi
      dsimp [f]
      omega
    let D := S.filter (fun i => 1 < f i)
    have hsub : D ⊆ S := by
      intro i hi
      exact (Finset.mem_filter.mp hi).1
    have hind : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ arc i j := by
      intro i hi j hj _ hc
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have h1 := htx i hi'.1
      have h2 := hty i hi'.1
      have h3 := htx j hj'.1
      have h4 := hty j hj'.1
      have h5 := hcross i hi'.1 j hj'.1 hc
      have hfi := hi'.2
      have hfj := hj'.2
      dsimp [f] at hfi hfj
      omega
    have hd := hq D hsub hind
    have hs := sum_slots_filter S f h2
    change (∑ i ∈ S, f i) ≤ S.card + D.card at hs
    omega
  · have hs : ∑ i ∈ S, f i ≤ S.card := by
      calc
        ∑ i ∈ S, f i ≤ ∑ _i ∈ S, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          have h1 := htx i hi
          have h2 := hty i hi
          have h3 := hux i hi
          have h4 := hvy i hi
          dsimp [f]
          omega
        _ = S.card := by simp
    omega

end Erdos165.CriticalWitnessFans

#print axioms Erdos165.CriticalWitnessFans.replacement_slack
#print axioms Erdos165.CriticalWitnessFans.disjoint_gain_conflict
#print axioms Erdos165.CriticalWitnessFans.sum_slots
#print axioms Erdos165.CriticalWitnessFans.semicomplete_fan_capacity

#print axioms Erdos165.CriticalWitnessFans.sum_slots_filter
#print axioms Erdos165.CriticalWitnessFans.arbitrary_fan_capacity
