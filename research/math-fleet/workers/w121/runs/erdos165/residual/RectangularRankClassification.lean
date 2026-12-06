import Mathlib

namespace Erdos165.RectangularRankClassification

/-- Finite row-selection model for an independent set in a split rectangle.
At most one copy per row; opposite-label copies must have a common
signed exterior witness. The witness is allowed to be any natural index,
so the hypotheses for the upper bounds include ambient rectangles as well. -/
def Avoids (c : ℕ → ℕ → Bool) (S U : Finset ℕ) (l : ℕ → Bool) : Prop :=
  ∀ i ∈ S, ∀ j ∈ U, c i j ≠ l i

def Compatible (c : ℕ → ℕ → Bool) (S : Finset ℕ) (l : ℕ → Bool) : Prop :=
  ∀ i ∈ S, ∀ k ∈ S, l i ≠ l k →
    ∃ t : ℕ, c i t = l i ∧ c k t = l k

def diagonal (i j : ℕ) : Bool := decide (i = j)

def wide (i j : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else decide (i - 2 = j)

private theorem card_range_bound {S : Finset ℕ} {p : ℕ}
    (h : S ⊆ Finset.range p) : S.card ≤ p := by
  simpa using Finset.card_le_card h

private theorem missing_bound {S M U : Finset ℕ} {p : ℕ}
    (hS : S ⊆ Finset.range p) (hM : M ⊆ Finset.range p)
    (hdis : Disjoint S M) (hc : U.card ≤ M.card) :
    S.card + U.card ≤ p := by
  have hu : S ∪ M ⊆ Finset.range p := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hS hi
    · exact hM hi
  have h := card_range_bound hu
  rw [Finset.card_union_of_disjoint hdis] at h
  omega

/-- With two selected columns, a singleton row at one of those columns
cannot contribute either copy. -/
theorem singleton_missing {c : ℕ → ℕ → Bool} {S U : Finset ℕ}
    {l : ℕ → Bool} {i j : ℕ} (hrow : ∀ t, c i t = decide (j = t))
    (hU : 1 < U.card) (hj : j ∈ U) (ha : Avoids c S U l) :
    i ∉ S := by
  intro hi
  have hl : l i = false := by
    cases hb : l i with
    | false => rfl
    | true =>
      exact False.elim (ha i hi j hj (by simp [hrow, hb]))
  have hsub : U ⊆ {j} := by
    intro t ht
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact ha i hi t ht (by simp [hrow, hl, Ne.symm hne])
  have hc := Finset.card_le_card hsub
  simp at hc
  omega

/-- More columns than rows: the diagonal signing preserves the local rank.
The proof does not use the copy-copy edges. -/
theorem narrow_safe {p q : ℕ} {S U : Finset ℕ} {l : ℕ → Bool}
    (hpq : p < q) (hS : S ⊆ Finset.range p) (hU : U ⊆ Finset.range q)
    (ha : Avoids diagonal S U l) : S.card + U.card ≤ q := by
  by_cases hsmall : U.card ≤ 1
  · have hc := card_range_bound hS
    omega
  have hd : Disjoint S U := Finset.disjoint_left.mpr (by
    intro i hiS hiU
    exact singleton_missing (c := diagonal) (l := l) (i := i) (j := i)
      (fun _ => rfl) (by omega) hiU ha hiS)
  have hSq : S ⊆ Finset.range q := by
    intro i hi
    have h := Finset.mem_range.mp (hS hi)
    exact Finset.mem_range.mpr (by omega)
  exact missing_bound hSq hU hd (le_refl _)

/-- The same signing gives an excess of at most one on any square. -/
theorem diagonal_square {p : ℕ} {S U : Finset ℕ} {l : ℕ → Bool}
    (hS : S ⊆ Finset.range p) (hU : U ⊆ Finset.range p)
    (ha : Avoids diagonal S U l) : S.card + U.card ≤ p + 1 := by
  by_cases hsmall : U.card ≤ 1
  · have hc := card_range_bound hS
    omega
  have hd : Disjoint S U := Finset.disjoint_left.mpr (by
    intro i hiS hiU
    exact singleton_missing (c := diagonal) (l := l) (i := i) (j := i)
      (fun _ => rfl) (by omega) hiU ha hiS)
  have hc := missing_bound hS hU hd (le_refl U.card)
  omega

/-- With a nonempty exterior set, at least one of the two globally constant
rows must be absent. Their copies avoiding the exterior have opposite
labels and empty signed neighborhoods, so they cannot be compatible. -/
theorem constant_pair_missing {S U : Finset ℕ} {l : ℕ → Bool}
    (hne : U.Nonempty) (ha : Avoids wide S U l)
    (hc : Compatible wide S l) : 0 ∉ S ∨ 1 ∉ S := by
  by_cases h0 : 0 ∈ S
  · right
    intro h1
    obtain ⟨j,hj⟩ := hne
    have hl0 : l 0 = true := by
      cases hb : l 0 with
      | true => rfl
      | false => exact False.elim (ha 0 h0 j hj (by simp [wide,hb]))
    have hl1 : l 1 = false := by
      cases hb : l 1 with
      | false => rfl
      | true => exact False.elim (ha 1 h1 j hj (by simp [wide,hb]))
    have hne' : l 0 ≠ l 1 := by simp [hl0,hl1]
    obtain ⟨t,ht,_⟩ := hc 0 h0 1 h1 hne'
    simp [wide,hl0] at ht
  · exact Or.inl h0

/-- More rows than columns: two constant rows and q-1 singleton rows
give the exact local upper bound p, independent of any extra rows.
The common-witness condition is allowed on all natural columns. -/
theorem wide_safe {p q : ℕ} {S U : Finset ℕ} {l : ℕ → Bool}
    (hpq : q < p) (hq : 0 < q) (hS : S ⊆ Finset.range p)
    (hU : U ⊆ Finset.range q) (ha : Avoids wide S U l)
    (hc : Compatible wide S l) : S.card + U.card ≤ p := by
  by_cases hempty : U.card = 0
  · have h := card_range_bound hS
    omega
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain hz | hz := constant_pair_missing hne ha hc
  all_goals
    let z : ℕ := if 0 ∈ S then 1 else 0
    have hznot : z ∉ S := by
      by_cases h0 : 0 ∈ S
      · simp only [z, if_pos h0]
        first | exact hz | exact False.elim (hz h0)
      · simpa [z,h0] using h0
    have hzlt : z < p := by
      unfold z
      split <;> omega
    have hzs : z ≤ 1 := by
      unfold z
      split <;> omega
    by_cases hsmall : U.card ≤ 1
    · have hM : ({z} : Finset ℕ) ⊆ Finset.range p := by
        intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact Finset.mem_range.mpr hzlt
      have hd : Disjoint S ({z} : Finset ℕ) := Finset.disjoint_left.mpr (by
        intro i hi hj
        rw [Finset.mem_singleton.mp hj] at hi
        exact hznot hi)
      exact missing_bound hS hM hd (by simpa using hsmall)
    let T := (U.erase (q-1)).image (fun j : ℕ => j+2)
    have htcard : T.card = (U.erase (q-1)).card := by
      unfold T
      exact Finset.card_image_of_injective _ (by intro i j h; omega)
    have hsub : T ⊆ Finset.range p := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hjU := (Finset.mem_erase.mp hj).2
      have hjne := (Finset.mem_erase.mp hj).1
      have hjq := Finset.mem_range.mp (hU hjU)
      exact Finset.mem_range.mpr (by omega)
    have hTdis : Disjoint S T := Finset.disjoint_left.mpr (by
      intro i hiS hiT
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hiT
      have hjU := (Finset.mem_erase.mp hj).2
      have hrow : ∀ t, wide (j+2) t = decide (j=t) := by
        intro t
        have h0 : j+2 ≠ 0 := by omega
        have h1 : j+2 ≠ 1 := by omega
        have h2 : j+2-2 = j := by omega
        simp [wide,h0,h1,h2]
      exact singleton_missing hrow (by omega) hjU ha hiS)
    have hzT : z ∉ T := by
      intro hz'
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz'
      omega
    have huSub : U ⊆ insert (q-1) (U.erase (q-1)) := by
      intro i hi
      by_cases he : i = q-1
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he,hi⟩))
    have huCard := Finset.card_le_card huSub
    rw [Finset.card_insert_of_notMem (by simp)] at huCard
    have hmSub : insert z T ⊆ Finset.range p := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_range.mpr hzlt
      · exact hsub hi
    have hmDis : Disjoint S (insert z T) := Finset.disjoint_left.mpr (by
      intro i hiS hiM
      rcases Finset.mem_insert.mp hiM with rfl | hiM
      · exact hznot hiS
      · exact Finset.disjoint_left.mp hTdis hiS hiM)
    have hmCard : U.card ≤ (insert z T).card := by
      rw [Finset.card_insert_of_notMem hzT, htcard]
      omega
    exact missing_bound hS hmSub hmDis hmCard

end Erdos165.RectangularRankClassification

#print axioms Erdos165.RectangularRankClassification.singleton_missing
#print axioms Erdos165.RectangularRankClassification.narrow_safe
#print axioms Erdos165.RectangularRankClassification.diagonal_square
#print axioms Erdos165.RectangularRankClassification.constant_pair_missing
#print axioms Erdos165.RectangularRankClassification.wide_safe
