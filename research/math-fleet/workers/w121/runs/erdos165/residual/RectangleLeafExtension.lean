import Mathlib

namespace Erdos165.RectangleLeafExtension

/-- Exact row-selection model of the pure cross-augmented rectangle.
Each selected row has one label, avoids every selected exterior
column, and every opposite-label pair has a common signed witness. -/
def Legal (c : ℕ → ℕ → Bool) (Q S U : Finset ℕ) (l : ℕ → Bool) : Prop :=
  (∀ i ∈ S, ∀ j ∈ U, c i j ≠ l i) ∧
  (∀ i ∈ S, ∀ k ∈ S, l i ≠ l k →
    ∃ t ∈ Q, c i t = l i ∧ c k t = l k)

def extend (c : ℕ → ℕ → Bool) (z v r : ℕ) (e : Bool)
    (i j : ℕ) : Bool :=
  if j = v then (if i = z then !e else e)
  else if i = z then c r j else c i j

private theorem erase_subset_old {S R : Finset ℕ} {z : ℕ}
    (h : S ⊆ insert z R) : S.erase z ⊆ R := by
  intro i hi
  obtain ⟨hne,him⟩ := Finset.mem_erase.mp hi
  rcases Finset.mem_insert.mp (h him) with he | he
  · exact False.elim (hne he)
  · exact he

private theorem card_le_erase_add_one (S : Finset ℕ) (z : ℕ) :
    S.card ≤ (S.erase z).card + 1 := by
  have h : S ⊆ insert z (S.erase z) := by
    intro i hi
    by_cases he : i = z
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he,hi⟩))
  have hc := Finset.card_le_card h
  rw [Finset.card_insert_of_notMem (by simp)] at hc
  exact hc

private theorem erase_same {S : Finset ℕ} {z : ℕ}
    (hz : z ∉ S) : S.erase z = S := by
  ext i
  constructor
  · intro hi
    exact (Finset.mem_erase.mp hi).2
  · intro hi
    apply Finset.mem_erase.mpr
    refine ⟨?_,hi⟩
    intro he
    subst i
    exact hz hi

private theorem bool_labels_ne (e x y : Bool)
    (hx : x ≠ e) (hy : y ≠ !e) : x ≠ y := by
  cases e <;> cases x <;> cases y <;> simp_all

/-- Adding one column constant on the old rows and one leaf row
duplicating a designated old row except at that column increases
the pure augmented rank bound by at most one. -/
theorem leaf_extension (c : ℕ → ℕ → Bool) (R Q : Finset ℕ)
    (z v r : ℕ) (e : Bool) (bound : ℕ)
    (hz : z ∉ R) (hv : v ∉ Q) (hr : r ∈ R)
    (hold : ∀ S ⊆ R, ∀ U ⊆ Q, ∀ l : ℕ → Bool,
      Legal c Q S U l → S.card + U.card ≤ bound)
    (S U : Finset ℕ) (l : ℕ → Bool)
    (hS : S ⊆ insert z R) (hU : U ⊆ insert v Q)
    (hlegal : Legal (extend c z v r e) (insert v Q) S U l) :
    S.card + U.card ≤ bound+1 := by
  classical
  let S0 := S.erase z
  let U0 := U.erase v
  have hS0 : S0 ⊆ R := erase_subset_old hS
  have hU0 : U0 ⊆ Q := erase_subset_old hU
  have hsle : S.card ≤ S0.card+1 := card_le_erase_add_one S z
  have hule : U.card ≤ U0.card+1 := card_le_erase_add_one U v
  have hrne : r ≠ z := by
    intro he
    subst r
    exact hz hr
  have holdLegal : Legal c Q S0 U0 l := by
    constructor
    · intro i hi j hj
      obtain ⟨hin,his⟩ := Finset.mem_erase.mp hi
      obtain ⟨hjn,hju⟩ := Finset.mem_erase.mp hj
      have he := hlegal.1 i his j hju
      simpa [extend,hin,hjn] using he
    · intro i hi k hk hne
      obtain ⟨hin,his⟩ := Finset.mem_erase.mp hi
      obtain ⟨hkn,hks⟩ := Finset.mem_erase.mp hk
      obtain ⟨t,ht,hti,htk⟩ := hlegal.2 i his k hks hne
      have htne : t ≠ v := by
        intro he
        subst t
        have he1 : e = l i := by simpa [extend,hin] using hti
        have he2 : e = l k := by simpa [extend,hkn] using htk
        exact hne (he1.symm.trans he2)
      have htQ : t ∈ Q := by
        rcases Finset.mem_insert.mp ht with he | he
        · exact False.elim (htne he)
        · exact he
      refine ⟨t,htQ,?_,?_⟩
      · simpa [extend,hin,htne] using hti
      · simpa [extend,hkn,htne] using htk
  have hb0 := hold S0 hS0 U0 hU0 l holdLegal
  by_cases hvU : v ∈ U
  · by_cases hzS : z ∈ S
    · have hrnot : r ∉ S := by
        intro hrs
        have hrl : l r ≠ e := by
          intro he
          exact hlegal.1 r hrs v hvU (by simp [extend,hrne,he])
        have hzl : l z ≠ !e := by
          intro he
          exact hlegal.1 z hzS v hvU (by simp [extend,he])
        have hne := bool_labels_ne e (l r) (l z) hrl hzl
        obtain ⟨t,ht,htr,htz⟩ := hlegal.2 r hrs z hzS hne
        have htne : t ≠ v := by
          intro he
          subst t
          exact hlegal.1 r hrs v hvU htr
        have he1 : c r t = l r := by
          simpa [extend,hrne,htne] using htr
        have he2 : c r t = l z := by
          simpa [extend,htne] using htz
        exact hne (he1.symm.trans he2)
      let S1 := insert r S0
      let f : ℕ → ℕ := fun i => if i = r then z else i
      have hS1 : S1 ⊆ R := by
        intro i hi
        rcases Finset.mem_insert.mp hi with he | he
        · simpa [he] using hr
        · exact hS0 he
      have hmap : ∀ i ∈ S1, f i ∈ S := by
        intro i hi
        by_cases he : i = r
        · simpa [f,he] using hzS
        · have hi0 : i ∈ S0 := by
            rcases Finset.mem_insert.mp hi with h | h
            · exact False.elim (he h)
            · exact h
          simpa [f,he] using (Finset.mem_erase.mp hi0).2
      have hcopy : ∀ i ∈ S1, ∀ j ∈ Q,
          extend c z v r e (f i) j = c i j := by
        intro i hi j hj
        have hjn : j ≠ v := by
          intro he
          subst j
          exact hv hj
        by_cases he : i = r
        · subst i
          simp [f,extend,hjn]
        · have hi0 : i ∈ S0 := by
            rcases Finset.mem_insert.mp hi with h | h
            · exact False.elim (he h)
            · exact h
          have hin := (Finset.mem_erase.mp hi0).1
          simp [f,extend,he,hin,hjn]
      have hL1 : Legal c Q S1 U0 (fun i => l (f i)) := by
        constructor
        · intro i hi j hj
          have h := hlegal.1 (f i) (hmap i hi) j (Finset.mem_erase.mp hj).2
          rw [hcopy i hi j (hU0 hj)] at h
          exact h
        · intro i hi k hk hne
          obtain ⟨t,ht,hti,htk⟩ :=
            hlegal.2 (f i) (hmap i hi) (f k) (hmap k hk) hne
          have htne : t ≠ v := by
            intro he
            subst t
            exact hlegal.1 (f i) (hmap i hi) v hvU hti
          have htQ : t ∈ Q := by
            rcases Finset.mem_insert.mp ht with he | he
            · exact False.elim (htne he)
            · exact he
          rw [hcopy i hi t htQ] at hti
          rw [hcopy k hk t htQ] at htk
          exact ⟨t,htQ,hti,htk⟩
      have hrc : r ∉ S0 := fun h => hrnot (Finset.mem_erase.mp h).2
      have hcard : S1.card = S0.card+1 := by
        exact Finset.card_insert_of_notMem hrc
      have hsz : S0.card = S.card-1 := Finset.card_erase_of_mem hzS
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨z,hzS⟩
      have h := hold S1 hS1 U0 hU0 (fun i => l (f i)) hL1
      omega
    · have he : S0 = S := erase_same hzS
      rw [he] at hb0
      omega
  · have he : U0 = U := erase_same hvU
    rw [he] at hb0
    omega

end Erdos165.RectangleLeafExtension

#print axioms Erdos165.RectangleLeafExtension.leaf_extension
