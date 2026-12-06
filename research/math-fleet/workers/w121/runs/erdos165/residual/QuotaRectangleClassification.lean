import Mathlib

namespace Erdos165.QuotaRectangleClassification

def row (c : ℕ → ℕ → Bool) (i : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun j => c i j = true)

def patterns (c : ℕ → ℕ → Bool) (R U : Finset ℕ) : Finset (Finset ℕ) :=
  R.image (fun i => row c i U)

def UnitWitness (c : ℕ → ℕ → Bool) (R U : Finset ℕ) (j : ℕ) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, c x j ≠ c y j ∧
    ∀ k ∈ U, k ≠ j → c x k = c y k

private theorem erase_row (c : ℕ → ℕ → Bool) (i : ℕ)
    {j : ℕ} {U : Finset ℕ} (hj : j ∉ U) :
    (row c i (insert j U)).erase j = row c i U := by
  ext k
  by_cases hk : k = j
  · subst k
    simp [row, hj]
  · simp [row, hk]

/-- Exposing a coordinate with a unit witness increases the number of
distinct restrictions by at least one, even if some rows are repeated. -/
theorem pattern_growth (c : ℕ → ℕ → Bool) (R U : Finset ℕ)
    (j : ℕ) (hj : j ∉ U) (hw : UnitWitness c R (insert j U) j) :
    (patterns c R U).card + 1 ≤ (patterns c R (insert j U)).card := by
  classical
  obtain ⟨x,hx,y,hy,hne,hagree⟩ := hw
  let A := row c x (insert j U)
  let B := row c y (insert j U)
  have hA : A ∈ patterns c R (insert j U) :=
    Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hB : B ∈ patterns c R (insert j U) :=
    Finset.mem_image.mpr ⟨y,hy,rfl⟩
  have hAB : A ≠ B := by
    intro he
    have hi : j ∈ A ↔ j ∈ B := by rw [he]
    have hi' : c x j = true ↔ c y j = true := by
      simpa [A,B,row] using hi
    cases hx' : c x j <;> cases hy' : c y j <;> simp_all
  have he : A.erase j = B.erase j := by
    change (row c x (insert j U)).erase j =
      (row c y (insert j U)).erase j
    rw [erase_row c x hj,erase_row c y hj]
    ext k
    by_cases hk : k ∈ U
    · have hkj : k ≠ j := by
        intro heq
        subst k
        exact hj hk
      have h := hagree k (Finset.mem_insert.mpr (Or.inr hk)) hkj
      simp [row,hk,h]
    · simp [row,hk]
  have hs : patterns c R U ⊆
      ((patterns c R (insert j U)).erase A).image (fun s => s.erase j) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    let C := row c i (insert j U)
    have hC : C ∈ patterns c R (insert j U) :=
      Finset.mem_image.mpr ⟨i,hi,rfl⟩
    by_cases hCA : C = A
    · refine Finset.mem_image.mpr ⟨B,Finset.mem_erase.mpr ⟨Ne.symm hAB,hB⟩,?_⟩
      calc
        B.erase j = A.erase j := he.symm
        _ = C.erase j := by rw [hCA]
        _ = row c i U := erase_row c i hj
    · exact Finset.mem_image.mpr
        ⟨C,Finset.mem_erase.mpr ⟨hCA,hC⟩,erase_row c i hj⟩
  have hc := Finset.card_le_card hs
  have himage :
      (((patterns c R (insert j U)).erase A).image
        (fun s => s.erase j)).card ≤ ((patterns c R (insert j U)).erase A).card :=
    Finset.card_image_le
  rw [Finset.card_erase_of_mem hA] at himage
  have hp : 0 < (patterns c R (insert j U)).card :=
    Finset.card_pos.mpr ⟨A,hA⟩
  omega

/-- A nonempty family with a unit witness for every exposed coordinate
has at least one more distinct row restriction than exposed coordinates. -/
theorem restriction_lower (c : ℕ → ℕ → Bool) (R U : Finset ℕ)
    (hR : R.Nonempty) (hw : ∀ j ∈ U, UnitWitness c R U j) :
    U.card + 1 ≤ (patterns c R U).card := by
  classical
  induction U using Finset.induction_on with
  | empty =>
      obtain ⟨i,hi⟩ := hR
      have hp : 0 < (patterns c R ∅).card :=
        Finset.card_pos.mpr ⟨row c i ∅,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
      simpa using hp
  | @insert j U hj ih =>
      have hwU : ∀ k ∈ U, UnitWitness c R U k := by
        intro k hk
        obtain ⟨x,hx,y,hy,hne,hagree⟩ :=
          hw k (Finset.mem_insert.mpr (Or.inr hk))
        exact ⟨x,hx,y,hy,hne,fun t ht htk =>
          hagree t (Finset.mem_insert.mpr (Or.inr ht)) htk⟩
      have hprev := ih hwU
      have hg := pattern_growth c R U j hj (hw j (Finset.mem_insert_self j U))
      rw [Finset.card_insert_of_notMem hj]
      omega

theorem unit_witness_rows (c : ℕ → ℕ → Bool) (R Q : Finset ℕ)
    (hR : R.Nonempty) (hw : ∀ j ∈ Q, UnitWitness c R Q j) :
    Q.card + 1 ≤ R.card := by
  have h := restriction_lower c R Q hR hw
  have hcard : (patterns c R Q).card ≤ R.card := Finset.card_image_le
  omega

private theorem false_of_not_mem_row (c : ℕ → ℕ → Bool) {i j : ℕ}
    {Q : Finset ℕ} (hj : j ∈ Q) (hn : j ∉ row c i Q) :
    c i j = false := by
  cases he : c i j with
  | false => rfl
  | true => exact False.elim (hn (by simp [row,hj,he]))

/-- Under a weight interval of width at most one, every column covered
by a proper inclusion has a unit witness. A full cover requires an
extra row, ruling out a balanced rectangle of any order. -/
theorem quota_cover_requires_extra_row (c : ℕ → ℕ → Bool)
    (R Q : Finset ℕ) (b : ℕ) (hR : R.Nonempty)
    (hquota : ∀ i ∈ R, b ≤ (row c i Q).card ∧ (row c i Q).card ≤ b+1)
    (hcover : ∀ j ∈ Q, ∃ x ∈ R, ∃ y ∈ R,
      row c x Q ⊆ row c y Q ∧ j ∈ row c y Q ∧ j ∉ row c x Q) :
    Q.card + 1 ≤ R.card := by
  apply unit_witness_rows c R Q hR
  intro j hj
  obtain ⟨x,hx,y,hy,hsub,hjy,hjx⟩ := hcover j hj
  have hcj := false_of_not_mem_row c hj hjx
  have hcy : c y j = true := (Finset.mem_filter.mp hjy).2
  refine ⟨x,hx,y,hy,by simp [hcj,hcy],?_⟩
  intro k hk hkj
  by_contra hdiff
  have hkx : k ∉ row c x Q := by
    intro hmem
    have hxt : c x k = true := (Finset.mem_filter.mp hmem).2
    have hyt : c y k = true := (Finset.mem_filter.mp (hsub hmem)).2
    exact hdiff (hxt.trans hyt.symm)
  have hxf := false_of_not_mem_row c hk hkx
  have hky : k ∈ row c y Q := by
    cases hyt : c y k with
    | false => exact False.elim (hdiff (hxf.trans hyt.symm))
    | true => simp [row,hk,hyt]
  have hkn : k ∉ insert j (row c x Q) := by simp [hkj,hkx]
  have hs : insert k (insert j (row c x Q)) ⊆ row c y Q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hky
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hjy
      · exact hsub hz
  have hcard := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hkn,Finset.card_insert_of_notMem hjx] at hcard
  have hl := (hquota x hx).1
  have hu := (hquota y hy).2
  omega

/-- In a square of weight width at most one there is an uncovered column. -/
theorem square_uncovered_column (c : ℕ → ℕ → Bool)
    (R Q : Finset ℕ) (b : ℕ) (hR : R.Nonempty) (hcard : R.card = Q.card)
    (hquota : ∀ i ∈ R, b ≤ (row c i Q).card ∧ (row c i Q).card ≤ b+1) :
    ∃ j ∈ Q, ∀ x ∈ R, ∀ y ∈ R,
      row c x Q ⊆ row c y Q → j ∈ row c y Q → j ∈ row c x Q := by
  classical
  by_contra h
  push_neg at h
  have hc := quota_cover_requires_extra_row c R Q b hR hquota h
  omega

end Erdos165.QuotaRectangleClassification

#print axioms Erdos165.QuotaRectangleClassification.pattern_growth
#print axioms Erdos165.QuotaRectangleClassification.restriction_lower
#print axioms Erdos165.QuotaRectangleClassification.unit_witness_rows
#print axioms Erdos165.QuotaRectangleClassification.quota_cover_requires_extra_row
#print axioms Erdos165.QuotaRectangleClassification.square_uncovered_column
