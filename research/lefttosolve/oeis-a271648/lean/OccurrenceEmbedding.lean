import Statement

namespace OeisA271648

/-- Swapping the two elements in each consecutive pair is an involution. -/
theorem pairPatternRank_involutive (i : ℕ) :
    pairPatternRank (pairPatternRank i) = i := by
  unfold pairPatternRank
  omega

/-- The paired pattern acts on the selected positions, including when n=0. -/
def pairSwap {n : ℕ} (i : Fin (2*n)) : Fin (2*n) :=
  ⟨pairPatternRank i.val, by
    have hi := i.isLt
    unfold pairPatternRank
    omega⟩

@[simp] theorem pairSwap_val {n : ℕ} (i : Fin (2*n)) :
    (pairSwap i).val = pairPatternRank i.val := rfl

@[simp] theorem pairSwap_pairSwap {n : ℕ} (i : Fin (2*n)) :
    pairSwap (pairSwap i) = i :=
  Fin.ext (pairPatternRank_involutive i.val)

/-- The retained rows and retained columns, each in increasing order.
The host matches their ranks by the consecutive-pair involution. -/
def MatchedEmbeddings (n : ℕ) (π : Equiv.Perm (Fin (2*n+3))) : Prop :=
  ∃ rows cols : Fin (2*n) → Fin (2*n+3),
    StrictMono rows ∧ StrictMono cols ∧ ∀ i, π (rows i) = cols (pairSwap i)

theorem containsPairs_iff_matchedEmbeddings {n : ℕ} (π : Equiv.Perm (Fin (2*n+3))) :
    ContainsPairs n π ↔ MatchedEmbeddings n π := by
  constructor
  · rintro ⟨rows, hr, ho⟩
    refine ⟨rows, fun i => π (rows (pairSwap i)), hr, ?_, ?_⟩
    · intro i j hij
      apply (ho (pairSwap i) (pairSwap j)).2
      change pairPatternRank (pairPatternRank i.val) < pairPatternRank (pairPatternRank j.val)
      simpa only [pairPatternRank_involutive] using (show i.val < j.val from hij)
    · intro i
      simp
  · rintro ⟨rows, cols, hr, hc, matched⟩
    refine ⟨rows, hr, ?_⟩
    intro i j
    rw [matched i, matched j]
    exact hc.lt_iff_lt

/-- Two later entries cannot both be inverted against the same retained row. -/
theorem unique_later_inversion {i j k : ℕ}
    (hij : i < j) (hik : i < k)
    (hji : pairPatternRank j < pairPatternRank i)
    (hki : pairPatternRank k < pairPatternRank i) : j = k := by
  unfold pairPatternRank at *
  omega

theorem matchedEmbeddings_symm {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : MatchedEmbeddings n π) : MatchedEmbeddings n π.symm := by
  obtain ⟨rows,cols,hr,hc,hm⟩ := h
  refine ⟨cols,rows,hc,hr,?_⟩
  intro i
  apply π.injective
  simpa using (hm (pairSwap i)).symm

def forwardCut {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => i.val < t ∧ t ≤ (π i).val

def backwardCut {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => t ≤ i.val ∧ (π i).val < t

/-- The two directed crossings of a diagonal cut have the same cardinality. -/
theorem cut_card_eq {N : ℕ} (π : Equiv.Perm (Fin N)) (t : ℕ) :
    (forwardCut π t).card = (backwardCut π t).card := by
  classical
  let I : Finset (Fin N) := Finset.univ.filter fun i => i.val < t
  let J := I.map π.symm.toEmbedding
  have hI (x : Fin N) : x ∈ I ↔ x.val < t := by simp [I]
  have hJ (x : Fin N) : x ∈ J ↔ (π x).val < t := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
      change π.symm y = x at he
      subst x
      simpa using (hI y).mp hy
    · intro hx
      exact Finset.mem_map.mpr ⟨π x, (hI _).mpr hx, π.symm_apply_apply x⟩
  have hf : forwardCut π t = I \ (I ∩ J) := by
    ext x
    simp [forwardCut, hI, hJ] <;> omega
  have hb : backwardCut π t = J \ (I ∩ J) := by
    ext x
    simp [backwardCut, hI, hJ] <;> omega
  rw [hf,hb,Finset.card_sdiff_of_subset (Finset.inter_subset_left),
    Finset.card_sdiff_of_subset (Finset.inter_subset_right)]
  simp [J]

/-- At most three rows lie outside a retained embedding. -/
private theorem lost_at_most_three {n : ℕ} {rows : Fin (2*n) → Fin (2*n+3)}
    (hr : StrictMono rows) (s : Finset (Fin (2*n+3))) :
    s.card ≤ (s ∩ Finset.univ.image rows).card + 3 := by
  classical
  let R := Finset.univ.image rows
  let U := (Finset.univ : Finset (Fin (2*n+3))) \ R
  have hR : R.card = 2*n := by
    simpa [R] using Finset.card_image_of_injective (Finset.univ : Finset (Fin (2*n))) hr.injective
  have hU : U.card = 3 := by
    rw [show U = Finset.univ \ R from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),hR]
    simp
  have sub : s ⊆ (s ∩ R) ∪ U := by
    intro i hi
    by_cases h : i ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  exact (Finset.card_le_card sub).trans (by simpa [hU] using Finset.card_union_le (s ∩ R) U)

theorem forwardCut_le_four {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : MatchedEmbeddings n π) (t : ℕ) : (forwardCut π t).card ≤ 4 := by
  classical
  obtain ⟨rows,cols,hr,hc,hm⟩ := h
  by_contra! hlarge
  let F := forwardCut π t
  let R := backwardCut π t
  let E := Finset.univ.image rows
  have cf : (F ∩ E).card ≥ 2 := by
    have h := lost_at_most_three hr F
    change 4 < F.card at hlarge
    change F.card ≤ (F ∩ E).card + 3 at h
    omega
  have cr : (R ∩ E).card ≥ 2 := by
    have h := lost_at_most_three hr R
    have he : F.card = R.card := cut_card_eq π t
    change R.card ≤ (R ∩ E).card + 3 at h
    change 4 < F.card at hlarge
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (F ∩ E).card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (R ∩ E).card by omega)
  have erased := Finset.card_erase_of_mem hb
  obtain ⟨c,hce⟩ := Finset.card_pos.mp (show 0 < ((R ∩ E).erase b).card by omega)
  obtain ⟨hne,hcc⟩ := Finset.mem_erase.mp hce
  obtain ⟨haf,hae⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbr,hbe⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcr,hce'⟩ := Finset.mem_inter.mp hcc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hae
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hbe
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hce'
  obtain ⟨hi,hpi⟩ := (Finset.mem_filter.mp haf).2
  obtain ⟨hj,hpj⟩ := (Finset.mem_filter.mp hbr).2
  obtain ⟨hk,hpk⟩ := (Finset.mem_filter.mp hcr).2
  have ij : i < j := hr.lt_iff_lt.mp (show (rows i).val < (rows j).val by omega)
  have ik : i < k := hr.lt_iff_lt.mp (show (rows i).val < (rows k).val by omega)
  rw [hm i] at hpi
  rw [hm j] at hpj
  rw [hm k] at hpk
  have ji : pairSwap j < pairSwap i := hc.lt_iff_lt.mp
    (show (cols (pairSwap j)).val < (cols (pairSwap i)).val by omega)
  have ki : pairSwap k < pairSwap i := hc.lt_iff_lt.mp
    (show (cols (pairSwap k)).val < (cols (pairSwap i)).val by omega)
  have eq : j = k := Fin.ext (unique_later_inversion ij ik ji ki)
  exact hne (congrArg rows eq.symm)

theorem both_cut_widths {n : ℕ} {π : Equiv.Perm (Fin (2*n+3))}
    (h : ContainsPairs n π) (t : ℕ) :
    (forwardCut π t).card ≤ 4 ∧ (forwardCut π.symm t).card ≤ 4 := by
  have he := (containsPairs_iff_matchedEmbeddings π).mp h
  exact ⟨forwardCut_le_four he t,forwardCut_le_four (matchedEmbeddings_symm he) t⟩

end OeisA271648
