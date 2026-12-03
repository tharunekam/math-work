import OMAReductions.R_mo_364725_R1

namespace W01MO364725.CodimThree

open OMA.S_mo_364725 OMA.R_mo_364725_R1

/-- The codimension-two simplex obtained by omitting two vertices. -/
def pairComplement {m : ℕ} (u v : Fin m) : Finset (Fin m) :=
  (Finset.univ.erase u).erase v

theorem mem_pairComplement {m : ℕ} {u v x : Fin m} :
    x ∈ pairComplement u v ↔ x ≠ v ∧ x ≠ u := by simp [pairComplement]

theorem pairComplement_card {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    (pairComplement u v).card = m-2 := by
  classical
  have hv : v ∈ Finset.univ.erase u := by simp [hne.symm]
  simp only [pairComplement,Finset.card_erase_of_mem hv,Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ,Fintype.card_fin]
  omega

theorem add_second {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    insert v (pairComplement u v) = Finset.univ.erase u := by
  classical
  exact Finset.insert_erase (by simp [hne.symm])

theorem add_first {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    insert u (pairComplement u v) = Finset.univ.erase v := by
  classical
  ext x
  by_cases hx : x = u
  · subst x; simp [hne]
  · simp [pairComplement,hx]

theorem sign_ne_zero {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : sgn s v ≠ 0 := by
  intro h
  have eq := sgn_square s v
  rw [h] at eq
  norm_num at eq

/-- Every nontrivial cut crosses a pair whose complementary top simplex is
absent. Otherwise the cut coboundary gives a nonzero integral top cycle. -/
theorem missing_pair_across {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+3) (hd : HasDim X n) (ha : Acyclic X) (S : Finset (Fin m))
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v : Fin m, v ∉ S ∧ pairComplement u v ∉ X := by
  classical
  by_contra h
  push Not at h
  let U : Finset (Fin m) := Finset.univ
  let b : Finset (Fin m) → ℤ := fun t => if U=t then 1 else 0
  let d : Finset (Fin m) → ℤ := fun t => if Sᶜ ⊆ t then bd b t else 0
  have hU : U.card=m := by simp [U]
  have hds {s : Finset (Fin m)} (hds : d s ≠ 0) : s.card+1=m := by
    have hfull : bd b s ≠ 0 := by
      intro he
      exact hds (by simp [d,he])
    have hsupp := (bd_unit_support hfull).2
    omega
  have hdsup {s : Finset (Fin m)} (hnz : bd d s ≠ 0) : s.card=n+1 := by
    have hex : ∃ v ∈ Finset.univ \ s, d (insert v s) ≠ 0 := by
      by_contra! hall
      apply hnz
      unfold bd
      apply Finset.sum_eq_zero
      intro v hv
      simp [hall v hv]
    obtain ⟨v,hv,hvs⟩ := hex
    have hh := hds hvs
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hh
    omega
  have hchain : IsChain X n (bd d) := by
    intro s hnz
    have hsc := hdsup hnz
    refine ⟨?_,hsc⟩
    by_contra hnx
    have homog : S ⊆ s ∨ Sᶜ ⊆ s := by
      by_contra! bad
      obtain ⟨u,hu,hus⟩ := Finset.not_subset.mp bad.1
      obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp bad.2
      have hnv := Finset.mem_compl.mp hv
      have hne : u ≠ v := fun eq => hnv (eq ▸ hu)
      have heq : s=pairComplement u v := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact mem_pairComplement.mpr ⟨fun eq => hvs (eq ▸ hx), fun eq => hus (eq ▸ hx)⟩
        · rw [pairComplement_card hne]; omega
      exact hnx (heq ▸ h u hu v hnv)
    rcases homog with hleft | hright
    · apply hnz
      unfold bd
      apply Finset.sum_eq_zero
      intro v hv
      have hzero : d (insert v s)=0 := by
        by_cases ht : Sᶜ ⊆ insert v s
        · have htop : insert v s=U := by
            apply Finset.Subset.antisymm (Finset.subset_univ _)
            intro x _
            by_cases hx : x∈S
            · exact Finset.mem_insert_of_mem (hleft hx)
            · exact ht (Finset.mem_compl.mpr hx)
          by_contra hn
          have cc := hds hn
          rw [htop,hU] at cc
          omega
        · simp [d,ht]
      simp [hzero]
    · apply hnz
      rw [←bd_bd b s]
      change (∑ v ∈ Finset.univ \ s, sgn (insert v s) v * d (insert v s)) =
        ∑ v ∈ Finset.univ \ s, sgn (insert v s) v * bd b (insert v s)
      apply Finset.sum_congr rfl
      intro v _
      simp [d,hright.trans (Finset.subset_insert v s)]
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := hc
  have hnv := Finset.mem_compl.mp hv
  have hne : u≠v := fun eq => hnv (eq ▸ hu)
  let e := pairComplement u v
  have hve : v ∉ e := fun h => (mem_pairComplement.mp h).1 rfl
  have hce : Sᶜ ⊆ insert v e := by
    rw [show insert v e = Finset.univ.erase u from add_second hne]
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => Finset.mem_compl.mp hx (eq ▸ hu),Finset.mem_univ _⟩
  have hvd : d (insert v e) = sgn U u := by
    simp only [d,if_pos hce]
    rw [show insert v e=Finset.univ.erase u from add_second hne]
    have hu' : u ∉ U.erase u := Finset.notMem_erase _ _
    have hi : insert u (U.erase u)=U := Finset.insert_erase (Finset.mem_univ _)
    have hval := bd_unit_insert (U.erase u) hu'
    rw [hi] at hval
    exact hval
  have hbd : bd d e ≠ 0 := by
    unfold bd
    rw [Finset.sum_eq_single v]
    · rw [hvd]
      exact mul_ne_zero (sign_ne_zero _ _) (sign_ne_zero _ _)
    · intro w hw hwv
      have hwe : w ∉ e := (Finset.mem_sdiff.mp hw).2
      have hwu : w = u := by
        by_contra hn
        exact hwe (mem_pairComplement.mpr ⟨hwv,hn⟩)
      have hbad : ¬ Sᶜ ⊆ insert w e := by
        intro hsub
        exact (Finset.mem_insert.mp (hsub hv)).elim (fun eq => hwv eq.symm) hve
      simp [d,hbad]
    · simp [hve]
  obtain ⟨z,hz,hzbd⟩ := ha n (bd d) hchain (bd_bd d)
  have hzero (s : Finset (Fin m)) : z s=0 := by
    by_contra hn
    obtain ⟨hmX,hsize⟩ := hz s hn
    have hh := hd.2 s hmX
    omega
  apply hbd
  rw [←hzbd e]
  simp [bd,hzero]

end W01MO364725.CodimThree
